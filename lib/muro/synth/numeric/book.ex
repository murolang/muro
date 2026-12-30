defmodule Muro.Synth.Numeric.Book do
  @moduledoc false

  # Renders a complete, self-contained, zero-axiom Muro policy book for a
  # numeric environment and CEGAR-verified PredProg / PolicyProg policy.
  #
  # The output book:
  #   * deploys `eval` of the synthesized `PredProg` (or `eval-policy` of
  #     `PolicyProg` when there are more than two actions);
  #   * verifies the CEGAR KD-tree inductive invariant via parallel O(1)
  #     per-leaf witnesses and `TreeValid` (using strict `c-with-nat` so
  #     large fixed-point biases reduce without Peano fuel blowup);
  #   * proves concrete infinite-horizon survival, exact return, and
  #     closed-loop coinductive dominance over every concrete policy from
  #     every start in `init-box`;
  #   * proves the CSH-RL finite state abstraction (`AbsState`, `project`,
  #     `embed`, `abs-section`, `policy-factors-through-abs`,
  #     `abs-reward-preserves`), quotient homomorphism (`QState`,
  #     `q-coindHomo`, `lift-quotient-coindHomo`, `abs-coindHomo`,
  #     `abs-coinductiveHomomorphism`), abstract optimality and dominance,
  #     and concrete transfer theorems
  #     (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1);
  #   * when the environment imports `std:gpu` and the synthesized policy
  #     reads 1 or 2 dimensions within U32 bounds, emits a batched WGSL
  #     policy kernel (`synthPolicyU32`, `batchSynthPolicy`) respecting
  #     `actToU32` when declared, together with `synth-policy-nat-agrees`,
  #     `synth-policy-u32-no-overflow`, `synth-policy-u32-witness-agrees`,
  #     `batch-synth-policy-witness-agrees`, and `batch-synth-policy-lane`.

  alias Muro.Synth.Numeric.{BookGraded, Cegar, Features}

  @u32_max 4_294_967_295

  @doc false
  def render(host, policy_prog, cegar, anchor, opts \\ []) do
    if host.mode == :graded or Map.has_key?(cegar, :trees) do
      BookGraded.render(host, policy_prog, cegar, anchor, opts)
    else
      render_survival(host, policy_prog, cegar, anchor, opts)
    end
  end

  defp render_survival(host, policy_prog, cegar, anchor, opts) do
    env_import = rel(anchor, host.path)
    two_action_pred = extract_two_action_pred(host.actions, policy_prog)
    {leaf_defs, tree_tuple, leaf_count} = build_leaf_proofs(host, policy_prog, cegar.tree)
    inv_tree_str = render_tree(cegar.tree)
    pol_prog_str = render_policy_prog(policy_prog, two_action_pred != nil)
    policy_summary = render_policy_comment(policy_prog)

    imports = build_imports(host.names, env_import)
    stream_defs = build_stream_defs(host.names)
    policy_defs = build_policy_defs(host.actions, policy_prog, two_action_pred, pol_prog_str)

    with {:ok, cshrl_section} <- build_cshrl_section(host, policy_prog, cegar) do
      gpu_section = build_gpu_section(host, policy_prog, cegar)
      header = build_header(policy_summary, cegar, leaf_count, opts)

      text =
        [
          header,
          imports,
          helpers_section(),
          feature_pred_section(policy_defs),
          tightening_section(),
          tree_section(inv_tree_str, leaf_defs, tree_tuple),
          concrete_section(stream_defs),
          cshrl_section,
          gpu_section
        ]
        |> Enum.reject(&(&1 == ""))
        |> Enum.join("\n\n")

      {:ok, text <> "\n"}
    end
  end

  defp extract_two_action_pred([a0, a1], {:branch, pred, {:action, a0}, {:action, a1}}), do: pred
  defp extract_two_action_pred(_, _), do: nil

  defp build_header(policy_summary, cegar, leaf_count, opts) do
    regeneration = Keyword.get(opts, :regen_cmd)

    regen_line =
      if is_binary(regeneration) do
        "-- Regenerate with:\n--   #{regeneration}\n--\n"
      else
        ""
      end

    """
    -- Synthesized numeric PredProg policy and formal CSH-RL certificate
    -- (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).
    -- Method: CEGAR + CEGIS over generic CSH-RL Feature Template Language
    -- (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).
    --
    -- Synthesized policy: #{policy_summary}
    -- CEGAR partition: #{leaf_count} reachable safe leaves (#{cegar.splits} refinements).
    -- Zero axioms, postulates, admits, holes, or believe.
    #{regen_line}-- All proofs are erased evidence; only run definitions are emitted.
    """
    |> String.trim_trailing()
  end

  defp build_imports(env_names, env_import) do
    base =
      [
        unless(MapSet.member?(env_names, "Bool"), do: ~s(import "std:bool.muro")),
        unless(MapSet.member?(env_names, "Ordering"), do: ~s(import "std:ord.muro")),
        unless(MapSet.member?(env_names, "times"), do: ~s(import "std:word.muro")),
        ~s(import "#{env_import}")
      ]
      |> Enum.reject(&is_nil/1)

    Enum.join(base, "\n")
  end

  defp helpers_section do
    """
    -- ---------------------------------------------------------------------------
    -- 1. General Nat, Ordering, and Division Helpers (c- prefixed to avoid clashes)
    -- ---------------------------------------------------------------------------

    def c-eq-trans : evidence Π (- A : Type) → Π (- x : A) → Π (- y : A) → Π (- z : A) →
                              Π (_ : {x ≡ y : A}) → Π (_ : {y ≡ z : A}) → {x ≡ z : A} :=
      λ (- A : Type) → λ (- x : A) → λ (- y : A) → λ (- z : A) →
      λ (e1 : {x ≡ y : A}) → λ (e2 : {y ≡ z : A}) →
        rewrite e1 motive (λ w → {w ≡ z : A}) in e2

    def c-eq-copy : evidence Π (- A : Type) → Π (- x : A) → Π (- y : A) →
                             Π (_ : {x ≡ y : A}) → {x ≡ y : A} × {x ≡ y : A} :=
      λ (- A : Type) → λ (- x : A) → λ (- y : A) → λ (e : {x ≡ y : A}) →
        rewrite e motive (λ z → {z ≡ y : A} × {z ≡ y : A}) in (refl, refl)

    def c-neq-ft : evidence Π (_ : {false ≡ true : Bool}) → Empty :=
      λ (h : {false ≡ true : Bool}) →
        rewrite h motive (λ b → match b motive (λ _ → Type) | true => Unit | false => Empty) in tt

    def c-andb-split : evidence Π (+ a : Bool) → Π (+ b : Bool) →
                                Π (_ : {and a b ≡ true : Bool}) →
                                {a ≡ true : Bool} × {b ≡ true : Bool} :=
      λ (+ a : Bool) → λ (+ b : Bool) →
        match a motive (λ (x : Bool) → Π (_ : {and x b ≡ true : Bool}) →
          {x ≡ true : Bool} × {b ≡ true : Bool})
          | true => λ (hb : {b ≡ true : Bool}) → (refl, hb)
          | false => λ (hf : {false ≡ true : Bool}) →
              matchEmpty (c-neq-ft hf) motive (λ _ → {false ≡ true : Bool} × {b ≡ true : Bool})

    def c-andb-intro : evidence Π (+ a : Bool) → Π (+ b : Bool) →
                                Π (_ : {a ≡ true : Bool}) → Π (_ : {b ≡ true : Bool}) →
                                {and a b ≡ true : Bool} :=
      λ (+ a : Bool) → λ (+ b : Bool) → λ (ha : {a ≡ true : Bool}) → λ (hb : {b ≡ true : Bool}) →
        rewrite ha motive (λ z → {and z b ≡ true : Bool}) in hb

    -- Strict Nat continuation: forces closed Nat expressions to a numeral once
    -- so pinned arithmetic ops reduce in O(1) without Peano unfolding.
    def c-with-nat : run Π (- A : Type) → Π (n : Nat) → Π (+ f : Π (+ v : Nat) → A) → A :=
      λ (- A : Type) → λ (n : Nat) → λ (+ f : Π (+ v : Nat) → A) →
        match n motive (λ _ → A)
          | 0 => f 0
          | suc m => f (suc m)

    def c-with-nat-eq : evidence Π (- A : Type) → Π (n : Nat) → Π (+ f : Π (+ v : Nat) → A) →
                                 {c-with-nat A n f ≡ f n : A} :=
      λ (- A : Type) → λ (n : Nat) → λ (+ f : Π (+ v : Nat) → A) →
        match n motive (λ (k : Nat) → {c-with-nat A k f ≡ f k : A})
          | 0 => refl
          | suc _ => refl

    def c-le-copy : evidence Π (a : Nat) → Π (b : Nat) → Π (_ : Le a b) → Le a b × Le a b :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → Le x b × Le x b)
          | 0 => λ (b : Nat) → λ (_ : Unit) → (tt, tt)
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → Le (suc a1) y × Le (suc a1) y)
                | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Empty × Empty)
                | suc b1 => λ (h : Le a1 b1) → c-le-copy a1 b1 h

    def c-le-suc-step : evidence Π (n : Nat) → Le n (suc n) :=
      λ (n : Nat) →
        match n motive (λ (x : Nat) → Le x (suc x))
          | 0 => tt
          | suc m => c-le-suc-step m

    def c-le-not-gt : evidence Π (a : Nat) → Π (b : Nat) →
                               Π (_ : Le a b) → Π (_ : Le (suc b) a) → Empty :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → Π (_ : Le (suc b) x) → Empty)
          | 0 => λ (b : Nat) → λ (_ : Unit) → λ (h : Empty) → h
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → Π (_ : Le (suc y) (suc a1)) → Empty)
                | 0 => λ (h : Empty) → λ (_ : Unit) → h
                | suc b1 => λ (h1 : Le a1 b1) → λ (h2 : Le (suc b1) a1) → c-le-not-gt a1 b1 h1 h2

    data COr (A : Type) (B : Type) : Type where
      cinl : A → COr A B
      cinr : B → COr A B

    def c-le-total : evidence Π (a : Nat) → Π (b : Nat) → COr (Le a b) (Le (suc b) a) :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → COr (Le x b) (Le (suc b) x))
          | 0 => λ (b : Nat) → cinl tt
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → COr (Le (suc a1) y) (Le (suc y) (suc a1)))
                | 0 => cinr tt
                | suc b1 => c-le-total a1 b1

    def c-plus-zero : evidence Π (n : Nat) → {plus n 0 ≡ n : Nat} :=
      λ (n : Nat) →
        match n motive (λ (x : Nat) → {plus x 0 ≡ x : Nat})
          | 0 => refl
          | suc m => cong Nat Nat (λ (z : Nat) → suc z) (plus m 0) m (c-plus-zero m)

    def c-plus-comm : evidence Π (a : Nat) → Π (b : Nat) → {plus a b ≡ plus b a : Nat} :=
      λ (a : Nat) → λ (b : Nat) →
        match a motive (λ (x : Nat) → {plus x b ≡ plus b x : Nat})
          | 0 => sym Nat (plus b 0) b (c-plus-zero b)
          | suc a1 =>
              rewrite (c-plus-comm a1 b) motive (λ z → {suc z ≡ plus b (suc a1) : Nat}) in
              sym Nat (plus b (suc a1)) (suc (plus b a1)) (plus_suc b a1)

    def c-plus-assoc : evidence Π (a : Nat) → Π (b : Nat) → Π (c : Nat) →
                                {plus (plus a b) c ≡ plus a (plus b c) : Nat} :=
      λ (a : Nat) → λ (b : Nat) → λ (c : Nat) →
        match a motive (λ (x : Nat) → {plus (plus x b) c ≡ plus x (plus b c) : Nat})
          | 0 => refl
          | suc a1 =>
              cong Nat Nat (λ (z : Nat) → suc z)
                (plus (plus a1 b) c) (plus a1 (plus b c))
                (c-plus-assoc a1 b c)

    def c-plus-mono : evidence Π (+ a : Nat) → Π (+ a2 : Nat) → Π (+ b : Nat) → Π (+ b2 : Nat) →
                               Π (_ : Le a a2) → Π (_ : Le b b2) →
                               Le (plus a b) (plus a2 b2) :=
      λ (+ a : Nat) → λ (+ a2 : Nat) → λ (+ b : Nat) → λ (+ b2 : Nat) →
      λ (ha : Le a a2) → λ (hb : Le b b2) →
        le-trans (plus a b) (plus a2 b) (plus a2 b2)
          (plus-mono-left a a2 b ha)
          (plus-mono-right b b2 a2 hb)

    def c-minus-self : evidence Π (n : Nat) → {minus n n ≡ 0 : Nat} :=
      λ (n : Nat) →
        match n motive (λ (x : Nat) → {minus x x ≡ 0 : Nat})
          | 0 => refl
          | suc m => c-minus-self m

    def c-minus-le-self : evidence Π (a : Nat) → Π (b : Nat) → Le (minus a b) a :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Le (minus x b) x)
          | 0 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Le (minus 0 y) 0) | 0 => tt | suc _ => tt
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Le (minus (suc a1) y) (suc a1))
                | 0 => le-refl a1
                | suc b1 => le-trans (minus a1 b1) a1 (suc a1) (c-minus-le-self a1 b1) (c-le-suc-step a1)

    def c-minus-add-cancel : evidence Π (a : Nat) → Π (b : Nat) → {minus (plus a b) a ≡ b : Nat} :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → {minus (plus x b) x ≡ b : Nat})
          | 0 => λ (b : Nat) → refl
          | suc a1 => λ (b : Nat) → c-minus-add-cancel a1 b

    def c-minus-add-right : evidence Π (+ a : Nat) → Π (+ b : Nat) → {minus (plus a b) b ≡ a : Nat} :=
      λ (+ a : Nat) → λ (+ b : Nat) →
        rewrite (c-plus-comm a b) motive (λ z → {minus z b ≡ a : Nat}) in
        c-minus-add-cancel b a

    def c-minus-mono-left : evidence Π (k : Nat) → Π (+ a : Nat) → Π (+ b : Nat) →
                                     Π (_ : Le a b) → Le (minus a k) (minus b k) :=
      λ (k : Nat) →
        match k motive (λ (m : Nat) → Π (+ x : Nat) → Π (+ y : Nat) →
          Π (_ : Le x y) → Le (minus x m) (minus y m))
          | 0 => λ (+ x : Nat) → λ (+ y : Nat) → λ (h : Le x y) → h
          | suc m1 => λ (+ x : Nat) → λ (+ y : Nat) →
              (match x motive (λ (x0 : Nat) → Π (+ y0 : Nat) → Π (_ : Le x0 y0) →
                 Le (minus x0 (suc m1)) (minus y0 (suc m1)))
                | 0 => λ (+ y0 : Nat) → λ (_ : Unit) → tt
                | suc x1 => λ (+ y0 : Nat) →
                    match y0 motive (λ (y1 : Nat) → Π (_ : Le (suc x1) y1) →
                      Le (minus x1 m1) (minus y1 (suc m1)))
                      | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (minus x1 m1) 0)
                      | suc y1 => λ (h : Le x1 y1) → c-minus-mono-left m1 x1 y1 h) y

    def c-minus-suc-suc-le : evidence Π (m : Nat) → Π (j : Nat) → Π (_ : Le (suc j) m) →
                                      {minus m j ≡ suc (minus m (suc j)) : Nat} :=
      λ (m : Nat) →
        match m motive (λ (x : Nat) → Π (j : Nat) → Π (_ : Le (suc j) x) →
          {minus x j ≡ suc (minus x (suc j)) : Nat})
          | 0 => λ (j : Nat) → λ (h : Empty) → matchEmpty h motive (λ _ → {minus 0 j ≡ suc 0 : Nat})
          | suc m1 => λ (j : Nat) →
              match j motive (λ (y : Nat) → Π (_ : Le (suc y) (suc m1)) →
                {minus (suc m1) y ≡ suc (minus m1 y) : Nat})
                | 0 => λ (_ : Unit) → refl
                | suc j1 => λ (h : Le (suc j1) m1) → c-minus-suc-suc-le m1 j1 h

    def c-le-suc-minus-one : evidence Π (a : Nat) → Π (b : Nat) →
                                      Π (_ : Le (suc a) b) → Le a (minus b 1) :=
      λ (a : Nat) → λ (b : Nat) →
        match b motive (λ (y : Nat) → Π (_ : Le (suc a) y) → Le a (minus y 1))
          | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le a 0)
          | suc b1 => λ (h : Le a b1) → h

    def c-times-zero-left : evidence Π (n : Nat) → {times 0 n ≡ 0 : Nat} :=
      λ (n : Nat) →
        match n motive (λ (x : Nat) → {times 0 x ≡ 0 : Nat})
          | 0 => refl
          | suc m => c-times-zero-left m

    def c-times-one-left : evidence Π (n : Nat) → {times 1 n ≡ n : Nat} :=
      λ (n : Nat) →
        match n motive (λ (x : Nat) → {times 1 x ≡ x : Nat})
          | 0 => refl
          | suc m => cong Nat Nat (λ (z : Nat) → suc z) (times 1 m) m (c-times-one-left m)

    def c-times-mono-right : evidence Π (+ a : Nat) → Π (b : Nat) → Π (b2 : Nat) →
                                      Π (_ : Le b b2) → Le (times a b) (times a b2) :=
      λ (+ a : Nat) → λ (b : Nat) →
        match b motive (λ (x : Nat) → Π (b2 : Nat) → Π (_ : Le x b2) → Le (times a x) (times a b2))
          | 0 => λ (b2 : Nat) → λ (_ : Le 0 b2) → tt
          | suc b1 => λ (b2 : Nat) →
              match b2 motive (λ (y : Nat) → Π (_ : Le (suc b1) y) → Le (times a (suc b1)) (times a y))
                | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (plus a (times a b1)) 0)
                | suc b2p => λ (h : Le b1 b2p) →
                    plus-mono-right (times a b1) (times a b2p) a (c-times-mono-right a b1 b2p h)

    def c-times-cancel-lt : evidence Π (+ m : Nat) → Π (+ a : Nat) → Π (+ b : Nat) →
                                     Π (_ : Le (suc (times (suc m) a)) (times (suc m) b)) →
                                     Le (suc a) b :=
      λ (+ m : Nat) → λ (+ a : Nat) → λ (+ b : Nat) →
      λ (h : Le (suc (times (suc m) a)) (times (suc m) b)) →
        match (c-le-total b a) motive (λ _ → Le (suc a) b)
          | cinl ba =>
              matchEmpty
                (c-le-not-gt (times (suc m) b) (times (suc m) a)
                  (c-times-mono-right (suc m) b a ba) h)
                motive (λ _ → Le (suc a) b)
          | cinr ab => ab

    def c-quotGo-inv-zero : evidence Π (+ m : Nat) → Π (+ k : Nat) → Π (+ n1 : Nat) →
                                     {plus (times (suc m) (suc k)) (plus n1 (minus m m))
                                      ≡ plus (times (suc m) k) (plus (suc n1) m) : Nat} :=
      λ (+ m : Nat) → λ (+ k : Nat) → λ (+ n1 : Nat) →
        c-eq-trans Nat
          (plus (times (suc m) (suc k)) (plus n1 (minus m m)))
          (plus (plus (suc m) (times (suc m) k)) n1)
          (plus (times (suc m) k) (plus (suc n1) m))
          (rewrite (c-minus-self m)
             motive (λ z → {plus (plus (suc m) (times (suc m) k)) (plus n1 z)
                            ≡ plus (plus (suc m) (times (suc m) k)) n1 : Nat}) in
           cong Nat Nat (λ (w : Nat) → plus (plus (suc m) (times (suc m) k)) w)
             (plus n1 0) n1 (c-plus-zero n1))
          (c-eq-trans Nat
            (plus (plus (suc m) (times (suc m) k)) n1)
            (plus (times (suc m) k) (plus (suc m) n1))
            (plus (times (suc m) k) (plus (suc n1) m))
            (rewrite (c-plus-comm (suc m) (times (suc m) k))
               motive (λ z → {plus z n1 ≡ plus (times (suc m) k) (plus (suc m) n1) : Nat}) in
             c-plus-assoc (times (suc m) k) (suc m) n1)
            (cong Nat Nat (λ (w : Nat) → plus (times (suc m) k) w)
              (plus (suc m) n1) (plus (suc n1) m)
              (cong Nat Nat (λ (z : Nat) → suc z) (plus m n1) (plus n1 m) (c-plus-comm m n1))))

    def c-quotGo-inv-suc : evidence Π (+ m : Nat) → Π (+ n1 : Nat) → Π (+ j1 : Nat) →
                                    Π (_ : Le (suc j1) m) →
                                    {plus n1 (minus m j1) ≡ plus (suc n1) (minus m (suc j1)) : Nat} :=
      λ (+ m : Nat) → λ (+ n1 : Nat) → λ (+ j1 : Nat) → λ (hj : Le (suc j1) m) →
        c-eq-trans Nat
          (plus n1 (minus m j1))
          (plus n1 (suc (minus m (suc j1))))
          (suc (plus n1 (minus m (suc j1))))
          (cong Nat Nat (λ (z : Nat) → plus n1 z) (minus m j1) (suc (minus m (suc j1)))
            (c-minus-suc-suc-le m j1 hj))
          (plus_suc n1 (minus m (suc j1)))

    def c-quotGo-bounds : evidence
        Π (+ m : Nat) → Π (n : Nat) → Π (+ k : Nat) → Π (+ j : Nat) → Π (_ : Le j m) →
        Le (times (suc m) (quotGo k m n j)) (plus (times (suc m) k) (plus n (minus m j))) ×
        Le (suc (plus (times (suc m) k) (plus n (minus m j))))
           (times (suc m) (suc (quotGo k m n j))) :=
      λ (+ m : Nat) → λ (n : Nat) →
        match n motive (λ (n0 : Nat) →
          Π (+ k : Nat) → Π (+ j : Nat) → Π (_ : Le j m) →
          Le (times (suc m) (quotGo k m n0 j)) (plus (times (suc m) k) (plus n0 (minus m j))) ×
          Le (suc (plus (times (suc m) k) (plus n0 (minus m j))))
             (times (suc m) (suc (quotGo k m n0 j))))
          | 0 => λ (+ k : Nat) → λ (+ j : Nat) → λ (_ : Le j m) →
              (le-plus-left (times (suc m) k) (minus m j),
               rewrite (sym Nat (plus (times (suc m) k) (suc (minus m j)))
                                (suc (plus (times (suc m) k) (minus m j)))
                                (plus_suc (times (suc m) k) (minus m j)))
                 motive (λ z → Le z (plus (suc m) (times (suc m) k))) in
               rewrite (c-plus-comm (suc m) (times (suc m) k))
                 motive (λ z → Le (plus (times (suc m) k) (suc (minus m j))) z) in
               plus-mono-right (suc (minus m j)) (suc m) (times (suc m) k)
                 (c-minus-le-self m j))
          | suc n1 => λ (+ k : Nat) → λ (+ j : Nat) →
              (match j motive (λ (j0 : Nat) → Π (_ : Le j0 m) →
                 Le (times (suc m) (quotGo k m (suc n1) j0))
                    (plus (times (suc m) k) (plus (suc n1) (minus m j0))) ×
                 Le (suc (plus (times (suc m) k) (plus (suc n1) (minus m j0))))
                    (times (suc m) (suc (quotGo k m (suc n1) j0))))
                | 0 => λ (_ : Unit) →
                    let (lb, ub) = c-quotGo-bounds m n1 (suc k) m (le-refl m) in
                    (rewrite (sym Nat
                                (plus (times (suc m) (suc k)) (plus n1 (minus m m)))
                                (plus (times (suc m) k) (plus (suc n1) m))
                                (c-quotGo-inv-zero m k n1))
                       motive (λ z → Le (times (suc m) (quotGo (suc k) m n1 m)) z) in lb,
                     rewrite (sym Nat
                                (plus (times (suc m) (suc k)) (plus n1 (minus m m)))
                                (plus (times (suc m) k) (plus (suc n1) m))
                                (c-quotGo-inv-zero m k n1))
                       motive (λ z → Le (suc z) (times (suc m) (suc (quotGo (suc k) m n1 m)))) in ub)
                | suc j1 => λ (hj : Le (suc j1) m) →
                    let (hj1, hj2) = c-le-copy (suc j1) m hj in
                    let (lb, ub) = c-quotGo-bounds m n1 k j1 (le-trans j1 (suc j1) m (c-le-suc-step j1) hj1) in
                    (rewrite (sym Nat
                                (plus n1 (minus m j1))
                                (plus (suc n1) (minus m (suc j1)))
                                (c-quotGo-inv-suc m n1 j1 hj2))
                       motive (λ z → Le (times (suc m) (quotGo k m n1 j1)) (plus (times (suc m) k) z)) in lb,
                     rewrite (sym Nat
                                (plus n1 (minus m j1))
                                (plus (suc n1) (minus m (suc j1)))
                                (c-quotGo-inv-suc m n1 j1 hj2))
                       motive (λ z → Le (suc (plus (times (suc m) k) z)) (times (suc m) (suc (quotGo k m n1 j1)))) in ub))

    def c-quot-clean-init : evidence Π (+ m : Nat) → Π (+ n : Nat) → {plus n (minus m m) ≡ n : Nat} :=
      λ (+ m : Nat) → λ (+ n : Nat) →
        c-eq-trans Nat (plus n (minus m m)) (plus n 0) n
          (cong Nat Nat (λ (z : Nat) → plus n z) (minus m m) 0 (c-minus-self m))
          (c-plus-zero n)

    def c-quot-bounds : evidence Π (+ m : Nat) → Π (+ n : Nat) →
                                 Le (times (suc m) (quot n (suc m))) n ×
                                 Le (suc n) (times (suc m) (suc (quot n (suc m)))) :=
      λ (+ m : Nat) → λ (+ n : Nat) →
        let (lb, ub) = c-quotGo-bounds m n 0 m (le-refl m) in
        (rewrite (sym Nat (plus n (minus m m)) n (c-quot-clean-init m n))
           motive (λ z → Le (times (suc m) (quot n (suc m))) z) in lb,
         rewrite (sym Nat (plus n (minus m m)) n (c-quot-clean-init m n))
           motive (λ z → Le (suc z) (times (suc m) (suc (quot n (suc m))))) in ub)

    def c-le-div-upper : evidence Π (+ w1 : Nat) → Π (+ u : Nat) → Π (+ M : Nat) →
                                  Π (_ : Le (times (suc w1) u) M) →
                                  Le u (quot M (suc w1)) :=
      λ (+ w1 : Nat) → λ (+ u : Nat) → λ (+ M : Nat) →
      λ (h : Le (times (suc w1) u) M) →
        let (_, ub) = c-quot-bounds w1 M in
        c-times-cancel-lt w1 u (suc (quot M (suc w1)))
          (le-trans (suc (times (suc w1) u)) (suc M) (times (suc w1) (suc (quot M (suc w1)))) h ub)

    def c-le-div-lower : evidence Π (+ w1 : Nat) → Π (+ D : Nat) → Π (+ u : Nat) →
                                  Π (_ : Le D (times (suc w1) u)) →
                                  Le (quot (plus D w1) (suc w1)) u :=
      λ (+ w1 : Nat) → λ (+ D : Nat) → λ (+ u : Nat) →
      λ (h : Le D (times (suc w1) u)) →
        let (lb, _) = c-quot-bounds w1 (plus D w1) in
        c-times-cancel-lt w1 (quot (plus D w1) (suc w1)) (suc u)
          (le-trans (suc (times (suc w1) (quot (plus D w1) (suc w1))))
            (suc (plus D w1))
            (times (suc w1) (suc u))
            lb
            (le-trans (suc (plus D w1)) (suc (plus (times (suc w1) u) w1)) (times (suc w1) (suc u))
              (plus-mono-left D (times (suc w1) u) w1 h)
              (rewrite (c-plus-comm (times (suc w1) u) w1)
                 motive (λ z → Le (suc z) (plus (suc w1) (times (suc w1) u))) in
               le-refl (plus (suc w1) (times (suc w1) u)))))

    def c-lt-nat : run Π (a : Nat) → Π (+ b : Nat) → Bool :=
      λ (a : Nat) → λ (+ b : Nat) →
        c-with-nat Bool a (λ (+ va : Nat) →
          c-with-nat Bool b (λ (+ vb : Nat) →
            match (compare va vb) motive (λ _ → Bool)
              | lt => true
              | eq => false
              | gt => false))

    def c-le-nat : evidence Π (a : Nat) → Π (+ b : Nat) → Bool :=
      λ (a : Nat) → λ (+ b : Nat) →
        c-with-nat Bool a (λ (+ va : Nat) →
          c-with-nat Bool b (λ (+ vb : Nat) →
            match (compare va vb) motive (λ _ → Bool)
              | lt => true
              | eq => true
              | gt => false))

    def c-lt-true : evidence Π (+ a : Nat) → Π (+ b : Nat) →
                             Π (_ : {c-lt-nat a b ≡ true : Bool}) → Le (suc a) b :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (h0 : {c-lt-nat a b ≡ true : Bool}) →
        (match (compare a b) motive (λ (o : Ordering) →
           Π (_ : CompareAt a b o) →
           Π (_ : {(match o motive (λ _ → Bool) | lt => true | eq => false | gt => false) ≡ true : Bool}) →
           Le (suc a) b)
          | lt => λ (hlt : Le (suc a) b) → λ (_ : {true ≡ true : Bool}) → hlt
          | eq => λ (_ : {a ≡ b : Nat}) → λ (hf : {false ≡ true : Bool}) →
              matchEmpty (c-neq-ft hf) motive (λ _ → Le (suc a) b)
          | gt => λ (_ : Le (suc b) a) → λ (hf : {false ≡ true : Bool}) →
              matchEmpty (c-neq-ft hf) motive (λ _ → Le (suc a) b)) (compare-sound a b)
          (rewrite (sym Bool
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false))
                      (match (compare a b) motive (λ _ → Bool) | lt => true | eq => false | gt => false)
                      (c-with-nat-eq Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false)))
             motive (λ z → {z ≡ true : Bool}) in
           rewrite (sym Bool
                      (c-with-nat Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false)))
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false))
                      (c-with-nat-eq Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false))))
             motive (λ z → {z ≡ true : Bool}) in h0)

    def c-lt-false : evidence Π (+ a : Nat) → Π (+ b : Nat) →
                              Π (_ : {c-lt-nat a b ≡ false : Bool}) → Le b a :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (h0 : {c-lt-nat a b ≡ false : Bool}) →
        (match (compare a b) motive (λ (o : Ordering) →
           Π (_ : CompareAt a b o) →
           Π (_ : {(match o motive (λ _ → Bool) | lt => true | eq => false | gt => false) ≡ false : Bool}) →
           Le b a)
          | lt => λ (_ : Le (suc a) b) → λ (ht : {true ≡ false : Bool}) →
              matchEmpty (c-neq-ft (sym Bool true false ht)) motive (λ _ → Le b a)
          | eq => λ (heq : {a ≡ b : Nat}) → λ (_ : {false ≡ false : Bool}) →
              rewrite (sym Nat a b heq) motive (λ z → Le z a) in le-refl a
          | gt => λ (hgt : Le (suc b) a) → λ (_ : {false ≡ false : Bool}) →
              le-trans b (suc b) a (c-le-suc-step b) hgt) (compare-sound a b)
          (rewrite (sym Bool
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false))
                      (match (compare a b) motive (λ _ → Bool) | lt => true | eq => false | gt => false)
                      (c-with-nat-eq Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false)))
             motive (λ z → {z ≡ false : Bool}) in
           rewrite (sym Bool
                      (c-with-nat Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false)))
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false))
                      (c-with-nat-eq Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => false | gt => false))))
             motive (λ z → {z ≡ false : Bool}) in h0)

    def c-le-true : evidence Π (+ a : Nat) → Π (+ b : Nat) →
                             Π (_ : {c-le-nat a b ≡ true : Bool}) → Le a b :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (h0 : {c-le-nat a b ≡ true : Bool}) →
        (match (compare a b) motive (λ (o : Ordering) →
           Π (_ : CompareAt a b o) →
           Π (_ : {(match o motive (λ _ → Bool) | lt => true | eq => true | gt => false) ≡ true : Bool}) →
           Le a b)
          | lt => λ (hlt : Le (suc a) b) → λ (_ : {true ≡ true : Bool}) →
              le-trans a (suc a) b (c-le-suc-step a) hlt
          | eq => λ (heq : {a ≡ b : Nat}) → λ (_ : {true ≡ true : Bool}) →
              rewrite heq motive (λ z → Le z b) in le-refl b
          | gt => λ (_ : Le (suc b) a) → λ (hf : {false ≡ true : Bool}) →
              matchEmpty (c-neq-ft hf) motive (λ _ → Le a b)) (compare-sound a b)
          (rewrite (sym Bool
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false))
                      (match (compare a b) motive (λ _ → Bool) | lt => true | eq => true | gt => false)
                      (c-with-nat-eq Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false)))
             motive (λ z → {z ≡ true : Bool}) in
           rewrite (sym Bool
                      (c-with-nat Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false)))
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false))
                      (c-with-nat-eq Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false))))
             motive (λ z → {z ≡ true : Bool}) in h0)

    def c-le-false : evidence Π (+ a : Nat) → Π (+ b : Nat) →
                              Π (_ : {c-le-nat a b ≡ false : Bool}) → Le (suc b) a :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (h0 : {c-le-nat a b ≡ false : Bool}) →
        (match (compare a b) motive (λ (o : Ordering) →
           Π (_ : CompareAt a b o) →
           Π (_ : {(match o motive (λ _ → Bool) | lt => true | eq => true | gt => false) ≡ false : Bool}) →
           Le (suc b) a)
          | lt => λ (_ : Le (suc a) b) → λ (ht : {true ≡ false : Bool}) →
              matchEmpty (c-neq-ft (sym Bool true false ht)) motive (λ _ → Le (suc b) a)
          | eq => λ (_ : {a ≡ b : Nat}) → λ (ht : {true ≡ false : Bool}) →
              matchEmpty (c-neq-ft (sym Bool true false ht)) motive (λ _ → Le (suc b) a)
          | gt => λ (hgt : Le (suc b) a) → λ (_ : {false ≡ false : Bool}) → hgt) (compare-sound a b)
          (rewrite (sym Bool
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false))
                      (match (compare a b) motive (λ _ → Bool) | lt => true | eq => true | gt => false)
                      (c-with-nat-eq Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false)))
             motive (λ z → {z ≡ false : Bool}) in
           rewrite (sym Bool
                      (c-with-nat Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false)))
                      (c-with-nat Bool b (λ (+ vb : Nat) →
                        match (compare a vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false))
                      (c-with-nat-eq Bool a (λ (+ va : Nat) →
                        c-with-nat Bool b (λ (+ vb : Nat) →
                          match (compare va vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false))))
             motive (λ z → {z ≡ false : Bool}) in h0)
    """
    |> String.trim_trailing()
  end

  defp build_policy_defs([a0, a1], _policy_prog, pred, pol_prog_str) when not is_nil(pred) do
    """
    def survivor : run PredProg :=
      #{render_pred(pred)}

    def policy-prog : run PolicyProg :=
      #{pol_prog_str}

    def policy : run Π (+ s : State) → Action :=
      λ (+ s : State) →
        match (eval survivor s) motive (λ _ → Action)
          | true => #{a0}
          | false => #{a1}

    def policy-eq-eval-policy : evidence Π (+ s : State) → {policy s ≡ eval-policy policy-prog s : Action} :=
      λ (+ s : State) → refl
    """
    |> String.trim_trailing()
  end

  defp build_policy_defs(_actions, _policy_prog, nil, pol_prog_str) do
    """
    def policy-prog : run PolicyProg :=
      #{pol_prog_str}

    def policy : run Π (+ s : State) → Action :=
      λ (+ s : State) → eval-policy policy-prog s

    def policy-eq-eval-policy : evidence Π (+ s : State) → {policy s ≡ eval-policy policy-prog s : Action} :=
      λ (+ s : State) → refl
    """
    |> String.trim_trailing()
  end

  defp feature_pred_section(policy_defs) do
    """
    -- ---------------------------------------------------------------------------
    -- 2. General Linear Features, PredProg, PolicyProg, and Deployed Policy
    -- ---------------------------------------------------------------------------

    data Feature : Type where
      linFeat : Π (+ ps : NList) → Π (+ ns : NList) → Π (+ cl : Nat) → Π (+ cr : Nat) → Feature

    def eval-lin : run Π (ws : NList) → Π (+ d : Nat) → Π (+ s : State) → Nat :=
      λ (ws : NList) → λ (+ d : Nat) → λ (+ s : State) →
        match ws motive (λ _ → Nat)
          | nnil => 0
          | ncons w rest =>
              c-with-nat Nat (get-dim s d) (λ (+ u : Nat) →
                c-with-nat Nat (eval-lin rest (suc d) s) (λ (+ r : Nat) →
                  plus (times w u) r))

    def c-eval-lin-cons : evidence
        Π (+ w : Nat) → Π (+ rest : NList) → Π (+ d : Nat) → Π (+ s : State) →
        {eval-lin (ncons w rest) d s ≡ plus (times w (get-dim s d)) (eval-lin rest (suc d) s) : Nat} :=
      λ (+ w : Nat) → λ (+ rest : NList) → λ (+ d : Nat) → λ (+ s : State) →
        c-eq-trans Nat
          (eval-lin (ncons w rest) d s)
          (c-with-nat Nat (eval-lin rest (suc d) s) (λ (+ r : Nat) → plus (times w (get-dim s d)) r))
          (plus (times w (get-dim s d)) (eval-lin rest (suc d) s))
          (c-with-nat-eq Nat (get-dim s d) (λ (+ u : Nat) →
            c-with-nat Nat (eval-lin rest (suc d) s) (λ (+ r : Nat) → plus (times w u) r)))
          (c-with-nat-eq Nat (eval-lin rest (suc d) s) (λ (+ r : Nat) → plus (times w (get-dim s d)) r))

    def eval-feature : run Π (+ f : Feature) → Π (+ s : State) → Bool :=
      λ (+ f : Feature) → λ (+ s : State) →
        match f motive (λ _ → Bool)
          | linFeat ps ns cl cr =>
              c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr)

    data PredProg : Type where
      feat   : Π (+ f : Feature) → PredProg
      andp   : Π (+ q : PredProg) → Π (+ r : PredProg) → PredProg
      orp    : Π (+ q : PredProg) → Π (+ r : PredProg) → PredProg
      notp   : Π (+ q : PredProg) → PredProg
      truep  : PredProg
      falsep : PredProg

    def eval : run Π (p : PredProg) → Π (+ s : State) → Bool :=
      λ (p : PredProg) → λ (+ s : State) →
        match p motive (λ _ → Bool)
          | feat f => eval-feature f s
          | andp q r => and (eval q s) (eval r s)
          | orp q r => or (eval q s) (eval r s)
          | notp q => not (eval q s)
          | truep => true
          | falsep => false

    data PolicyProg : Type where
      paction : Π (+ a : Action) → PolicyProg
      pbranch : Π (+ p : PredProg) → Π (+ tb : PolicyProg) → Π (+ fb : PolicyProg) → PolicyProg

    def eval-policy : run Π (+ pp : PolicyProg) → Π (+ s : State) → Action :=
      λ (+ pp : PolicyProg) → λ (+ s : State) →
        match pp motive (λ _ → Action)
          | paction a => a
          | pbranch p tb fb =>
              (match (eval p s) motive (λ _ → Action)
                | true => eval-policy tb s
                | false => eval-policy fb s)

    #{policy_defs}
    """
    |> String.trim_trailing()
  end

  defp tightening_section do
    """
    -- ---------------------------------------------------------------------------
    -- 3. Sound Linear Hyperplane Box Tightening for Arbitrary PredProgs
    -- ---------------------------------------------------------------------------

    data BoxList : Type where
      blnil  : BoxList
      blcons : Π (+ b : Box) → Π (+ rest : BoxList) → BoxList

    def bl-append : evidence Π (xs : BoxList) → Π (ys : BoxList) → BoxList :=
      λ (xs : BoxList) → λ (ys : BoxList) →
        match xs motive (λ _ → BoxList)
          | blnil => ys
          | blcons b rest => blcons b (bl-append rest ys)

    def bl-bind : evidence Π (+ f : Π (+ b : Box) → BoxList) → Π (bs : BoxList) → BoxList :=
      λ (+ f : Π (+ b : Box) → BoxList) → λ (bs : BoxList) →
        match bs motive (λ _ → BoxList)
          | blnil => blnil
          | blcons b rest => bl-append (f b) (bl-bind f rest)

    def InBoxList : spec Π (bs : BoxList) → Π (+ s : State) → Type :=
      λ (bs : BoxList) → λ (+ s : State) →
        match bs motive (λ _ → Type)
          | blnil => Empty
          | blcons b rest => COr (InBox b s) (InBoxList rest s)

    def c-in-bl-append-l : evidence Π (xs : BoxList) → Π (ys : BoxList) → Π (+ s : State) →
                                    Π (_ : InBoxList xs s) → InBoxList (bl-append xs ys) s :=
      λ (xs : BoxList) → λ (ys : BoxList) → λ (+ s : State) →
        match xs motive (λ (as : BoxList) → Π (_ : InBoxList as s) → InBoxList (bl-append as ys) s)
          | blnil => λ (h : Empty) → matchEmpty h motive (λ _ → InBoxList ys s)
          | blcons b rest => λ (h : COr (InBox b s) (InBoxList rest s)) →
              match h motive (λ _ → COr (InBox b s) (InBoxList (bl-append rest ys) s))
                | cinl hb => cinl hb
                | cinr hr => cinr (c-in-bl-append-l rest ys s hr)

    def c-in-bl-append-r : evidence Π (xs : BoxList) → Π (ys : BoxList) → Π (+ s : State) →
                                    Π (_ : InBoxList ys s) → InBoxList (bl-append xs ys) s :=
      λ (xs : BoxList) → λ (ys : BoxList) → λ (+ s : State) →
        match xs motive (λ (as : BoxList) → Π (_ : InBoxList ys s) → InBoxList (bl-append as ys) s)
          | blnil => λ (h : InBoxList ys s) → h
          | blcons b rest => λ (h : InBoxList ys s) → cinr (c-in-bl-append-r rest ys s h)

    def c-in-bl-bind : evidence
        Π (+ f : Π (+ b : Box) → BoxList) → Π (bs : BoxList) → Π (+ s : State) →
        Π (+ hf : Π (+ b : Box) → Π (_ : InBox b s) → InBoxList (f b) s) →
        Π (_ : InBoxList bs s) →
        InBoxList (bl-bind f bs) s :=
      λ (+ f : Π (+ b : Box) → BoxList) → λ (bs : BoxList) → λ (+ s : State) →
      λ (+ hf : Π (+ b : Box) → Π (_ : InBox b s) → InBoxList (f b) s) →
        match bs motive (λ (xs : BoxList) → Π (_ : InBoxList xs s) → InBoxList (bl-bind f xs) s)
          | blnil => λ (h : Empty) → matchEmpty h motive (λ _ → Empty)
          | blcons b rest => λ (h : COr (InBox b s) (InBoxList rest s)) →
              match h motive (λ _ → InBoxList (bl-append (f b) (bl-bind f rest)) s)
                | cinl hb => c-in-bl-append-l (f b) (bl-bind f rest) s (hf b hb)
                | cinr hr => c-in-bl-append-r (f b) (bl-bind f rest) s (c-in-bl-bind f rest s hf hr)

    def box-sub-bool : evidence Π (a : Box) → Π (b : Box) → Bool :=
      λ (a : Box) → λ (b : Box) →
        match b motive (λ _ → Bool)
          | bnil => true
          | bcons blo bhi brest =>
              (match a motive (λ _ → Bool)
                | bnil => false
                | bcons alo ahi arest =>
                    and (and (c-le-nat blo alo) (c-le-nat ahi bhi)) (box-sub-bool arest brest))

    def c-box-sub-at-sound : evidence
        Π (b : Box) → Π (a : Box) → Π (d : Nat) → Π (+ s : State) →
        Π (_ : InBoxAt d a s) → Π (_ : {box-sub-bool a b ≡ true : Bool}) →
        InBoxAt d b s :=
      λ (b : Box) →
        match b motive (λ (bx : Box) → Π (a : Box) → Π (d : Nat) → Π (+ s : State) →
          Π (_ : InBoxAt d a s) → Π (_ : {box-sub-bool a bx ≡ true : Bool}) → InBoxAt d bx s)
          | bnil => λ (a : Box) → λ (d : Nat) → λ (+ s : State) →
                    λ (_ : InBoxAt d a s) → λ (_ : {true ≡ true : Bool}) → tt
          | bcons blo bhi brest => λ (a : Box) →
              match a motive (λ (ax : Box) → Π (d : Nat) → Π (+ s : State) →
                Π (_ : InBoxAt d ax s) → Π (_ : {box-sub-bool ax (bcons blo bhi brest) ≡ true : Bool}) →
                InBoxAt d (bcons blo bhi brest) s)
                | bnil => λ (d : Nat) → λ (+ s : State) → λ (_ : Unit) → λ (hf : {false ≡ true : Bool}) →
                    matchEmpty (c-neq-ft hf) motive (λ _ → InBoxAt d (bcons blo bhi brest) s)
                | bcons alo ahi arest => λ (d : Nat) → λ (+ s : State) →
                    λ (ha : (Le alo (get-dim s d) × Le (get-dim s d) ahi) × InBoxAt (suc d) arest s) →
                    λ (hsub : {and (and (c-le-nat blo alo) (c-le-nat ahi bhi)) (box-sub-bool arest brest) ≡ true : Bool}) →
                      let (hpair, hrest) = c-andb-split (and (c-le-nat blo alo) (c-le-nat ahi bhi)) (box-sub-bool arest brest) hsub in
                      let (hloB, hhiB) = c-andb-split (c-le-nat blo alo) (c-le-nat ahi bhi) hpair in
                      let (hcur, hRest) = ha in
                      let (hauLo, hauHi) = hcur in
                      ((le-trans blo alo (get-dim s d) (c-le-true blo alo hloB) hauLo,
                        le-trans (get-dim s d) ahi bhi hauHi (c-le-true ahi bhi hhiB)),
                       c-box-sub-at-sound brest arest (suc d) s hRest hrest)

    def box-nonempty-bool : evidence Π (b : Box) → Bool :=
      λ (b : Box) →
        match b motive (λ _ → Bool)
          | bnil => true
          | bcons lo hi rest => and (c-le-nat lo hi) (box-nonempty-bool rest)

    def c-box-nonempty-false-absurd : evidence
        Π (b : Box) → Π (d : Nat) → Π (+ s : State) →
        Π (_ : InBoxAt d b s) → Π (_ : {box-nonempty-bool b ≡ false : Bool}) → Empty :=
      λ (b : Box) →
        match b motive (λ (bx : Box) → Π (d : Nat) → Π (+ s : State) →
          Π (_ : InBoxAt d bx s) → Π (_ : {box-nonempty-bool bx ≡ false : Bool}) → Empty)
          | bnil => λ (d : Nat) → λ (+ s : State) → λ (_ : Unit) → λ (ht : {true ≡ false : Bool}) →
              c-neq-ft (sym Bool true false ht)
          | bcons lo hi rest => λ (d : Nat) → λ (+ s : State) →
              λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
              λ (hf : {and (c-le-nat lo hi) (box-nonempty-bool rest) ≡ false : Bool}) →
                let (hcur, hRest) = hb in
                let (hlo, hhi) = hcur in
                (match (c-le-nat lo hi) motive (λ (fl : Bool) →
                   Π (_ : {c-le-nat lo hi ≡ fl : Bool}) →
                   Π (_ : {and fl (box-nonempty-bool rest) ≡ false : Bool}) → Empty)
                  | true => λ (_ : {c-le-nat lo hi ≡ true : Bool}) →
                            λ (hrf : {box-nonempty-bool rest ≡ false : Bool}) →
                      c-box-nonempty-false-absurd rest (suc d) s hRest hrf
                  | false => λ (hlf : {c-le-nat lo hi ≡ false : Bool}) →
                             λ (_ : {false ≡ false : Bool}) →
                      c-le-not-gt lo hi (le-trans lo (get-dim s d) hi hlo hhi) (c-le-false lo hi hlf)) refl hf

    def box-lin-min : evidence Π (ws : NList) → Π (b : Box) → Nat :=
      λ (ws : NList) → λ (b : Box) →
        match ws motive (λ _ → Nat)
          | nnil => 0
          | ncons w wr =>
              (match b motive (λ _ → Nat)
                | bnil => 0
                | bcons lo _ br =>
                    c-with-nat Nat (box-lin-min wr br) (λ (+ r : Nat) → plus (times w lo) r))

    def box-lin-max : evidence Π (ws : NList) → Π (b : Box) → Nat :=
      λ (ws : NList) → λ (b : Box) →
        match ws motive (λ _ → Nat)
          | nnil => 0
          | ncons w wr =>
              (match b motive (λ _ → Nat)
                | bnil => 0
                | bcons _ hi br =>
                    c-with-nat Nat (box-lin-max wr br) (λ (+ r : Nat) → plus (times w hi) r))

    def c-box-lin-min-le : evidence
        Π (ws : NList) → Π (b : Box) → Π (d : Nat) → Π (+ s : State) →
        Π (_ : InBoxAt d b s) → Le (box-lin-min ws b) (eval-lin ws d s) :=
      λ (ws : NList) →
        match ws motive (λ (w0 : NList) → Π (b : Box) → Π (d : Nat) → Π (+ s : State) →
          Π (_ : InBoxAt d b s) → Le (box-lin-min w0 b) (eval-lin w0 d s))
          | nnil => λ (b : Box) → λ (d : Nat) → λ (+ s : State) → λ (_ : InBoxAt d b s) → tt
          | ncons w wr => λ (b : Box) →
              match b motive (λ (bx : Box) → Π (d : Nat) → Π (+ s : State) →
                Π (_ : InBoxAt d bx s) → Le (box-lin-min (ncons w wr) bx) (eval-lin (ncons w wr) d s))
                | bnil => λ (d : Nat) → λ (+ s : State) → λ (_ : Unit) → tt
                | bcons lo hi br => λ (d : Nat) → λ (+ s : State) →
                    λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) br s) →
                      let (hcur, hRest) = hb in
                      let (hlo, _) = hcur in
                      rewrite (c-with-nat-eq Nat (box-lin-min wr br) (λ (+ r : Nat) → plus (times w lo) r))
                        motive (λ z → Le z (eval-lin (ncons w wr) d s)) in
                      rewrite (c-eval-lin-cons w wr d s)
                        motive (λ z → Le (plus (times w lo) (box-lin-min wr br)) z) in
                      c-plus-mono (times w lo) (times w (get-dim s d)) (box-lin-min wr br) (eval-lin wr (suc d) s)
                        (c-times-mono-right w lo (get-dim s d) hlo)
                        (c-box-lin-min-le wr br (suc d) s hRest)

    def FitLen : spec Π (ws : NList) → Π (b : Box) → Type :=
      λ (ws : NList) → λ (b : Box) →
        match ws motive (λ _ → Type)
          | nnil => Unit
          | ncons _ wr =>
              (match b motive (λ _ → Type)
                | bnil => Empty
                | bcons _ _ br => FitLen wr br)

    def fit-len-bool : evidence Π (ws : NList) → Π (b : Box) → Bool :=
      λ (ws : NList) → λ (b : Box) →
        match ws motive (λ _ → Bool)
          | nnil => true
          | ncons _ wr =>
              (match b motive (λ _ → Bool)
                | bnil => false
                | bcons _ _ br => fit-len-bool wr br)

    def c-fit-len-sound : evidence Π (ws : NList) → Π (b : Box) →
                                   Π (_ : {fit-len-bool ws b ≡ true : Bool}) → FitLen ws b :=
      λ (ws : NList) →
        match ws motive (λ (w0 : NList) → Π (b : Box) → Π (_ : {fit-len-bool w0 b ≡ true : Bool}) → FitLen w0 b)
          | nnil => λ (b : Box) → λ (_ : {true ≡ true : Bool}) → tt
          | ncons w wr => λ (b : Box) →
              match b motive (λ (bx : Box) → Π (_ : {fit-len-bool (ncons w wr) bx ≡ true : Bool}) → FitLen (ncons w wr) bx)
                | bnil => λ (hf : {false ≡ true : Bool}) → c-neq-ft hf
                | bcons _ _ br => λ (h : {fit-len-bool wr br ≡ true : Bool}) → c-fit-len-sound wr br h

    def c-box-lin-max-ge : evidence
        Π (ws : NList) → Π (b : Box) → Π (d : Nat) → Π (+ s : State) →
        Π (_ : FitLen ws b) → Π (_ : InBoxAt d b s) →
        Le (eval-lin ws d s) (box-lin-max ws b) :=
      λ (ws : NList) →
        match ws motive (λ (w0 : NList) → Π (b : Box) → Π (d : Nat) → Π (+ s : State) →
          Π (_ : FitLen w0 b) → Π (_ : InBoxAt d b s) → Le (eval-lin w0 d s) (box-lin-max w0 b))
          | nnil => λ (b : Box) → λ (d : Nat) → λ (+ s : State) → λ (_ : Unit) → λ (_ : InBoxAt d b s) → tt
          | ncons w wr => λ (b : Box) →
              match b motive (λ (bx : Box) → Π (d : Nat) → Π (+ s : State) →
                Π (_ : FitLen (ncons w wr) bx) → Π (_ : InBoxAt d bx s) →
                Le (eval-lin (ncons w wr) d s) (box-lin-max (ncons w wr) bx))
                | bnil => λ (d : Nat) → λ (+ s : State) → λ (hfit : Empty) → λ (_ : Unit) →
                    matchEmpty hfit motive (λ _ → Le (eval-lin (ncons w wr) d s) 0)
                | bcons lo hi br => λ (d : Nat) → λ (+ s : State) →
                    λ (hfit : FitLen wr br) →
                    λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) br s) →
                      let (hcur, hRest) = hb in
                      let (_, hhi) = hcur in
                      rewrite (c-with-nat-eq Nat (box-lin-max wr br) (λ (+ r : Nat) → plus (times w hi) r))
                        motive (λ z → Le (eval-lin (ncons w wr) d s) z) in
                      rewrite (c-eval-lin-cons w wr d s)
                        motive (λ z → Le z (plus (times w hi) (box-lin-max wr br))) in
                      c-plus-mono (times w (get-dim s d)) (times w hi) (eval-lin wr (suc d) s) (box-lin-max wr br)
                        (c-times-mono-right w (get-dim s d) hi hhi)
                        (c-box-lin-max-ge wr br (suc d) s hfit hRest)

    def tighten-hi-coord : evidence Π (+ wl : Nat) → Π (+ hi : Nat) → Π (+ rhsMax : Nat) → Π (+ otherMin : Nat) → Nat :=
      λ (+ wl : Nat) → λ (+ hi : Nat) → λ (+ rhsMax : Nat) → λ (+ otherMin : Nat) →
        match wl motive (λ _ → Nat)
          | 0 => hi
          | suc w1 => min hi (quot (minus rhsMax otherMin) (suc w1))

    def tighten-lo-coord : evidence Π (+ wr : Nat) → Π (+ lo : Nat) → Π (+ lhsMin : Nat) → Π (+ otherMax : Nat) → Nat :=
      λ (+ wr : Nat) → λ (+ lo : Nat) → λ (+ lhsMin : Nat) → λ (+ otherMax : Nat) →
        match wr motive (λ _ → Nat)
          | 0 => lo
          | suc w1 => max lo (quot (plus (minus lhsMin otherMax) w1) (suc w1))

    def nhead : evidence Π (ws : NList) → Nat :=
      λ (ws : NList) → match ws motive (λ _ → Nat) | nnil => 0 | ncons w _ => w

    def ntail : evidence Π (ws : NList) → NList :=
      λ (ws : NList) → match ws motive (λ _ → NList) | nnil => nnil | ncons _ r => r

    def tighten-walk : evidence
        Π (b : Box) → Π (+ ls : NList) → Π (+ rs : NList) →
        Π (+ cL : Nat) → Π (+ cR : Nat) →
        Π (+ lhsMin : Nat) → Π (+ rhsMax : Nat) →
        Π (+ preLMin : Nat) → Π (+ preRMax : Nat) → Box :=
      λ (b : Box) →
        match b motive (λ _ →
          Π (+ ls : NList) → Π (+ rs : NList) →
          Π (+ cL : Nat) → Π (+ cR : Nat) →
          Π (+ lhsMin : Nat) → Π (+ rhsMax : Nat) →
          Π (+ preLMin : Nat) → Π (+ preRMax : Nat) → Box)
          | bnil => λ (+ _ : NList) → λ (+ _ : NList) → λ (+ _ : Nat) → λ (+ _ : Nat) →
                    λ (+ _ : Nat) → λ (+ _ : Nat) → λ (+ _ : Nat) → λ (+ _ : Nat) → bnil
          | bcons lo hi br => λ (+ ls : NList) → λ (+ rs : NList) →
              λ (+ cL : Nat) → λ (+ cR : Nat) →
              λ (+ lhsMin : Nat) → λ (+ rhsMax : Nat) →
              λ (+ preLMin : Nat) → λ (+ preRMax : Nat) →
                bcons
                  (c-with-nat Nat (box-lin-max (ntail rs) br) (λ (+ rm : Nat) →
                    tighten-lo-coord (nhead rs) lo lhsMin (plus preRMax (plus rm cR))))
                  (c-with-nat Nat (box-lin-min (ntail ls) br) (λ (+ lm : Nat) →
                    tighten-hi-coord (nhead ls) hi rhsMax (plus preLMin (plus lm cL))))
                  (tighten-walk br (ntail ls) (ntail rs) cL cR lhsMin rhsMax
                    (c-with-nat Nat (nhead ls) (λ (+ wl : Nat) → plus preLMin (times wl lo)))
                    (c-with-nat Nat (nhead rs) (λ (+ wr : Nat) → plus preRMax (times wr hi))))

    def tighten-le-with-bounds : evidence
        Π (+ ls : NList) → Π (+ cL : Nat) → Π (+ rs : NList) → Π (+ cR : Nat) →
        Π (+ b : Box) → Π (+ lhsMin : Nat) → Π (+ rhsMax : Nat) → BoxList :=
      λ (+ ls : NList) → λ (+ cL : Nat) → λ (+ rs : NList) → λ (+ cR : Nat) →
      λ (+ b : Box) → λ (+ lhsMin : Nat) → λ (+ rhsMax : Nat) →
        match (c-le-nat lhsMin rhsMax) motive (λ _ → BoxList)
          | true =>
              (match (box-nonempty-bool (tighten-walk b ls rs cL cR lhsMin rhsMax 0 0)) motive (λ _ → BoxList)
                | true => blcons (tighten-walk b ls rs cL cR lhsMin rhsMax 0 0) blnil
                | false => blnil)
          | false => blnil

    def tighten-le-box : evidence Π (+ ls : NList) → Π (+ cL : Nat) → Π (+ rs : NList) → Π (+ cR : Nat) →
                             Π (+ b : Box) → BoxList :=
      λ (+ ls : NList) → λ (+ cL : Nat) → λ (+ rs : NList) → λ (+ cR : Nat) → λ (+ b : Box) →
        match (and (fit-len-bool ls b) (fit-len-bool rs b)) motive (λ _ → BoxList)
          | true =>
              c-with-nat BoxList (box-lin-min ls b) (λ (+ bm : Nat) →
                c-with-nat BoxList (box-lin-max rs b) (λ (+ bx : Nat) →
                  tighten-le-with-bounds ls cL rs cR b (plus bm cL) (plus bx cR)))
          | false => blcons b blnil

    def c-in-box-at-copy : evidence Π (b : Box) → Π (d : Nat) → Π (+ s : State) →
                                    Π (_ : InBoxAt d b s) → InBoxAt d b s × InBoxAt d b s :=
      λ (b : Box) →
        match b motive (λ (bx : Box) → Π (d : Nat) → Π (+ s : State) →
          Π (_ : InBoxAt d bx s) → InBoxAt d bx s × InBoxAt d bx s)
          | bnil => λ (d : Nat) → λ (+ s : State) → λ (_ : Unit) → (tt, tt)
          | bcons lo hi rest => λ (d : Nat) → λ (+ s : State) →
              λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                let (hc, ht) = hb in
                let (hlo, hhi) = hc in
                let (hlo1, hlo2) = c-le-copy lo (get-dim s d) hlo in
                let (hhi1, hhi2) = c-le-copy (get-dim s d) hi hhi in
                let (ht1, ht2) = c-in-box-at-copy rest (suc d) s ht in
                (((hlo1, hhi1), ht1), ((hlo2, hhi2), ht2))

    def c-le-min-left-ge : evidence Π (b : Nat) → Π (c : Nat) → Π (_ : Le b c) → Le b (min b c) :=
      λ (b : Nat) →
        match b motive (λ (x : Nat) → Π (c : Nat) → Π (_ : Le x c) → Le x (min x c))
          | 0 => λ (c : Nat) → λ (_ : Unit) → tt
          | suc b1 => λ (c : Nat) →
              match c motive (λ (y : Nat) → Π (_ : Le (suc b1) y) → Le (suc b1) (min (suc b1) y))
                | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (suc b1) 0)
                | suc c1 => λ (h : Le b1 c1) → c-le-min-left-ge b1 c1 h

    def c-le-min-right-ge : evidence Π (b : Nat) → Π (c : Nat) → Π (_ : Le c b) → Le c (min b c) :=
      λ (b : Nat) →
        match b motive (λ (x : Nat) → Π (c : Nat) → Π (_ : Le c x) → Le c (min x c))
          | 0 => λ (c : Nat) →
              match c motive (λ (y : Nat) → Π (_ : Le y 0) → Le y (min 0 y))
                | 0 => λ (_ : Unit) → tt
                | suc c1 => λ (h : Empty) → matchEmpty h motive (λ _ → Le (suc c1) 0)
          | suc b1 => λ (c : Nat) →
              match c motive (λ (y : Nat) → Π (_ : Le y (suc b1)) → Le y (min (suc b1) y))
                | 0 => λ (_ : Unit) → tt
                | suc c1 => λ (h : Le c1 b1) → c-le-min-right-ge b1 c1 h

    def c-le-min-both : evidence Π (+ a : Nat) → Π (+ b : Nat) → Π (+ c : Nat) →
                                 Π (_ : Le a b) → Π (_ : Le a c) → Le a (min b c) :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (+ c : Nat) →
      λ (hab : Le a b) → λ (hac : Le a c) →
        match (c-le-total b c) motive (λ _ → Le a (min b c))
          | cinl hbc => le-trans a b (min b c) hab (c-le-min-left-ge b c hbc)
          | cinr hcb => le-trans a c (min b c) hac
                          (c-le-min-right-ge b c (le-trans c (suc c) b (c-le-suc-step c) hcb))

    def c-max-idem : evidence Π (c : Nat) → Le (max c c) c :=
      λ (c : Nat) →
        match c motive (λ (x : Nat) → Le (max x x) x)
          | 0 => tt
          | suc c1 => c-max-idem c1

    def c-le-max-both : evidence Π (+ a : Nat) → Π (+ b : Nat) → Π (+ c : Nat) →
                                 Π (_ : Le a c) → Π (_ : Le b c) → Le (max a b) c :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (+ c : Nat) →
      λ (hac : Le a c) → λ (hbc : Le b c) →
        le-trans (max a b) (max c c) c
          (le-trans (max a b) (max c b) (max c c) (max-mono-left a c b hac) (max-mono-right c b c hbc))
          (c-max-idem c)

    def c-eval-lin-head-tail : evidence Π (ws : NList) → Π (+ d : Nat) → Π (+ s : State) →
                                        {eval-lin ws d s ≡ plus (times (nhead ws) (get-dim s d)) (eval-lin (ntail ws) (suc d) s) : Nat} :=
      λ (ws : NList) → λ (+ d : Nat) → λ (+ s : State) →
        match ws motive (λ (w0 : NList) →
          {eval-lin w0 d s ≡ plus (times (nhead w0) (get-dim s d)) (eval-lin (ntail w0) (suc d) s) : Nat})
          | nnil =>
              sym Nat (plus (times 0 (get-dim s d)) 0) 0
                (c-eq-trans Nat (plus (times 0 (get-dim s d)) 0) (times 0 (get-dim s d)) 0
                  (c-plus-zero (times 0 (get-dim s d)))
                  (c-times-zero-left (get-dim s d)))
          | ncons w wr => c-eval-lin-cons w wr d s

    def c-fit-ntail : evidence Π (ws : NList) → Π (+ lo : Nat) → Π (+ hi : Nat) → Π (br : Box) →
                               Π (_ : FitLen ws (bcons lo hi br)) → FitLen (ntail ws) br :=
      λ (ws : NList) → λ (+ lo : Nat) → λ (+ hi : Nat) → λ (br : Box) →
        match ws motive (λ (w0 : NList) → Π (_ : FitLen w0 (bcons lo hi br)) → FitLen (ntail w0) br)
          | nnil => λ (_ : Unit) → tt
          | ncons _ wr => λ (h : FitLen wr br) → h

    def c-plus-mid-swap : evidence Π (+ a : Nat) → Π (+ b : Nat) → Π (+ c : Nat) →
                                   {plus a (plus b c) ≡ plus b (plus a c) : Nat} :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (+ c : Nat) →
        c-eq-trans Nat (plus a (plus b c)) (plus (plus a b) c) (plus b (plus a c))
          (sym Nat (plus (plus a b) c) (plus a (plus b c)) (c-plus-assoc a b c))
          (c-eq-trans Nat (plus (plus a b) c) (plus (plus b a) c) (plus b (plus a c))
            (cong Nat Nat (λ (z : Nat) → plus z c) (plus a b) (plus b a) (c-plus-comm a b))
            (c-plus-assoc b a c))

    def c-rearrange-lin-split : evidence
        Π (+ pre : Nat) → Π (+ ws : NList) → Π (+ d : Nat) → Π (+ s : State) → Π (+ c : Nat) →
        {plus pre (plus (eval-lin ws d s) c)
         ≡ plus (times (nhead ws) (get-dim s d)) (plus pre (plus (eval-lin (ntail ws) (suc d) s) c)) : Nat} :=
      λ (+ pre : Nat) → λ (+ ws : NList) → λ (+ d : Nat) → λ (+ s : State) → λ (+ c : Nat) →
        c-eq-trans Nat
          (plus pre (plus (eval-lin ws d s) c))
          (plus pre (plus (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c)))
          (plus (times (nhead ws) (get-dim s d)) (plus pre (plus (eval-lin (ntail ws) (suc d) s) c)))
          (cong Nat Nat (λ (z : Nat) → plus pre z)
            (plus (eval-lin ws d s) c)
            (plus (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c))
            (c-eq-trans Nat
              (plus (eval-lin ws d s) c)
              (plus (plus (times (nhead ws) (get-dim s d)) (eval-lin (ntail ws) (suc d) s)) c)
              (plus (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c))
              (cong Nat Nat (λ (z : Nat) → plus z c)
                (eval-lin ws d s)
                (plus (times (nhead ws) (get-dim s d)) (eval-lin (ntail ws) (suc d) s))
                (c-eval-lin-head-tail ws d s))
              (c-plus-assoc (times (nhead ws) (get-dim s d)) (eval-lin (ntail ws) (suc d) s) c)))
          (c-plus-mid-swap pre (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c))

    def c-rearrange-lin-step : evidence
        Π (+ pre : Nat) → Π (+ ws : NList) → Π (+ d : Nat) → Π (+ s : State) → Π (+ c : Nat) →
        {plus pre (plus (eval-lin ws d s) c)
         ≡ plus (plus pre (times (nhead ws) (get-dim s d))) (plus (eval-lin (ntail ws) (suc d) s) c) : Nat} :=
      λ (+ pre : Nat) → λ (+ ws : NList) → λ (+ d : Nat) → λ (+ s : State) → λ (+ c : Nat) →
        c-eq-trans Nat
          (plus pre (plus (eval-lin ws d s) c))
          (plus pre (plus (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c)))
          (plus (plus pre (times (nhead ws) (get-dim s d))) (plus (eval-lin (ntail ws) (suc d) s) c))
          (cong Nat Nat (λ (z : Nat) → plus pre z)
            (plus (eval-lin ws d s) c)
            (plus (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c))
            (c-eq-trans Nat
              (plus (eval-lin ws d s) c)
              (plus (plus (times (nhead ws) (get-dim s d)) (eval-lin (ntail ws) (suc d) s)) c)
              (plus (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c))
              (cong Nat Nat (λ (z : Nat) → plus z c)
                (eval-lin ws d s)
                (plus (times (nhead ws) (get-dim s d)) (eval-lin (ntail ws) (suc d) s))
                (c-eval-lin-head-tail ws d s))
              (c-plus-assoc (times (nhead ws) (get-dim s d)) (eval-lin (ntail ws) (suc d) s) c)))
          (sym Nat
            (plus (plus pre (times (nhead ws) (get-dim s d))) (plus (eval-lin (ntail ws) (suc d) s) c))
            (plus pre (plus (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c)))
            (c-plus-assoc pre (times (nhead ws) (get-dim s d)) (plus (eval-lin (ntail ws) (suc d) s) c)))

    def c-tighten-hi-sound : evidence
        Π (+ wl : Nat) → Π (+ u : Nat) → Π (+ hi : Nat) →
        Π (+ rhsMax : Nat) → Π (+ otherMin : Nat) → Π (+ otherS : Nat) →
        Π (_ : Le u hi) →
        Π (_ : Le otherMin otherS) →
        Π (_ : Le (plus (times wl u) otherS) rhsMax) →
        Le u (tighten-hi-coord wl hi rhsMax otherMin) :=
      λ (+ wl : Nat) → λ (+ u : Nat) → λ (+ hi : Nat) →
      λ (+ rhsMax : Nat) → λ (+ otherMin : Nat) → λ (+ otherS : Nat) →
        match wl motive (λ (w : Nat) →
          Π (_ : Le u hi) → Π (_ : Le otherMin otherS) →
          Π (_ : Le (plus (times w u) otherS) rhsMax) →
          Le u (tighten-hi-coord w hi rhsMax otherMin))
          | 0 => λ (hhi : Le u hi) → λ (_ : Le otherMin otherS) →
                 λ (_ : Le (plus (times 0 u) otherS) rhsMax) → hhi
          | suc w1 => λ (hhi : Le u hi) → λ (hoth : Le otherMin otherS) →
                      λ (hsum : Le (plus (times (suc w1) u) otherS) rhsMax) →
              c-le-min-both u hi (quot (minus rhsMax otherMin) (suc w1)) hhi
                (c-le-div-upper w1 u (minus rhsMax otherMin)
                  (rewrite (sym Nat (minus (plus (times (suc w1) u) otherMin) otherMin)
                                    (times (suc w1) u)
                                    (c-minus-add-right (times (suc w1) u) otherMin))
                     motive (λ z → Le z (minus rhsMax otherMin)) in
                   c-minus-mono-left otherMin (plus (times (suc w1) u) otherMin) rhsMax
                     (le-trans (plus (times (suc w1) u) otherMin) (plus (times (suc w1) u) otherS) rhsMax
                       (plus-mono-right otherMin otherS (times (suc w1) u) hoth) hsum)))

    def c-tighten-lo-sound : evidence
        Π (+ wr : Nat) → Π (+ u : Nat) → Π (+ lo : Nat) →
        Π (+ lhsMin : Nat) → Π (+ otherMax : Nat) → Π (+ otherS : Nat) →
        Π (_ : Le lo u) →
        Π (_ : Le otherS otherMax) →
        Π (_ : Le lhsMin (plus (times wr u) otherS)) →
        Le (tighten-lo-coord wr lo lhsMin otherMax) u :=
      λ (+ wr : Nat) → λ (+ u : Nat) → λ (+ lo : Nat) →
      λ (+ lhsMin : Nat) → λ (+ otherMax : Nat) → λ (+ otherS : Nat) →
        match wr motive (λ (w : Nat) →
          Π (_ : Le lo u) → Π (_ : Le otherS otherMax) →
          Π (_ : Le lhsMin (plus (times w u) otherS)) →
          Le (tighten-lo-coord w lo lhsMin otherMax) u)
          | 0 => λ (hlo : Le lo u) → λ (_ : Le otherS otherMax) →
                 λ (_ : Le lhsMin (plus (times 0 u) otherS)) → hlo
          | suc w1 => λ (hlo : Le lo u) → λ (hoth : Le otherS otherMax) →
                      λ (hsum : Le lhsMin (plus (times (suc w1) u) otherS)) →
              c-le-max-both lo (quot (plus (minus lhsMin otherMax) w1) (suc w1)) u hlo
                (c-le-div-lower w1 (minus lhsMin otherMax) u
                  (rewrite (sym Nat (minus (plus (times (suc w1) u) otherMax) otherMax)
                                    (times (suc w1) u)
                                    (c-minus-add-right (times (suc w1) u) otherMax))
                     motive (λ z → Le (minus lhsMin otherMax) z) in
                   c-minus-mono-left otherMax lhsMin (plus (times (suc w1) u) otherMax)
                     (le-trans lhsMin (plus (times (suc w1) u) otherS) (plus (times (suc w1) u) otherMax)
                       hsum (plus-mono-right otherS otherMax (times (suc w1) u) hoth))))

    def c-tighten-walk-sound : evidence
        Π (b : Box) → Π (+ ls : NList) → Π (+ rs : NList) → Π (+ d : Nat) → Π (+ s : State) →
        Π (+ cL : Nat) → Π (+ cR : Nat) →
        Π (+ lhsMin : Nat) → Π (+ rhsMax : Nat) →
        Π (+ preLMin : Nat) → Π (+ preLS : Nat) →
        Π (+ preRMax : Nat) → Π (+ preRS : Nat) →
        Π (_ : FitLen rs b) →
        Π (_ : InBoxAt d b s) →
        Π (_ : Le preLMin preLS) →
        Π (_ : Le (plus preLS (plus (eval-lin ls d s) cL)) rhsMax) →
        Π (_ : Le preRS preRMax) →
        Π (_ : Le lhsMin (plus preRS (plus (eval-lin rs d s) cR))) →
        InBoxAt d (tighten-walk b ls rs cL cR lhsMin rhsMax preLMin preRMax) s :=
      λ (b : Box) →
        match b motive (λ (bx : Box) →
          Π (+ ls : NList) → Π (+ rs : NList) → Π (+ d : Nat) → Π (+ s : State) →
          Π (+ cL : Nat) → Π (+ cR : Nat) →
          Π (+ lhsMin : Nat) → Π (+ rhsMax : Nat) →
          Π (+ preLMin : Nat) → Π (+ preLS : Nat) →
          Π (+ preRMax : Nat) → Π (+ preRS : Nat) →
          Π (_ : FitLen rs bx) →
          Π (_ : InBoxAt d bx s) →
          Π (_ : Le preLMin preLS) →
          Π (_ : Le (plus preLS (plus (eval-lin ls d s) cL)) rhsMax) →
          Π (_ : Le preRS preRMax) →
          Π (_ : Le lhsMin (plus preRS (plus (eval-lin rs d s) cR))) →
          InBoxAt d (tighten-walk bx ls rs cL cR lhsMin rhsMax preLMin preRMax) s)
          | bnil => λ (+ ls : NList) → λ (+ rs : NList) → λ (+ d : Nat) → λ (+ s : State) →
                    λ (+ cL : Nat) → λ (+ cR : Nat) → λ (+ lhsMin : Nat) → λ (+ rhsMax : Nat) →
                    λ (+ preLMin : Nat) → λ (+ preLS : Nat) → λ (+ preRMax : Nat) → λ (+ preRS : Nat) →
                    λ (_ : FitLen rs bnil) → λ (_ : Unit) →
                    λ (_ : Le preLMin preLS) → λ (_ : Le (plus preLS (plus (eval-lin ls d s) cL)) rhsMax) →
                    λ (_ : Le preRS preRMax) → λ (_ : Le lhsMin (plus preRS (plus (eval-lin rs d s) cR))) → tt
          | bcons lo hi br => λ (+ ls : NList) → λ (+ rs : NList) → λ (+ d : Nat) → λ (+ s : State) →
              λ (+ cL : Nat) → λ (+ cR : Nat) →
              λ (+ lhsMin : Nat) → λ (+ rhsMax : Nat) →
              λ (+ preLMin : Nat) → λ (+ preLS : Nat) →
              λ (+ preRMax : Nat) → λ (+ preRS : Nat) →
              λ (hfitR : FitLen rs (bcons lo hi br)) →
              λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) br s) →
              λ (hpl : Le preLMin preLS) →
              λ (hLbound : Le (plus preLS (plus (eval-lin ls d s) cL)) rhsMax) →
              λ (hpr : Le preRS preRMax) →
              λ (hRbound : Le lhsMin (plus preRS (plus (eval-lin rs d s) cR))) →
                let (hc, htail0) = hb in
                let (hlo0, hhi0) = hc in
                let (hlo1, hlo2) = c-le-copy lo (get-dim s d) hlo0 in
                let (hhi1, hhi2) = c-le-copy (get-dim s d) hi hhi0 in
                let (ht1, ht23) = c-in-box-at-copy br (suc d) s htail0 in
                let (ht2, ht3) = c-in-box-at-copy br (suc d) s ht23 in
                let (hpl1, hpl2) = c-le-copy preLMin preLS hpl in
                let (hpr1, hpr2) = c-le-copy preRS preRMax hpr in
                let (hLb1, hLb2) = c-le-copy (plus preLS (plus (eval-lin ls d s) cL)) rhsMax hLbound in
                let (hRb1, hRb2) = c-le-copy lhsMin (plus preRS (plus (eval-lin rs d s) cR)) hRbound in
                ((rewrite (c-with-nat-eq Nat (box-lin-max (ntail rs) br)
                             (λ (+ rm : Nat) → tighten-lo-coord (nhead rs) lo lhsMin (plus preRMax (plus rm cR))))
                    motive (λ z → Le z (get-dim s d)) in
                  c-tighten-lo-sound (nhead rs) (get-dim s d) lo lhsMin
                    (plus preRMax (plus (box-lin-max (ntail rs) br) cR))
                    (plus preRS (plus (eval-lin (ntail rs) (suc d) s) cR))
                    hlo1
                    (c-plus-mono preRS preRMax
                      (plus (eval-lin (ntail rs) (suc d) s) cR) (plus (box-lin-max (ntail rs) br) cR)
                      hpr1
                      (plus-mono-left (eval-lin (ntail rs) (suc d) s) (box-lin-max (ntail rs) br) cR
                        (c-box-lin-max-ge (ntail rs) br (suc d) s (c-fit-ntail rs lo hi br hfitR) ht2)))
                    (rewrite (sym Nat
                                (plus preRS (plus (eval-lin rs d s) cR))
                                (plus (times (nhead rs) (get-dim s d)) (plus preRS (plus (eval-lin (ntail rs) (suc d) s) cR)))
                                (c-rearrange-lin-split preRS rs d s cR))
                       motive (λ z → Le lhsMin z) in hRb1),
                  rewrite (c-with-nat-eq Nat (box-lin-min (ntail ls) br)
                             (λ (+ lm : Nat) → tighten-hi-coord (nhead ls) hi rhsMax (plus preLMin (plus lm cL))))
                    motive (λ z → Le (get-dim s d) z) in
                  c-tighten-hi-sound (nhead ls) (get-dim s d) hi rhsMax
                    (plus preLMin (plus (box-lin-min (ntail ls) br) cL))
                    (plus preLS (plus (eval-lin (ntail ls) (suc d) s) cL))
                    hhi1
                    (c-plus-mono preLMin preLS
                      (plus (box-lin-min (ntail ls) br) cL) (plus (eval-lin (ntail ls) (suc d) s) cL)
                      hpl1
                      (plus-mono-left (box-lin-min (ntail ls) br) (eval-lin (ntail ls) (suc d) s) cL
                        (c-box-lin-min-le (ntail ls) br (suc d) s ht1)))
                    (rewrite (sym Nat
                                (plus preLS (plus (eval-lin ls d s) cL))
                                (plus (times (nhead ls) (get-dim s d)) (plus preLS (plus (eval-lin (ntail ls) (suc d) s) cL)))
                                (c-rearrange-lin-split preLS ls d s cL))
                       motive (λ z → Le z rhsMax) in hLb1)),
                 rewrite (c-with-nat-eq Nat (nhead ls) (λ (+ wl : Nat) → plus preLMin (times wl lo)))
                   motive (λ z1 → InBoxAt (suc d)
                     (tighten-walk br (ntail ls) (ntail rs) cL cR lhsMin rhsMax z1
                       (c-with-nat Nat (nhead rs) (λ (+ wr : Nat) → plus preRMax (times wr hi)))) s) in
                 rewrite (c-with-nat-eq Nat (nhead rs) (λ (+ wr : Nat) → plus preRMax (times wr hi)))
                   motive (λ z2 → InBoxAt (suc d)
                     (tighten-walk br (ntail ls) (ntail rs) cL cR lhsMin rhsMax
                       (plus preLMin (times (nhead ls) lo)) z2) s) in
                 c-tighten-walk-sound br (ntail ls) (ntail rs) (suc d) s cL cR lhsMin rhsMax
                   (plus preLMin (times (nhead ls) lo)) (plus preLS (times (nhead ls) (get-dim s d)))
                   (plus preRMax (times (nhead rs) hi)) (plus preRS (times (nhead rs) (get-dim s d)))
                   (c-fit-ntail rs lo hi br hfitR)
                   ht3
                   (c-plus-mono preLMin preLS (times (nhead ls) lo) (times (nhead ls) (get-dim s d))
                     hpl2 (c-times-mono-right (nhead ls) lo (get-dim s d) hlo2))
                   (rewrite (sym Nat
                               (plus preLS (plus (eval-lin ls d s) cL))
                               (plus (plus preLS (times (nhead ls) (get-dim s d))) (plus (eval-lin (ntail ls) (suc d) s) cL))
                               (c-rearrange-lin-step preLS ls d s cL))
                      motive (λ z → Le z rhsMax) in hLb2)
                   (c-plus-mono preRS preRMax (times (nhead rs) (get-dim s d)) (times (nhead rs) hi)
                     hpr2 (c-times-mono-right (nhead rs) (get-dim s d) hi hhi2))
                   (rewrite (sym Nat
                               (plus preRS (plus (eval-lin rs d s) cR))
                               (plus (plus preRS (times (nhead rs) (get-dim s d))) (plus (eval-lin (ntail rs) (suc d) s) cR))
                               (c-rearrange-lin-step preRS rs d s cR))
                      motive (λ z → Le lhsMin z) in hRb2))

    def c-tighten-le-box-sound : evidence
        Π (+ ls : NList) → Π (+ cL : Nat) → Π (+ rs : NList) → Π (+ cR : Nat) →
        Π (+ b : Box) → Π (+ s : State) →
        Π (_ : InBox b s) →
        Π (_ : Le (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR)) →
        InBoxList (tighten-le-box ls cL rs cR b) s :=
      λ (+ ls : NList) → λ (+ cL : Nat) → λ (+ rs : NList) → λ (+ cR : Nat) →
      λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
      λ (hineq : Le (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR)) →
        (match (and (fit-len-bool ls b) (fit-len-bool rs b)) motive (λ (fl : Bool) →
           Π (_ : {and (fit-len-bool ls b) (fit-len-bool rs b) ≡ fl : Bool}) →
           InBoxList
             (match fl motive (λ _ → BoxList)
               | true =>
                   c-with-nat BoxList (box-lin-min ls b) (λ (+ bm : Nat) →
                     c-with-nat BoxList (box-lin-max rs b) (λ (+ bx : Nat) →
                       tighten-le-with-bounds ls cL rs cR b (plus bm cL) (plus bx cR)))
               | false => blcons b blnil) s)
          | true => λ (hfitB : {and (fit-len-bool ls b) (fit-len-bool rs b) ≡ true : Bool}) →
              rewrite (c-with-nat-eq BoxList (box-lin-min ls b) (λ (+ bm : Nat) →
                         c-with-nat BoxList (box-lin-max rs b) (λ (+ bx : Nat) →
                           tighten-le-with-bounds ls cL rs cR b (plus bm cL) (plus bx cR))))
                motive (λ z → InBoxList z s) in
              rewrite (c-with-nat-eq BoxList (box-lin-max rs b) (λ (+ bx : Nat) →
                         tighten-le-with-bounds ls cL rs cR b (plus (box-lin-min ls b) cL) (plus bx cR)))
                motive (λ z → InBoxList z s) in
              let (_, hfitRB) = c-andb-split (fit-len-bool ls b) (fit-len-bool rs b) hfitB in
              let (hfitRB1, hfitRB2) = c-eq-copy Bool (fit-len-bool rs b) true hfitRB in
              let (hb1, hb23) = c-in-box-at-copy b 0 s hb in
              let (hb2, hb3) = c-in-box-at-copy b 0 s hb23 in
              let (hin1, hin23) = c-le-copy (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR) hineq in
              let (hin2, hin3) = c-le-copy (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR) hin23 in
              let (hLmin1, hLmin2) = c-le-copy (plus (box-lin-min ls b) cL) (plus (eval-lin ls 0 s) cL)
                                       (plus-mono-left (box-lin-min ls b) (eval-lin ls 0 s) cL (c-box-lin-min-le ls b 0 s hb1)) in
              let (hRmax1, hRmax2) = c-le-copy (plus (eval-lin rs 0 s) cR) (plus (box-lin-max rs b) cR)
                                       (plus-mono-left (eval-lin rs 0 s) (box-lin-max rs b) cR
                                         (c-box-lin-max-ge rs b 0 s (c-fit-len-sound rs b hfitRB1) hb2)) in
              (match (c-le-nat (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR)) motive (λ (fe : Bool) →
                 Π (_ : {c-le-nat (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) ≡ fe : Bool}) →
                 InBoxList
                   (match fe motive (λ _ → BoxList)
                     | true =>
                         (match (box-nonempty-bool
                                   (tighten-walk b ls rs cL cR
                                     (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0))
                           motive (λ _ → BoxList)
                           | true =>
                               blcons
                                 (tighten-walk b ls rs cL cR
                                   (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0)
                                 blnil
                           | false => blnil)
                     | false => blnil) s)
                | true => λ (_ : {c-le-nat (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) ≡ true : Bool}) →
                    (match (box-nonempty-bool
                              (tighten-walk b ls rs cL cR
                                (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0))
                      motive (λ (ne : Bool) →
                        Π (_ : {box-nonempty-bool
                                  (tighten-walk b ls rs cL cR
                                    (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0) ≡ ne : Bool}) →
                        InBoxList
                          (match ne motive (λ _ → BoxList)
                            | true =>
                                blcons
                                  (tighten-walk b ls rs cL cR
                                    (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0)
                                  blnil
                            | false => blnil) s)
                      | true => λ (_ : {box-nonempty-bool
                                          (tighten-walk b ls rs cL cR
                                            (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0) ≡ true : Bool}) →
                          cinl
                            (c-tighten-walk-sound b ls rs 0 s cL cR
                              (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR)
                              0 0 0 0
                              (c-fit-len-sound rs b hfitRB2) hb3 tt
                              (le-trans (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR) (plus (box-lin-max rs b) cR)
                                hin2 hRmax2)
                              tt
                              (le-trans (plus (box-lin-min ls b) cL) (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR)
                                hLmin2 hin3))
                      | false => λ (hne : {box-nonempty-bool
                                             (tighten-walk b ls rs cL cR
                                               (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0) ≡ false : Bool}) →
                          c-box-nonempty-false-absurd
                            (tighten-walk b ls rs cL cR
                              (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) 0 0)
                            0 s
                            (c-tighten-walk-sound b ls rs 0 s cL cR
                              (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR)
                              0 0 0 0
                              (c-fit-len-sound rs b hfitRB2) hb3 tt
                              (le-trans (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR) (plus (box-lin-max rs b) cR)
                                hin2 hRmax2)
                              tt
                              (le-trans (plus (box-lin-min ls b) cL) (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR)
                                hLmin2 hin3))
                            hne) refl
                | false => λ (hfe : {c-le-nat (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) ≡ false : Bool}) →
                    c-le-not-gt (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR)
                      (le-trans (plus (box-lin-min ls b) cL) (plus (eval-lin ls 0 s) cL) (plus (box-lin-max rs b) cR)
                        hLmin1
                        (le-trans (plus (eval-lin ls 0 s) cL) (plus (eval-lin rs 0 s) cR) (plus (box-lin-max rs b) cR)
                          hin1 hRmax1))
                      (c-le-false (plus (box-lin-min ls b) cL) (plus (box-lin-max rs b) cR) hfe)) refl
          | false => λ (_ : {and (fit-len-bool ls b) (fit-len-bool rs b) ≡ false : Bool}) → cinl hb) refl

    def tighten-feat : evidence Π (+ f : Feature) → Π (bit : Bool) → Π (+ b : Box) → BoxList :=
      λ (+ f : Feature) → λ (bit : Bool) → λ (+ b : Box) →
        match f motive (λ _ → BoxList)
          | linFeat ps ns cl cr =>
              (match bit motive (λ _ → BoxList)
                | true => tighten-le-box ps (suc cl) ns cr b
                | false => tighten-le-box ns cr ps cl b)

    def c-tighten-feat-sound : evidence
        Π (+ f : Feature) → Π (bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
        Π (_ : InBox b s) → Π (_ : {eval-feature f s ≡ bit : Bool}) →
        InBoxList (tighten-feat f bit b) s :=
      λ (+ f : Feature) →
        match f motive (λ (ft : Feature) → Π (bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
          Π (_ : InBox b s) → Π (_ : {eval-feature ft s ≡ bit : Bool}) →
          InBoxList (tighten-feat ft bit b) s)
          | linFeat ps ns cl cr => λ (bit : Bool) → λ (+ b : Box) → λ (+ s : State) →
              λ (hb : InBox b s) →
                match bit motive (λ (bt : Bool) →
                  Π (_ : {c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ≡ bt : Bool}) →
                  InBoxList (tighten-feat (linFeat ps ns cl cr) bt b) s)
                  | true => λ (ht : {c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ≡ true : Bool}) →
                      c-tighten-le-box-sound ps (suc cl) ns cr b s hb
                        (rewrite (plus_suc (eval-lin ps 0 s) cl)
                           motive (λ z → Le z (plus (eval-lin ns 0 s) cr)) in
                         c-lt-true (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ht)
                  | false => λ (hf : {c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ≡ false : Bool}) →
                      c-tighten-le-box-sound ns cr ps cl b s hb
                        (c-lt-false (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) hf)

    def tighten-pred : evidence Π (+ p : PredProg) → Π (+ bit : Bool) → Π (+ b : Box) → BoxList :=
      λ (+ p : PredProg) → λ (+ bit : Bool) → λ (+ b : Box) →
        match p motive (λ _ → BoxList)
          | feat f => tighten-feat f bit b
          | andp q r =>
              (match bit motive (λ _ → BoxList)
                | true => bl-bind (λ (+ bx : Box) → tighten-pred r true bx) (tighten-pred q true b)
                | false => bl-append (tighten-pred q false b) (tighten-pred r false b))
          | orp q r =>
              (match bit motive (λ _ → BoxList)
                | true => bl-append (tighten-pred q true b) (tighten-pred r true b)
                | false => bl-bind (λ (+ bx : Box) → tighten-pred r false bx) (tighten-pred q false b))
          | notp q => tighten-pred q (not bit) b
          | truep => (match bit motive (λ _ → BoxList) | true => blcons b blnil | false => blnil)
          | falsep => (match bit motive (λ _ → BoxList) | true => blnil | false => blcons b blnil)

    def c-tighten-pred-sound : evidence
        Π (+ p : PredProg) → Π (+ bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
        Π (_ : InBox b s) → Π (_ : {eval p s ≡ bit : Bool}) →
        InBoxList (tighten-pred p bit b) s :=
      λ (+ p : PredProg) →
        match p motive (λ (pp : PredProg) → Π (+ bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
          Π (_ : InBox b s) → Π (_ : {eval pp s ≡ bit : Bool}) →
          InBoxList (tighten-pred pp bit b) s)
          | feat f => λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) →
                      λ (hb : InBox b s) → λ (he : {eval-feature f s ≡ bit : Bool}) →
              c-tighten-feat-sound f bit b s hb he
          | andp q r => λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) →
                Π (_ : {and (eval q s) (eval r s) ≡ bt : Bool}) →
                InBoxList (tighten-pred (andp q r) bt b) s)
                | true => λ (he : {and (eval q s) (eval r s) ≡ true : Bool}) →
                    let (hq, hr) = c-andb-split (eval q s) (eval r s) he in
                    c-in-bl-bind (λ (+ bx : Box) → tighten-pred r true bx) (tighten-pred q true b) s
                      (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound r true bx s hbx hr)
                      (c-tighten-pred-sound q true b s hb hq)
                | false => λ (he : {and (eval q s) (eval r s) ≡ false : Bool}) →
                    (match (eval q s) motive (λ (bq : Bool) →
                       Π (_ : {eval q s ≡ bq : Bool}) →
                       Π (_ : {and bq (eval r s) ≡ false : Bool}) →
                       InBoxList (bl-append (tighten-pred q false b) (tighten-pred r false b)) s)
                      | true => λ (_ : {eval q s ≡ true : Bool}) → λ (hr : {eval r s ≡ false : Bool}) →
                          c-in-bl-append-r (tighten-pred q false b) (tighten-pred r false b) s
                            (c-tighten-pred-sound r false b s hb hr)
                      | false => λ (hq : {eval q s ≡ false : Bool}) → λ (_ : {false ≡ false : Bool}) →
                          c-in-bl-append-l (tighten-pred q false b) (tighten-pred r false b) s
                            (c-tighten-pred-sound q false b s hb hq)) refl he)
          | orp q r => λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) →
                Π (_ : {or (eval q s) (eval r s) ≡ bt : Bool}) →
                InBoxList (tighten-pred (orp q r) bt b) s)
                | true => λ (he : {or (eval q s) (eval r s) ≡ true : Bool}) →
                    (match (eval q s) motive (λ (bq : Bool) →
                       Π (_ : {eval q s ≡ bq : Bool}) →
                       Π (_ : {or bq (eval r s) ≡ true : Bool}) →
                       InBoxList (bl-append (tighten-pred q true b) (tighten-pred r true b)) s)
                      | true => λ (hq : {eval q s ≡ true : Bool}) → λ (_ : {true ≡ true : Bool}) →
                          c-in-bl-append-l (tighten-pred q true b) (tighten-pred r true b) s
                            (c-tighten-pred-sound q true b s hb hq)
                      | false => λ (_ : {eval q s ≡ false : Bool}) → λ (hr : {eval r s ≡ true : Bool}) →
                          c-in-bl-append-r (tighten-pred q true b) (tighten-pred r true b) s
                            (c-tighten-pred-sound r true b s hb hr)) refl he
                | false => λ (he : {or (eval q s) (eval r s) ≡ false : Bool}) →
                    (match (eval q s) motive (λ (bq : Bool) →
                       Π (_ : {eval q s ≡ bq : Bool}) →
                       Π (_ : {or bq (eval r s) ≡ false : Bool}) →
                       InBoxList (bl-bind (λ (+ bx : Box) → tighten-pred r false bx) (tighten-pred q false b)) s)
                      | true => λ (_ : {eval q s ≡ true : Bool}) → λ (hf : {true ≡ false : Bool}) →
                          matchEmpty (c-neq-ft (sym Bool true false hf))
                            motive (λ _ → InBoxList (bl-bind (λ (+ bx : Box) → tighten-pred r false bx) (tighten-pred q false b)) s)
                      | false => λ (hq : {eval q s ≡ false : Bool}) → λ (hr : {eval r s ≡ false : Bool}) →
                          c-in-bl-bind (λ (+ bx : Box) → tighten-pred r false bx) (tighten-pred q false b) s
                            (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound r false bx s hbx hr)
                            (c-tighten-pred-sound q false b s hb hq)) refl he)
          | notp q => λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
                      λ (he : {not (eval q s) ≡ bit : Bool}) →
              c-tighten-pred-sound q (not bit) b s hb
                (c-eq-trans Bool (eval q s) (not (not (eval q s))) (not bit)
                  (sym Bool (not (not (eval q s))) (eval q s) (not-not (eval q s)))
                  (cong Bool Bool not (not (eval q s)) bit he))
          | truep => λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) → Π (_ : {true ≡ bt : Bool}) →
                InBoxList (match bt motive (λ _ → BoxList) | true => blcons b blnil | false => blnil) s)
                | true => λ (_ : {true ≡ true : Bool}) → cinl hb
                | false => λ (hf : {true ≡ false : Bool}) → c-neq-ft (sym Bool true false hf))
          | falsep => λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) → Π (_ : {false ≡ bt : Bool}) →
                InBoxList (match bt motive (λ _ → BoxList) | true => blnil | false => blcons b blnil) s)
                | true => λ (hf : {false ≡ true : Bool}) → c-neq-ft hf
                | false => λ (_ : {false ≡ false : Bool}) → cinl hb)
    """
    |> String.trim_trailing()
  end

  defp tree_section(inv_tree_str, leaf_defs, tree_tuple) do
    """
    -- ---------------------------------------------------------------------------
    -- 4. CEGAR KD-Tree Invariant and O(1) Coverage Verification
    -- ---------------------------------------------------------------------------

    data CellTree : Type where
      cleaf  : Π (+ b : Box) → CellTree
      csplit : Π (+ dim : Nat) → Π (+ cut : Nat) → Π (+ left : CellTree) → Π (+ right : CellTree) → CellTree
      cfail  : CellTree

    def InTree : spec Π (t : CellTree) → Π (+ s : State) → Type :=
      λ (t : CellTree) → λ (+ s : State) →
        match t motive (λ _ → Type)
          | cleaf b => InBox b s
          | csplit dim cut left right =>
              (match (compare (get-dim s dim) cut) motive (λ _ → Type)
                | lt => InTree left s
                | eq => InTree right s
                | gt => InTree right s)
          | cfail => Empty

    def box-get-lo : evidence Π (d : Nat) → Π (b : Box) → Nat :=
      λ (d : Nat) → λ (b : Box) →
        match b motive (λ _ → Nat)
          | bnil => 0
          | bcons lo _ rest =>
              (match d motive (λ _ → Nat) | 0 => lo | suc d1 => box-get-lo d1 rest)

    def box-get-hi : evidence Π (d : Nat) → Π (b : Box) → Nat :=
      λ (d : Nat) → λ (b : Box) →
        match b motive (λ _ → Nat)
          | bnil => 0
          | bcons _ hi rest =>
              (match d motive (λ _ → Nat) | 0 => hi | suc d1 => box-get-hi d1 rest)

    def box-set-hi : evidence Π (d : Nat) → Π (+ nh : Nat) → Π (b : Box) → Box :=
      λ (d : Nat) → λ (+ nh : Nat) → λ (b : Box) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo hi rest =>
              (match d motive (λ _ → Box)
                | 0 => bcons lo nh rest
                | suc d1 => bcons lo hi (box-set-hi d1 nh rest))

    def box-set-lo : evidence Π (d : Nat) → Π (+ nl : Nat) → Π (b : Box) → Box :=
      λ (d : Nat) → λ (+ nl : Nat) → λ (b : Box) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo hi rest =>
              (match d motive (λ _ → Box)
                | 0 => bcons nl hi rest
                | suc d1 => bcons lo hi (box-set-lo d1 nl rest))

    def box-has-dim : evidence Π (d : Nat) → Π (b : Box) → Bool :=
      λ (d : Nat) → λ (b : Box) →
        match b motive (λ _ → Bool)
          | bnil => false
          | bcons _ _ rest =>
              (match d motive (λ _ → Bool) | 0 => true | suc d1 => box-has-dim d1 rest)

    def box-covered-bool : evidence Π (+ b : Box) → Π (t : CellTree) → Bool :=
      λ (+ b : Box) → λ (t : CellTree) →
        match t motive (λ _ → Bool)
          | cleaf c => box-sub-bool b c
          | csplit dim cut left right =>
              (match (box-has-dim dim b) motive (λ _ → Bool)
                | true =>
                    (match (c-lt-nat (box-get-hi dim b) cut) motive (λ _ → Bool)
                      | true => box-covered-bool b left
                      | false =>
                          (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                            | true => box-covered-bool b right
                            | false =>
                                and (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                    (box-covered-bool (box-set-lo dim cut b) right)))
                | false => false)
          | cfail => false

    def c-in-box-at-get : evidence
        Π (b : Box) → Π (d : Nat) → Π (k : Nat) → Π (+ s : State) →
        Π (_ : {box-has-dim k b ≡ true : Bool}) →
        Π (_ : InBoxAt d b s) →
        Le (box-get-lo k b) (get-dim s (plus d k)) × Le (get-dim s (plus d k)) (box-get-hi k b) :=
      λ (b : Box) →
        match b motive (λ (bx : Box) → Π (d : Nat) → Π (k : Nat) → Π (+ s : State) →
          Π (_ : {box-has-dim k bx ≡ true : Bool}) → Π (_ : InBoxAt d bx s) →
          Le (box-get-lo k bx) (get-dim s (plus d k)) × Le (get-dim s (plus d k)) (box-get-hi k bx))
          | bnil => λ (d : Nat) → λ (k : Nat) → λ (+ s : State) → λ (hf : {false ≡ true : Bool}) → λ (_ : Unit) →
              matchEmpty (c-neq-ft hf) motive (λ _ → Le 0 (get-dim s (plus d k)) × Le (get-dim s (plus d k)) 0)
          | bcons lo hi rest => λ (d : Nat) → λ (k : Nat) → λ (+ s : State) →
              match k motive (λ (k0 : Nat) →
                Π (_ : {box-has-dim k0 (bcons lo hi rest) ≡ true : Bool}) →
                Π (_ : InBoxAt d (bcons lo hi rest) s) →
                Le (box-get-lo k0 (bcons lo hi rest)) (get-dim s (plus d k0)) ×
                Le (get-dim s (plus d k0)) (box-get-hi k0 (bcons lo hi rest)))
                | 0 => λ (_ : {true ≡ true : Bool}) →
                       λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                    let (hc, _) = hb in
                    rewrite (c-plus-zero d)
                      motive (λ z → Le lo (get-dim s z) × Le (get-dim s z) hi) in hc
                | suc k1 => λ (hd : {box-has-dim k1 rest ≡ true : Bool}) →
                            λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                    let (_, ht) = hb in
                    rewrite (plus_suc d k1)
                      motive (λ z → Le (box-get-lo k1 rest) (get-dim s z) × Le (get-dim s z) (box-get-hi k1 rest)) in
                    c-in-box-at-get rest (suc d) k1 s hd ht

    def c-in-box-set-hi : evidence
        Π (b : Box) → Π (d : Nat) → Π (k : Nat) → Π (+ nh : Nat) → Π (+ s : State) →
        Π (_ : InBoxAt d b s) →
        Π (_ : Le (get-dim s (plus d k)) nh) →
        InBoxAt d (box-set-hi k nh b) s :=
      λ (b : Box) →
        match b motive (λ (bx : Box) → Π (d : Nat) → Π (k : Nat) → Π (+ nh : Nat) → Π (+ s : State) →
          Π (_ : InBoxAt d bx s) → Π (_ : Le (get-dim s (plus d k)) nh) →
          InBoxAt d (box-set-hi k nh bx) s)
          | bnil => λ (d : Nat) → λ (k : Nat) → λ (+ nh : Nat) → λ (+ s : State) →
                    λ (_ : Unit) → λ (_ : Le (get-dim s (plus d k)) nh) → tt
          | bcons lo hi rest => λ (d : Nat) → λ (k : Nat) → λ (+ nh : Nat) → λ (+ s : State) →
              match k motive (λ (k0 : Nat) →
                Π (_ : InBoxAt d (bcons lo hi rest) s) →
                Π (_ : Le (get-dim s (plus d k0)) nh) →
                InBoxAt d (box-set-hi k0 nh (bcons lo hi rest)) s)
                | 0 => λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                       λ (hnh : Le (get-dim s (plus d 0)) nh) →
                    let (hc, ht) = hb in
                    let (hlo, _) = hc in
                    ((hlo, rewrite (sym Nat (plus d 0) d (c-plus-zero d)) motive (λ z → Le (get-dim s z) nh) in hnh), ht)
                | suc k1 => λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                            λ (hnh : Le (get-dim s (plus d (suc k1))) nh) →
                    let (hc, ht) = hb in
                    (hc, c-in-box-set-hi rest (suc d) k1 nh s ht
                           (rewrite (sym Nat (plus d (suc k1)) (suc (plus d k1)) (plus_suc d k1))
                              motive (λ z → Le (get-dim s z) nh) in hnh))

    def c-in-box-set-lo : evidence
        Π (b : Box) → Π (d : Nat) → Π (k : Nat) → Π (+ nl : Nat) → Π (+ s : State) →
        Π (_ : InBoxAt d b s) →
        Π (_ : Le nl (get-dim s (plus d k))) →
        InBoxAt d (box-set-lo k nl b) s :=
      λ (b : Box) →
        match b motive (λ (bx : Box) → Π (d : Nat) → Π (k : Nat) → Π (+ nl : Nat) → Π (+ s : State) →
          Π (_ : InBoxAt d bx s) → Π (_ : Le nl (get-dim s (plus d k))) →
          InBoxAt d (box-set-lo k nl bx) s)
          | bnil => λ (d : Nat) → λ (k : Nat) → λ (+ nl : Nat) → λ (+ s : State) →
                    λ (_ : Unit) → λ (_ : Le nl (get-dim s (plus d k))) → tt
          | bcons lo hi rest => λ (d : Nat) → λ (k : Nat) → λ (+ nl : Nat) → λ (+ s : State) →
              match k motive (λ (k0 : Nat) →
                Π (_ : InBoxAt d (bcons lo hi rest) s) →
                Π (_ : Le nl (get-dim s (plus d k0))) →
                InBoxAt d (box-set-lo k0 nl (bcons lo hi rest)) s)
                | 0 => λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                       λ (hnl : Le nl (get-dim s (plus d 0))) →
                    let (hc, ht) = hb in
                    let (_, hhi) = hc in
                    ((rewrite (sym Nat (plus d 0) d (c-plus-zero d)) motive (λ z → Le nl (get-dim s z)) in hnl, hhi), ht)
                | suc k1 => λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                            λ (hnl : Le nl (get-dim s (plus d (suc k1)))) →
                    let (hc, ht) = hb in
                    (hc, c-in-box-set-lo rest (suc d) k1 nl s ht
                           (rewrite (sym Nat (plus d (suc k1)) (suc (plus d k1)) (plus_suc d k1))
                              motive (λ z → Le nl (get-dim s z)) in hnl))

    def c-box-covered-sound : evidence
        Π (t : CellTree) → Π (+ b : Box) → Π (+ s : State) →
        Π (_ : InBox b s) → Π (_ : {box-covered-bool b t ≡ true : Bool}) →
        InTree t s :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ b : Box) → Π (+ s : State) →
          Π (_ : InBox b s) → Π (_ : {box-covered-bool b tr ≡ true : Bool}) → InTree tr s)
          | cleaf c => λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) → λ (hsub : {box-sub-bool b c ≡ true : Bool}) →
              c-box-sub-at-sound c b 0 s hb hsub
          | csplit dim cut left right => λ (+ b : Box) → λ (+ s : State) →
              λ (hb : InBox b s) →
              λ (hcov : {box-covered-bool b (csplit dim cut left right) ≡ true : Bool}) →
                (match (box-has-dim dim b) motive (λ (hd : Bool) →
                   Π (_ : {box-has-dim dim b ≡ hd : Bool}) →
                   Π (_ : {(match hd motive (λ _ → Bool)
                             | true =>
                                 (match (c-lt-nat (box-get-hi dim b) cut) motive (λ _ → Bool)
                                   | true => box-covered-bool b left
                                   | false =>
                                       (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                         | true => box-covered-bool b right
                                         | false =>
                                             and (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                                 (box-covered-bool (box-set-lo dim cut b) right)))
                             | false => false) ≡ true : Bool}) →
                   InTree (csplit dim cut left right) s)
                  | true => λ (hdim : {box-has-dim dim b ≡ true : Bool}) →
                            λ (hcov1 : {(match (c-lt-nat (box-get-hi dim b) cut) motive (λ _ → Bool)
                                          | true => box-covered-bool b left
                                          | false =>
                                              (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                                | true => box-covered-bool b right
                                                | false =>
                                                    and (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                                        (box-covered-bool (box-set-lo dim cut b) right))) ≡ true : Bool}) →
                      let (hb1, hb2) = c-in-box-at-copy b 0 s hb in
                      let (huLo, huHi) = c-in-box-at-get b 0 dim s hdim hb1 in
                      (match (c-lt-nat (box-get-hi dim b) cut) motive (λ (fLt : Bool) →
                         Π (_ : {c-lt-nat (box-get-hi dim b) cut ≡ fLt : Bool}) →
                         Π (_ : {(match fLt motive (λ _ → Bool)
                                   | true => box-covered-bool b left
                                   | false =>
                                       (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                         | true => box-covered-bool b right
                                         | false =>
                                             and (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                                 (box-covered-bool (box-set-lo dim cut b) right))) ≡ true : Bool}) →
                         InTree (csplit dim cut left right) s)
                        | true => λ (hhiLt : {c-lt-nat (box-get-hi dim b) cut ≡ true : Bool}) →
                                  λ (hcL : {box-covered-bool b left ≡ true : Bool}) →
                            (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                               Π (_ : CompareAt (get-dim s dim) cut o) →
                               match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s)
                              | lt => λ (_ : Le (suc (get-dim s dim)) cut) → c-box-covered-sound left b s hb2 hcL
                              | eq => λ (heq : {get-dim s dim ≡ cut : Nat}) →
                                  matchEmpty (c-le-not-gt cut cut (le-refl cut)
                                               (rewrite (sym Nat (get-dim s dim) cut heq) motive (λ z → Le (suc z) cut) in
                                                le-trans (suc (get-dim s dim)) (suc (box-get-hi dim b)) cut huHi
                                                  (c-lt-true (box-get-hi dim b) cut hhiLt)))
                                    motive (λ _ → InTree right s)
                              | gt => λ (hgt : Le (suc cut) (get-dim s dim)) →
                                  matchEmpty (c-le-not-gt cut (get-dim s dim)
                                               (le-trans cut (suc cut) (get-dim s dim) (c-le-suc-step cut) hgt)
                                               (le-trans (suc (get-dim s dim)) (suc (box-get-hi dim b)) cut huHi
                                                 (c-lt-true (box-get-hi dim b) cut hhiLt)))
                                    motive (λ _ → InTree right s)) (compare-sound (get-dim s dim) cut)
                        | false => λ (_ : {c-lt-nat (box-get-hi dim b) cut ≡ false : Bool}) →
                                   λ (hcov2 : {(match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                                 | true => box-covered-bool b right
                                                 | false =>
                                                     and (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                                         (box-covered-bool (box-set-lo dim cut b) right)) ≡ true : Bool}) →
                            (match (c-le-nat cut (box-get-lo dim b)) motive (λ (fLe : Bool) →
                               Π (_ : {c-le-nat cut (box-get-lo dim b) ≡ fLe : Bool}) →
                               Π (_ : {(match fLe motive (λ _ → Bool)
                                         | true => box-covered-bool b right
                                         | false =>
                                             and (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                                 (box-covered-bool (box-set-lo dim cut b) right)) ≡ true : Bool}) →
                               InTree (csplit dim cut left right) s)
                              | true => λ (hloGe : {c-le-nat cut (box-get-lo dim b) ≡ true : Bool}) →
                                        λ (hcR : {box-covered-bool b right ≡ true : Bool}) →
                                  (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                                     Π (_ : CompareAt (get-dim s dim) cut o) →
                                     match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s)
                                    | lt => λ (hlt : Le (suc (get-dim s dim)) cut) →
                                        matchEmpty (c-le-not-gt cut (get-dim s dim)
                                                     (le-trans cut (box-get-lo dim b) (get-dim s dim)
                                                       (c-le-true cut (box-get-lo dim b) hloGe) huLo) hlt)
                                          motive (λ _ → InTree left s)
                                    | eq => λ (_ : {get-dim s dim ≡ cut : Nat}) → c-box-covered-sound right b s hb2 hcR
                                    | gt => λ (_ : Le (suc cut) (get-dim s dim)) → c-box-covered-sound right b s hb2 hcR)
                                    (compare-sound (get-dim s dim) cut)
                              | false => λ (_ : {c-le-nat cut (box-get-lo dim b) ≡ false : Bool}) →
                                         λ (hboth : {and (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                                         (box-covered-bool (box-set-lo dim cut b) right) ≡ true : Bool}) →
                                  let (hcL, hcR) = c-andb-split
                                    (box-covered-bool (box-set-hi dim (minus cut 1) b) left)
                                    (box-covered-bool (box-set-lo dim cut b) right) hboth in
                                  (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                                     Π (_ : CompareAt (get-dim s dim) cut o) →
                                     match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s)
                                    | lt => λ (hlt : Le (suc (get-dim s dim)) cut) →
                                        c-box-covered-sound left (box-set-hi dim (minus cut 1) b) s
                                          (c-in-box-set-hi b 0 dim (minus cut 1) s hb2 (c-le-suc-minus-one (get-dim s dim) cut hlt))
                                          hcL
                                    | eq => λ (heq : {get-dim s dim ≡ cut : Nat}) →
                                        c-box-covered-sound right (box-set-lo dim cut b) s
                                          (c-in-box-set-lo b 0 dim cut s hb2
                                            (rewrite (sym Nat (get-dim s dim) cut heq) motive (λ z → Le z (get-dim s dim)) in
                                             le-refl (get-dim s dim)))
                                          hcR
                                    | gt => λ (hgt : Le (suc cut) (get-dim s dim)) →
                                        c-box-covered-sound right (box-set-lo dim cut b) s
                                          (c-in-box-set-lo b 0 dim cut s hb2
                                            (le-trans cut (suc cut) (get-dim s dim) (c-le-suc-step cut) hgt))
                                          hcR) (compare-sound (get-dim s dim) cut)) refl hcov2) refl hcov1
                  | false => λ (_ : {box-has-dim dim b ≡ false : Bool}) → λ (hf : {false ≡ true : Bool}) →
                      matchEmpty (c-neq-ft hf) motive (λ _ → InTree (csplit dim cut left right) s)) refl hcov
          | cfail => λ (+ b : Box) → λ (+ s : State) → λ (_ : InBox b s) → λ (hf : {false ≡ true : Bool}) →
              c-neq-ft hf

    def step-bl-covered-bool : evidence Π (bs : BoxList) → Π (+ a : Action) → Π (+ root : CellTree) → Bool :=
      λ (bs : BoxList) → λ (+ a : Action) → λ (+ root : CellTree) →
        match bs motive (λ _ → Bool)
          | blnil => true
          | blcons b rest =>
              and (and (box-covered-bool (step-box b a) root) (box-covered-bool b root))
                  (step-bl-covered-bool rest a root)

    def policy-bl-valid-bool : evidence Π (+ pp : PolicyProg) → Π (+ bs : BoxList) → Π (+ root : CellTree) → Bool :=
      λ (+ pp : PolicyProg) → λ (+ bs : BoxList) → λ (+ root : CellTree) →
        match pp motive (λ _ → Bool)
          | paction a => step-bl-covered-bool bs a root
          | pbranch p tb fb =>
              and (policy-bl-valid-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs) root)
                  (policy-bl-valid-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs) root)

    def leaf-valid-bool : evidence Π (+ b : Box) → Π (+ root : CellTree) → Bool :=
      λ (+ b : Box) → λ (+ root : CellTree) →
        and (box-sub-bool b safe-box)
            (policy-bl-valid-bool policy-prog (blcons b blnil) root)

    def TreeValid : spec Π (t : CellTree) → Π (root : CellTree) → Type :=
      λ (t : CellTree) → λ (root : CellTree) →
        match t motive (λ _ → Type)
          | cleaf b => {leaf-valid-bool b root ≡ true : Bool}
          | csplit _ _ left right => TreeValid left root × TreeValid right root
          | cfail => Unit

    def c-leaf-valid-witness : evidence
        Π (+ b : Box) → Π (+ root : CellTree) →
        Π (_ : {box-sub-bool b safe-box ≡ true : Bool}) →
        Π (_ : {policy-bl-valid-bool policy-prog (blcons b blnil) root ≡ true : Bool}) →
        {leaf-valid-bool b root ≡ true : Bool} :=
      λ (+ b : Box) → λ (+ root : CellTree) →
      λ (hs : {box-sub-bool b safe-box ≡ true : Bool}) →
      λ (hp : {policy-bl-valid-bool policy-prog (blcons b blnil) root ≡ true : Bool}) →
        c-andb-intro (box-sub-bool b safe-box) (policy-bl-valid-bool policy-prog (blcons b blnil) root) hs hp

    def c-policy-branch-witness : evidence
        Π (+ p : PredProg) → Π (+ tb : PolicyProg) → Π (+ fb : PolicyProg) →
        Π (+ bs : BoxList) → Π (+ bsT : BoxList) → Π (+ bsF : BoxList) → Π (+ root : CellTree) →
        Π (_ : {bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs ≡ bsT : BoxList}) →
        Π (_ : {policy-bl-valid-bool tb bsT root ≡ true : Bool}) →
        Π (_ : {bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs ≡ bsF : BoxList}) →
        Π (_ : {policy-bl-valid-bool fb bsF root ≡ true : Bool}) →
        {policy-bl-valid-bool (pbranch p tb fb) bs root ≡ true : Bool} :=
      λ (+ p : PredProg) → λ (+ tb : PolicyProg) → λ (+ fb : PolicyProg) →
      λ (+ bs : BoxList) → λ (+ bsT : BoxList) → λ (+ bsF : BoxList) → λ (+ root : CellTree) →
      λ (heT : {bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs ≡ bsT : BoxList}) →
      λ (hpT : {policy-bl-valid-bool tb bsT root ≡ true : Bool}) →
      λ (heF : {bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs ≡ bsF : BoxList}) →
      λ (hpF : {policy-bl-valid-bool fb bsF root ≡ true : Bool}) →
        c-andb-intro
          (policy-bl-valid-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs) root)
          (policy-bl-valid-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs) root)
          (rewrite heT motive (λ z → {policy-bl-valid-bool tb z root ≡ true : Bool}) in hpT)
          (rewrite heF motive (λ z → {policy-bl-valid-bool fb z root ≡ true : Bool}) in hpF)

    def c-step-bl-cons : evidence
        Π (+ b : Box) → Π (+ rest : BoxList) → Π (+ nxt : Box) → Π (+ a : Action) → Π (+ root : CellTree) →
        Π (_ : {step-box b a ≡ nxt : Box}) →
        Π (_ : {box-covered-bool nxt root ≡ true : Bool}) →
        Π (_ : {box-covered-bool b root ≡ true : Bool}) →
        Π (_ : {step-bl-covered-bool rest a root ≡ true : Bool}) →
        {step-bl-covered-bool (blcons b rest) a root ≡ true : Bool} :=
      λ (+ b : Box) → λ (+ rest : BoxList) → λ (+ nxt : Box) → λ (+ a : Action) → λ (+ root : CellTree) →
      λ (hstep : {step-box b a ≡ nxt : Box}) →
      λ (hnxt : {box-covered-bool nxt root ≡ true : Bool}) →
      λ (hstay : {box-covered-bool b root ≡ true : Bool}) →
      λ (hrest : {step-bl-covered-bool rest a root ≡ true : Bool}) →
        rewrite hstep motive (λ z → {and (and (box-covered-bool z root) (box-covered-bool b root)) (step-bl-covered-bool rest a root) ≡ true : Bool}) in
        rewrite hnxt motive (λ z → {and (and z (box-covered-bool b root)) (step-bl-covered-bool rest a root) ≡ true : Bool}) in
        rewrite hstay motive (λ z → {and z (step-bl-covered-bool rest a root) ≡ true : Bool}) in
        hrest

    def inv-tree : evidence CellTree :=
      #{inv_tree_str}

    def cegar-init-covered : evidence {box-covered-bool init-box inv-tree ≡ true : Bool} := refl

    #{Enum.join(leaf_defs, "\n\n")}

    def cegar-tree-valid : evidence TreeValid inv-tree inv-tree :=
      #{tree_tuple}

    def c-step-bl-covered-sound : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ root : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {step-bl-covered-bool bs a root ≡ true : Bool}) →
        InTree root (fst (step s a)) :=
      λ (bs : BoxList) →
        match bs motive (λ (as : BoxList) → Π (+ a : Action) → Π (+ root : CellTree) → Π (+ s : State) →
          Π (_ : InBoxList as s) → Π (_ : InBox safe-box s) →
          Π (_ : {step-bl-covered-bool as a root ≡ true : Bool}) →
          InTree root (fst (step s a)))
          | blnil => λ (+ a : Action) → λ (+ root : CellTree) → λ (+ s : State) →
                     λ (h : Empty) → λ (_ : InBox safe-box s) → λ (_ : {true ≡ true : Bool}) →
              matchEmpty h motive (λ _ → InTree root (fst (step s a)))
          | blcons b rest => λ (+ a : Action) → λ (+ root : CellTree) → λ (+ s : State) →
              λ (h : COr (InBox b s) (InBoxList rest s)) → λ (hsafe : InBox safe-box s) →
              λ (hcov : {and (and (box-covered-bool (step-box b a) root) (box-covered-bool b root))
                             (step-bl-covered-bool rest a root) ≡ true : Bool}) →
                let (hpair, hrestCov) = c-andb-split
                  (and (box-covered-bool (step-box b a) root) (box-covered-bool b root))
                  (step-bl-covered-bool rest a root) hcov in
                let (hstepCov, hstayCov) = c-andb-split
                  (box-covered-bool (step-box b a) root) (box-covered-bool b root) hpair in
                match h motive (λ _ → InTree root (fst (step s a)))
                  | cinl hb =>
                      (match (step-box-sound b s a hb hsafe) motive (λ _ → InTree root (fst (step s a)))
                        | moved hm => c-box-covered-sound root (step-box b a) (fst (step s a)) hm hstepCov
                        | stayed hs => c-box-covered-sound root b (fst (step s a)) hs hstayCov)
                  | cinr hr => c-step-bl-covered-sound rest a root s hr hsafe hrestCov

    def c-policy-bl-valid-sound : evidence
        Π (+ pp : PolicyProg) → Π (+ bs : BoxList) → Π (+ root : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {policy-bl-valid-bool pp bs root ≡ true : Bool}) →
        InTree root (fst (step s (eval-policy pp s))) :=
      λ (+ pp : PolicyProg) →
        match pp motive (λ (p0 : PolicyProg) → Π (+ bs : BoxList) → Π (+ root : CellTree) → Π (+ s : State) →
          Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
          Π (_ : {policy-bl-valid-bool p0 bs root ≡ true : Bool}) →
          InTree root (fst (step s (eval-policy p0 s))))
          | paction a => λ (+ bs : BoxList) → λ (+ root : CellTree) → λ (+ s : State) →
                         λ (hbs : InBoxList bs s) → λ (hsafe : InBox safe-box s) →
                         λ (hcov : {step-bl-covered-bool bs a root ≡ true : Bool}) →
              c-step-bl-covered-sound bs a root s hbs hsafe hcov
          | pbranch p tb fb => λ (+ bs : BoxList) → λ (+ root : CellTree) → λ (+ s : State) →
              λ (hbs : InBoxList bs s) → λ (hsafe : InBox safe-box s) →
              λ (hcov : {and (policy-bl-valid-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs) root)
                             (policy-bl-valid-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs) root) ≡ true : Bool}) →
                let (hCovT, hCovF) = c-andb-split
                  (policy-bl-valid-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs) root)
                  (policy-bl-valid-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs) root) hcov in
                (match (eval p s) motive (λ (bt : Bool) →
                   Π (_ : {eval p s ≡ bt : Bool}) →
                   InTree root (fst (step s (match bt motive (λ _ → Action) | true => eval-policy tb s | false => eval-policy fb s))))
                  | true => λ (ht : {eval p s ≡ true : Bool}) →
                      c-policy-bl-valid-sound tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs) root s
                        (c-in-bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs s
                          (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound p true bx s hbx ht) hbs)
                        hsafe hCovT
                  | false => λ (hf : {eval p s ≡ false : Bool}) →
                      c-policy-bl-valid-sound fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs) root s
                        (c-in-bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs s
                          (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound p false bx s hbx hf) hbs)
                        hsafe hCovF) refl

    def c-tree-valid-safe : evidence
        Π (t : CellTree) → Π (+ root : CellTree) → Π (+ s : State) →
        Π (_ : InTree t s) → Π (_ : TreeValid t root) →
        InBox safe-box s :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ root : CellTree) → Π (+ s : State) →
          Π (_ : InTree tr s) → Π (_ : TreeValid tr root) → InBox safe-box s)
          | cleaf b => λ (+ root : CellTree) → λ (+ s : State) → λ (hb : InBox b s) →
                       λ (hv : {leaf-valid-bool b root ≡ true : Bool}) →
              let (hsub, _) = c-andb-split (box-sub-bool b safe-box)
                (policy-bl-valid-bool policy-prog (blcons b blnil) root) hv in
              c-box-sub-at-sound safe-box b 0 s hb hsub
          | csplit dim cut left right => λ (+ root : CellTree) → λ (+ s : State) →
              λ (ht : InTree (csplit dim cut left right) s) →
              λ (hv : TreeValid left root × TreeValid right root) →
                let (hvL, hvR) = hv in
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   InBox safe-box s)
                  | lt => λ (hl : InTree left s) → c-tree-valid-safe left root s hl hvL
                  | eq => λ (hr : InTree right s) → c-tree-valid-safe right root s hr hvR
                  | gt => λ (hr : InTree right s) → c-tree-valid-safe right root s hr hvR) ht
          | cfail => λ (+ root : CellTree) → λ (+ s : State) → λ (h : Empty) → λ (_ : Unit) →
              matchEmpty h motive (λ _ → InBox safe-box s)

    def c-tree-valid-step : evidence
        Π (t : CellTree) → Π (+ root : CellTree) → Π (+ s : State) →
        Π (_ : InTree t s) → Π (_ : TreeValid t root) →
        InTree root (fst (step s (policy s))) :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ root : CellTree) → Π (+ s : State) →
          Π (_ : InTree tr s) → Π (_ : TreeValid tr root) →
          InTree root (fst (step s (policy s))))
          | cleaf b => λ (+ root : CellTree) → λ (+ s : State) → λ (hb : InBox b s) →
                       λ (hv : {leaf-valid-bool b root ≡ true : Bool}) →
              let (hb1, hb2) = c-in-box-at-copy b 0 s hb in
              let (hsub, hpol) = c-andb-split (box-sub-bool b safe-box)
                (policy-bl-valid-bool policy-prog (blcons b blnil) root) hv in
              rewrite (policy-eq-eval-policy s)
                motive (λ a → InTree root (fst (step s a))) in
              c-policy-bl-valid-sound policy-prog (blcons b blnil) root s (cinl hb2)
                (c-box-sub-at-sound safe-box b 0 s hb1 hsub) hpol
          | csplit dim cut left right => λ (+ root : CellTree) → λ (+ s : State) →
              λ (ht : InTree (csplit dim cut left right) s) →
              λ (hv : TreeValid left root × TreeValid right root) →
                let (hvL, hvR) = hv in
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   InTree root (fst (step s (policy s))))
                  | lt => λ (hl : InTree left s) → c-tree-valid-step left root s hl hvL
                  | eq => λ (hr : InTree right s) → c-tree-valid-step right root s hr hvR
                  | gt => λ (hr : InTree right s) → c-tree-valid-step right root s hr hvR) ht
          | cfail => λ (+ root : CellTree) → λ (+ s : State) → λ (h : Empty) → λ (_ : Unit) →
              matchEmpty h motive (λ _ → InTree root (fst (step s (policy s))))
    """
    |> String.trim_trailing()
  end

  defp build_stream_defs(env_names) do
    parts =
      [
        unless MapSet.member?(env_names, "Stream") do
          """
          ν Stream (A : Type) : Type where
            uncons : Stream A → A × Stream A
          """
        end,
        unless MapSet.member?(env_names, "Dom") do
          """
          ν Dom (R : Type) (le : R → R → Type) (x : Stream R) (y : Stream R) : Type where
            uncons : Dom R le x y → le (head x) (head y) × Dom R le (tail x) (tail y)
          """
        end,
        unless MapSet.member?(env_names, "Bisim") do
          """
          ν Bisim (A : Type) (x : Stream A) (y : Stream A) : Type where
            uncons : Bisim A x y → {head x ≡ head y : A} × Bisim A (tail x) (tail y)
          """
        end,
        unless MapSet.member?(env_names, "tabulate") do
          """
          def tabulate : evidence Π (- R : Type) → Π (+ f : Nat → R) → Π (k : Nat) → Stream R :=
            λ (- R : Type) → λ (+ f : Nat → R) → λ (k : Nat) →
              unfold k (λ (+ j : Nat) → (f j, suc j))
          """
        end,
        unless MapSet.member?(env_names, "streamAt") do
          """
          def streamAt : spec Π (A : Type) → Π (n : Nat) → Π (xs : Stream A) → A :=
            λ (A : Type) → λ (n : Nat) → λ (xs : Stream A) →
              match n motive (λ _ → A)
                | 0 => head xs
                | suc m => streamAt A m (tail xs)
          """
        end,
        unless MapSet.member?(env_names, "partialSumNat") do
          """
          def partialSumNat : evidence Π (n : Nat) → Π (xs : Stream Nat) → Nat :=
            λ (n : Nat) →
              match n motive (λ _ → Stream Nat → Nat)
                | 0 => λ (_ : Stream Nat) → 0
                | suc m => λ (xs : Stream Nat) → plus (head xs) (partialSumNat m (tail xs))
          """
        end
      ]
      |> Enum.reject(&is_nil/1)
      |> Enum.map(&String.trim_trailing/1)

    Enum.join(parts, "\n\n")
  end

  defp concrete_section(stream_defs) do
    """
    -- ---------------------------------------------------------------------------
    -- 5. Concrete Survival, Exact Return, and Closed-Loop Coinductive Dominance
    -- ---------------------------------------------------------------------------

    #{stream_defs}

    def partialSumNat-dom-mono : evidence
        Π (n : Nat) → Π (x : Stream Nat) → Π (y : Stream Nat) →
        Π (_ : Dom Nat Le x y) → Le (partialSumNat n x) (partialSumNat n y) :=
      λ (n : Nat) →
        match n motive (λ (k : Nat) → Π (x : Stream Nat) → Π (y : Stream Nat) →
          Π (_ : Dom Nat Le x y) → Le (partialSumNat k x) (partialSumNat k y))
          | 0 => λ (x : Stream Nat) → λ (y : Stream Nat) → λ (_ : Dom Nat Le x y) → tt
          | suc m => λ (x : Stream Nat) → λ (y : Stream Nat) → λ (d : Dom Nat Le x y) →
              let (hd, tl) = uncons d in
              c-plus-mono (head x) (head y) (partialSumNat m (tail x)) (partialSumNat m (tail y))
                hd (partialSumNat-dom-mono m (tail x) (tail y) tl)

    def rollout : evidence Π (+ pol : Π (+ s : State) → Action) → Π (t : Nat) → Π (+ s : State) → State :=
      λ (+ pol : Π (+ s : State) → Action) → λ (t : Nat) →
        match t motive (λ _ → Π (+ s : State) → State)
          | 0 => λ (+ s : State) → s
          | suc t1 => λ (+ s : State) → rollout pol t1 (fst (step s (pol s)))

    def concreteReturns : evidence Π (+ pol : Π (+ s : State) → Action) → Π (+ s : State) → Stream Nat :=
      λ (+ pol : Π (+ s : State) → Action) → λ (+ s : State) →
        unfold s (λ (+ x : State) → (snd (step x (pol x)), fst (step x (pol x))))

    def concrete-inv-safe : evidence
        Π (+ s : State) → Π (_ : InTree inv-tree s) → InBox safe-box s :=
      λ (+ s : State) → λ (h : InTree inv-tree s) →
        c-tree-valid-safe inv-tree inv-tree s h cegar-tree-valid

    def concrete-inv-step : evidence
        Π (+ s : State) → Π (_ : InTree inv-tree s) → InTree inv-tree (fst (step s (policy s))) :=
      λ (+ s : State) → λ (h : InTree inv-tree s) →
        c-tree-valid-step inv-tree inv-tree s h cegar-tree-valid

    def concrete-inv-forever : evidence
        Π (t : Nat) → Π (+ s : State) → Π (_ : InTree inv-tree s) →
        InTree inv-tree (rollout policy t s) :=
      λ (t : Nat) →
        match t motive (λ (k : Nat) → Π (+ s : State) → Π (_ : InTree inv-tree s) →
          InTree inv-tree (rollout policy k s))
          | 0 => λ (+ s : State) → λ (h : InTree inv-tree s) → h
          | suc t1 => λ (+ s : State) → λ (h : InTree inv-tree s) →
              concrete-inv-forever t1 (fst (step s (policy s))) (concrete-inv-step s h)

    def concrete-init-survives : evidence
        Π (t : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
        InBox safe-box (rollout policy t s) :=
      λ (t : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
        concrete-inv-safe (rollout policy t s)
          (concrete-inv-forever t s (c-box-covered-sound inv-tree init-box s hi cegar-init-covered))

    def c-in-tree-copy : evidence
        Π (t : CellTree) → Π (+ s : State) → Π (_ : InTree t s) → InTree t s × InTree t s :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ s : State) → Π (_ : InTree tr s) → InTree tr s × InTree tr s)
          | cleaf b => λ (+ s : State) → λ (hb : InBox b s) → c-in-box-at-copy b 0 s hb
          | csplit dim cut left right => λ (+ s : State) → λ (ht : InTree (csplit dim cut left right) s) →
              (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                 Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                 (match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) ×
                 (match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s))
                | lt => λ (hl : InTree left s) → c-in-tree-copy left s hl
                | eq => λ (hr : InTree right s) → c-in-tree-copy right s hr
                | gt => λ (hr : InTree right s) → c-in-tree-copy right s hr) ht
          | cfail => λ (+ s : State) → λ (h : Empty) → matchEmpty h motive (λ _ → Empty × Empty)

    def concrete-inv-return : evidence
        Π (n : Nat) → Π (+ s : State) → Π (_ : InTree inv-tree s) →
        {partialSumNat n (concreteReturns policy s) ≡ times reward-max n : Nat} :=
      λ (n : Nat) →
        match n motive (λ (k : Nat) → Π (+ s : State) → Π (_ : InTree inv-tree s) →
          {partialSumNat k (concreteReturns policy s) ≡ times reward-max k : Nat})
          | 0 => λ (+ s : State) → λ (_ : InTree inv-tree s) → refl
          | suc m => λ (+ s : State) → λ (h : InTree inv-tree s) →
              let (h1, h2) = c-in-tree-copy inv-tree s h in
              rewrite (safe-reward s (policy s) (concrete-inv-safe s h1))
                motive (λ z → {plus z (partialSumNat m (concreteReturns policy (fst (step s (policy s)))))
                               ≡ plus reward-max (times reward-max m) : Nat}) in
              cong Nat Nat (λ (z : Nat) → plus reward-max z)
                (partialSumNat m (concreteReturns policy (fst (step s (policy s)))))
                (times reward-max m)
                (concrete-inv-return m (fst (step s (policy s))) (concrete-inv-step s h2))

    def concrete-init-return : evidence
        Π (n : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
        {partialSumNat n (concreteReturns policy s) ≡ times reward-max n : Nat} :=
      λ (n : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
        concrete-inv-return n s (c-box-covered-sound inv-tree init-box s hi cegar-init-covered)

    def concrete-init-horizon-return : evidence
        Π (+ s : State) → Π (_ : InBox init-box s) →
        {partialSumNat horizon (concreteReturns policy s) ≡ times reward-max horizon : Nat} :=
      λ (+ s : State) → λ (hi : InBox init-box s) →
        concrete-init-return horizon s hi

    def concrete-inv-dominates-from : evidence
        Π (+ other : Π (+ s : State) → Action) → Π (+ s1 : State) → Π (+ s2 : State) →
        Π (h2 : InTree inv-tree s2) →
        Dom Nat Le (concreteReturns other s1) (concreteReturns policy s2) :=
      λ (+ other : Π (+ s : State) → Action) → λ (+ s1 : State) → λ (+ s2 : State) →
      λ (h2 : InTree inv-tree s2) →
        unfold tt
          (rewrite (safe-reward s2 (policy s2) (concrete-inv-safe s2 h2))
             motive (λ z → Le (snd (step s1 (other s1))) z) in
           reward-le-max s1 (other s1),
           concrete-inv-dominates-from other (fst (step s1 (other s1))) (fst (step s2 (policy s2)))
             (concrete-inv-step s2 h2))

    def concrete-init-dominates-all : evidence
        Π (+ other : Π (+ s : State) → Action) → Π (+ s : State) → Π (_ : InBox init-box s) →
        Dom Nat Le (concreteReturns other s) (concreteReturns policy s) :=
      λ (+ other : Π (+ s : State) → Action) → λ (+ s : State) → λ (hi : InBox init-box s) →
        concrete-inv-dominates-from other s s
          (c-box-covered-sound inv-tree init-box s hi cegar-init-covered)

    def concrete-init-dominates-sum : evidence
        Π (+ other : Π (+ s : State) → Action) → Π (+ s : State) → Π (N : Nat) → Π (_ : InBox init-box s) →
        Le (partialSumNat N (concreteReturns other s)) (partialSumNat N (concreteReturns policy s)) :=
      λ (+ other : Π (+ s : State) → Action) → λ (+ s : State) → λ (N : Nat) → λ (hi : InBox init-box s) →
        partialSumNat-dom-mono N (concreteReturns other s) (concreteReturns policy s)
          (concrete-init-dominates-all other s hi)
    """
    |> String.trim_trailing()
  end

  defp build_cshrl_section(host, policy_prog, cegar) do
    cond do
      is_nil(cegar.out_witness) ->
        {:error,
         "cannot certify CSH-RL abstraction (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1): no concrete witness state found outside inv-tree"}

      map_size(cegar.witnesses) == 0 ->
        {:error,
         "cannot certify CSH-RL abstraction (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1): no concrete witness state found inside inv-tree"}

      true ->
        build_cshrl_section_checked(host, policy_prog, cegar)
    end
  end

  defp build_cshrl_section_checked(host, policy_prog, cegar) do
    actions = host.actions
    witnessed_actions = Enum.filter(actions, &Map.has_key?(cegar.witnesses, &1))
    all_witnessed? = length(witnessed_actions) == length(actions)
    default_act = hd(witnessed_actions)
    out_state = "mk-state #{Features.muro_nlist(cegar.out_witness)}"

    abs_parts_result =
      if all_witnessed? do
        {:ok, build_cshrl_all_actions(actions, default_act, out_state, cegar)}
      else
        build_cshrl_subset_actions(
          host,
          policy_prog,
          actions,
          witnessed_actions,
          default_act,
          out_state,
          cegar
        )
      end

    with {:ok,
          {abs_state_defs, abs_section_def, abs_factor_defs, abs_to_q_def, abs_move_def,
           abs_homo_trans_def, abs_homo_reward_def, proj_safe_def}} <- abs_parts_result do
      action_eq_arms =
        Enum.map_join(actions, "\n", fn a ->
          inner =
            Enum.map_join(actions, " ", fn b ->
              "| #{b} => #{if a == b, do: "true", else: "false"}"
            end)

          "      | #{a} => (match b motive (λ _ → Bool) #{inner})"
        end)

      policy_correct_arms =
        Enum.map_join(actions, "\n", fn a -> "      | #{a} => refl" end)

      abs_solve_suc =
        fold_max_expr(Enum.map(actions, fn a -> "(absSolve m (absMove s #{a}))" end))

      abs_homo_solve_eq = build_abs_homo_solve_eq(actions)

      section =
        """
        -- ---------------------------------------------------------------------------
        -- 6. CSH-RL Finite Abstraction, Quotient Homomorphism, Optimality & Transfer
        --    (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
        -- ---------------------------------------------------------------------------

        def c-in-box-at-bool : evidence Π (+ d : Nat) → Π (b : Box) → Π (+ s : State) → Bool :=
          λ (+ d : Nat) → λ (b : Box) → λ (+ s : State) →
            match b motive (λ _ → Bool)
              | bnil => true
              | bcons lo hi rest =>
                  and (and (c-le-nat lo (get-dim s d)) (c-le-nat (get-dim s d) hi))
                      (c-in-box-at-bool (suc d) rest s)

        def in-tree-bool : evidence Π (t : CellTree) → Π (+ s : State) → Bool :=
          λ (t : CellTree) → λ (+ s : State) →
            match t motive (λ _ → Bool)
              | cleaf b => c-in-box-at-bool 0 b s
              | csplit dim cut left right =>
                  c-with-nat Bool (get-dim s dim) (λ (+ u : Nat) →
                    match (compare u cut) motive (λ _ → Bool)
                      | lt => in-tree-bool left s
                      | eq => in-tree-bool right s
                      | gt => in-tree-bool right s)
              | cfail => false

        def c-le-nat-of-le : evidence Π (+ a : Nat) → Π (+ b : Nat) →
                                      Π (_ : Le a b) → {c-le-nat a b ≡ true : Bool} :=
          λ (+ a : Nat) → λ (+ b : Nat) → λ (hab : Le a b) →
            rewrite (c-with-nat-eq Bool a (λ (+ va : Nat) →
                       c-with-nat Bool b (λ (+ vb : Nat) →
                         match (compare va vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false)))
              motive (λ z → {z ≡ true : Bool}) in
            rewrite (c-with-nat-eq Bool b (λ (+ vb : Nat) →
                       match (compare a vb) motive (λ _ → Bool) | lt => true | eq => true | gt => false))
              motive (λ z → {z ≡ true : Bool}) in
            (match (compare a b) motive (λ (o : Ordering) →
               Π (_ : CompareAt a b o) →
               {(match o motive (λ _ → Bool) | lt => true | eq => true | gt => false) ≡ true : Bool})
              | lt => λ (_ : Le (suc a) b) → refl
              | eq => λ (_ : {a ≡ b : Nat}) → refl
              | gt => λ (hgt : Le (suc b) a) →
                  matchEmpty (c-le-not-gt a b hab hgt) motive (λ _ → {false ≡ true : Bool})) (compare-sound a b)

        def c-in-box-at-bool-of-in : evidence
            Π (b : Box) → Π (+ d : Nat) → Π (+ s : State) →
            Π (_ : InBoxAt d b s) → {c-in-box-at-bool d b s ≡ true : Bool} :=
          λ (b : Box) →
            match b motive (λ (bx : Box) → Π (+ d : Nat) → Π (+ s : State) →
              Π (_ : InBoxAt d bx s) → {c-in-box-at-bool d bx s ≡ true : Bool})
              | bnil => λ (+ d : Nat) → λ (+ s : State) → λ (_ : Unit) → refl
              | bcons lo hi rest => λ (+ d : Nat) → λ (+ s : State) →
                  λ (hb : (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s) →
                    let (hc, ht) = hb in
                    let (hlo, hhi) = hc in
                    c-andb-intro
                      (and (c-le-nat lo (get-dim s d)) (c-le-nat (get-dim s d) hi))
                      (c-in-box-at-bool (suc d) rest s)
                      (c-andb-intro (c-le-nat lo (get-dim s d)) (c-le-nat (get-dim s d) hi)
                        (c-le-nat-of-le lo (get-dim s d) hlo)
                        (c-le-nat-of-le (get-dim s d) hi hhi))
                      (c-in-box-at-bool-of-in rest (suc d) s ht)

        def c-in-tree-bool-of-in : evidence
            Π (t : CellTree) → Π (+ s : State) →
            Π (_ : InTree t s) → {in-tree-bool t s ≡ true : Bool} :=
          λ (t : CellTree) →
            match t motive (λ (tr : CellTree) → Π (+ s : State) → Π (_ : InTree tr s) → {in-tree-bool tr s ≡ true : Bool})
              | cleaf b => λ (+ s : State) → λ (hb : InBox b s) → c-in-box-at-bool-of-in b 0 s hb
              | csplit dim cut left right => λ (+ s : State) → λ (ht : InTree (csplit dim cut left right) s) →
                  rewrite (c-with-nat-eq Bool (get-dim s dim) (λ (+ u : Nat) →
                             match (compare u cut) motive (λ _ → Bool)
                               | lt => in-tree-bool left s
                               | eq => in-tree-bool right s
                               | gt => in-tree-bool right s))
                    motive (λ z → {z ≡ true : Bool}) in
                  (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                     Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                     {(match o motive (λ _ → Bool) | lt => in-tree-bool left s | eq => in-tree-bool right s | gt => in-tree-bool right s) ≡ true : Bool})
                    | lt => λ (hl : InTree left s) → c-in-tree-bool-of-in left s hl
                    | eq => λ (hr : InTree right s) → c-in-tree-bool-of-in right s hr
                    | gt => λ (hr : InTree right s) → c-in-tree-bool-of-in right s hr) ht
              | cfail => λ (+ s : State) → λ (h : Empty) → matchEmpty h motive (λ _ → {false ≡ true : Bool})

        #{String.trim_trailing(abs_state_defs)}

        #{String.trim_trailing(abs_section_def)}

        #{String.trim_trailing(abs_factor_defs)}

        data QState : Type where
          qSafe : QState
          qFail : QState

        data QAction : Type where
          qFollow  : QAction
          qDeviate : QAction

        def qStateRank : evidence Π (q : QState) → Nat :=
          λ (q : QState) → match q motive (λ _ → Nat) | qSafe => 1 | qFail => 0

        def qReward : evidence Π (q : QState) → Nat :=
          λ (q : QState) → match q motive (λ _ → Nat) | qSafe => reward-max | qFail => 0

        def qMove : evidence Π (q : QState) → Π (a : QAction) → QState :=
          λ (q : QState) → λ (a : QAction) →
            match q motive (λ _ → QState)
              | qSafe => (match a motive (λ _ → QState) | qFollow => qSafe | qDeviate => qFail)
              | qFail => qFail

        def qSolve : evidence Π (+ n : Nat) → Π (+ q : QState) → Nat :=
          λ (+ n : Nat) →
            match n motive (λ _ → Π (+ q : QState) → Nat)
              | 0 => λ (+ q : QState) → qReward q
              | suc m => λ (+ q : QState) → max (qSolve m (qMove q qFollow)) (qSolve m (qMove q qDeviate))

        def qValue : evidence Π (+ q : QState) → Stream Nat :=
          λ (+ q : QState) → tabulate Nat (λ (n : Nat) → qSolve n q) 0

        def qActionAt : evidence Π (+ q : QState) → Π (+ a : QAction) → Π (n : Nat) → Nat :=
          λ (+ q : QState) → λ (+ a : QAction) → λ (n : Nat) →
            match n motive (λ _ → Nat)
              | 0 => qReward q
              | suc m => qSolve m (qMove q a)

        def qActionValue : evidence Π (+ q : QState) → Π (+ a : QAction) → Stream Nat :=
          λ (+ q : QState) → λ (+ a : QAction) → tabulate Nat (λ (n : Nat) → qActionAt q a n) 0

        def qRank : spec Π (q : QState) → Π (a : QAction) → Π (b : QAction) → Type :=
          λ (q : QState) → λ (a : QAction) → λ (b : QAction) →
            Le (qStateRank (qMove q a)) (qStateRank (qMove q b))

        def QCoindHomo : spec Π (r : QState → QAction → QAction → Type) → Type :=
          λ (r : QState → QAction → QAction → Type) →
            Π (+ a : QAction) → Π (+ b : QAction) → Π (+ q : QState) →
            Π (_ : r q a b) → Dom Nat Le (qActionValue q a) (qActionValue q b)

        def c-qReward-mono : evidence Π (q1 : QState) → Π (q2 : QState) →
                                      Π (_ : Le (qStateRank q1) (qStateRank q2)) → Le (qReward q1) (qReward q2) :=
          λ (q1 : QState) →
            match q1 motive (λ (s1 : QState) → Π (q2 : QState) →
              Π (_ : Le (qStateRank s1) (qStateRank q2)) → Le (qReward s1) (qReward q2))
              | qSafe => λ (q2 : QState) →
                  (match q2 motive (λ (s2 : QState) → Π (_ : Le 1 (qStateRank s2)) → Le reward-max (qReward s2))
                    | qSafe => λ (_ : Unit) → le-refl reward-max
                    | qFail => λ (h : Empty) → matchEmpty h motive (λ _ → Le reward-max 0))
              | qFail => λ (q2 : QState) → λ (_ : Le 0 (qStateRank q2)) → tt

        def c-qMove-mono : evidence Π (q1 : QState) → Π (q2 : QState) → Π (a : QAction) →
                                    Π (_ : Le (qStateRank q1) (qStateRank q2)) →
                                    Le (qStateRank (qMove q1 a)) (qStateRank (qMove q2 a)) :=
          λ (q1 : QState) →
            match q1 motive (λ (s1 : QState) → Π (q2 : QState) → Π (a : QAction) →
              Π (_ : Le (qStateRank s1) (qStateRank q2)) →
              Le (qStateRank (qMove s1 a)) (qStateRank (qMove q2 a)))
              | qSafe => λ (q2 : QState) → λ (a : QAction) →
                  (match q2 motive (λ (s2 : QState) → Π (_ : Le 1 (qStateRank s2)) →
                     Le (qStateRank (qMove qSafe a)) (qStateRank (qMove s2 a)))
                    | qSafe => λ (_ : Unit) → le-refl (qStateRank (qMove qSafe a))
                    | qFail => λ (h : Empty) → matchEmpty h motive (λ _ → Le (qStateRank (qMove qSafe a)) 0))
              | qFail => λ (q2 : QState) → λ (a : QAction) → λ (_ : Le 0 (qStateRank q2)) → tt

        def c-qSolve-mono : evidence Π (+ n : Nat) → Π (+ q1 : QState) → Π (+ q2 : QState) →
                                     Π (_ : Le (qStateRank q1) (qStateRank q2)) →
                                     Le (qSolve n q1) (qSolve n q2) :=
          λ (+ n : Nat) →
            match n motive (λ (k : Nat) → Π (+ q1 : QState) → Π (+ q2 : QState) →
              Π (_ : Le (qStateRank q1) (qStateRank q2)) → Le (qSolve k q1) (qSolve k q2))
              | 0 => λ (+ q1 : QState) → λ (+ q2 : QState) → λ (hr : Le (qStateRank q1) (qStateRank q2)) →
                  c-qReward-mono q1 q2 hr
              | suc m => λ (+ q1 : QState) → λ (+ q2 : QState) → λ (hr : Le (qStateRank q1) (qStateRank q2)) →
                  let (hr1, hr2) = c-le-copy (qStateRank q1) (qStateRank q2) hr in
                  le-trans
                    (max (qSolve m (qMove q1 qFollow)) (qSolve m (qMove q1 qDeviate)))
                    (max (qSolve m (qMove q2 qFollow)) (qSolve m (qMove q1 qDeviate)))
                    (max (qSolve m (qMove q2 qFollow)) (qSolve m (qMove q2 qDeviate)))
                    (max-mono-left (qSolve m (qMove q1 qFollow)) (qSolve m (qMove q2 qFollow)) (qSolve m (qMove q1 qDeviate))
                      (c-qSolve-mono m (qMove q1 qFollow) (qMove q2 qFollow) (c-qMove-mono q1 q2 qFollow hr1)))
                    (max-mono-right (qSolve m (qMove q2 qFollow)) (qSolve m (qMove q1 qDeviate)) (qSolve m (qMove q2 qDeviate))
                      (c-qSolve-mono m (qMove q1 qDeviate) (qMove q2 qDeviate) (c-qMove-mono q1 q2 qDeviate hr2)))

        def c-tabulate-bisim : evidence
            Π (- A : Type) → Π (- f : Nat → A) → Π (- g : Nat → A) →
            Π (+ pw : Π (n : Nat) → {f n ≡ g n : A}) → Π (k : Nat) →
            Bisim A (tabulate A f k) (tabulate A g k) :=
          λ (- A : Type) → λ (- f : Nat → A) → λ (- g : Nat → A) →
          λ (+ pw : Π (n : Nat) → {f n ≡ g n : A}) → λ (k : Nat) →
            unfold tt (pw k, c-tabulate-bisim A f g pw (suc k))

        def c-bisim-dom-left : evidence
            Π (- R : Type) → Π (- le : R → R → Type) →
            Π (x : Stream R) → Π (y : Stream R) → Π (z : Stream R) →
            Π (_ : Bisim R x y) → Π (_ : Dom R le y z) → Dom R le x z :=
          λ (- R : Type) → λ (- le : R → R → Type) →
          λ (x : Stream R) → λ (y : Stream R) → λ (z : Stream R) →
          λ (b : Bisim R x y) → λ (d : Dom R le y z) →
            unfold tt
              (rewrite (head b) motive (λ w → le w (head z)) in head d,
               c-bisim-dom-left R le (tail x) (tail y) (tail z) (tail b) (tail d))

        def c-bisim-dom-right : evidence
            Π (- R : Type) → Π (- le : R → R → Type) →
            Π (x : Stream R) → Π (y : Stream R) → Π (z : Stream R) →
            Π (_ : Bisim R y z) → Π (_ : Dom R le x y) → Dom R le x z :=
          λ (- R : Type) → λ (- le : R → R → Type) →
          λ (x : Stream R) → λ (y : Stream R) → λ (z : Stream R) →
          λ (b : Bisim R y z) → λ (d : Dom R le x y) →
            unfold tt
              (rewrite (sym R (head y) (head z) (head b)) motive (λ w → le (head x) w) in head d,
               c-bisim-dom-right R le (tail x) (tail y) (tail z) (tail b) (tail d))

        def c-dom-shift : evidence
            Π (- R : Type) → Π (- le : R → R → Type) →
            Π (- f : Nat → R) → Π (- g : Nat → R) → Π (- k : Nat) →
            Π (d : Dom R le (tabulate R f (suc k)) (tabulate R g (suc k))) →
            Dom R le (tabulate R (λ (j : Nat) → f (suc j)) k) (tabulate R (λ (j : Nat) → g (suc j)) k) :=
          λ (- R : Type) → λ (- le : R → R → Type) →
          λ (- f : Nat → R) → λ (- g : Nat → R) → λ (- k : Nat) →
          λ (d : Dom R le (tabulate R f (suc k)) (tabulate R g (suc k))) →
            unfold tt (head d, c-dom-shift R le f g (suc k) (tail d))

        def c-q-coindHomo-at : evidence
            Π (+ a : QAction) → Π (+ b : QAction) → Π (+ q : QState) →
            Π (hr : qRank q a b) → Π (k : Nat) →
            Dom Nat Le (tabulate Nat (λ (n : Nat) → qActionAt q a n) k)
                       (tabulate Nat (λ (n : Nat) → qActionAt q b n) k) :=
          λ (+ a : QAction) → λ (+ b : QAction) → λ (+ q : QState) →
          λ (hr : qRank q a b) → λ (k : Nat) →
            unfold tt
              ((match k motive (λ (m : Nat) → Le (qActionAt q a m) (qActionAt q b m))
                 | 0 => le-refl (qReward q)
                 | suc m => c-qSolve-mono m (qMove q a) (qMove q b) hr),
               c-q-coindHomo-at a b q hr (suc k))

        def q-coindHomo : evidence QCoindHomo qRank :=
          λ (+ a : QAction) → λ (+ b : QAction) → λ (+ q : QState) → λ (hr : qRank q a b) →
            c-q-coindHomo-at a b q hr 0

        #{String.trim_trailing(abs_to_q_def)}

        def c-action-eq : evidence Π (a : Action) → Π (b : Action) → Bool :=
          λ (a : Action) → λ (b : Action) →
            match a motive (λ _ → Bool)
        #{action_eq_arms}

        def absActToQ : evidence Π (+ s : AbsState) → Π (+ a : Action) → QAction :=
          λ (+ s : AbsState) → λ (+ a : Action) →
            match (c-action-eq a (absPolicy s)) motive (λ _ → QAction)
              | true => qFollow
              | false => qDeviate

        -- Pessimistic quotient survival MDP transition on AbsState: following
        -- absPolicy stays in the safe class, while any deviating action moves to
        -- absOut. Concrete trajectory dominance over every concrete policy is
        -- proved directly in Section 5 from safe-reward and reward-le-max.
        #{String.trim_trailing(abs_move_def)}

        #{String.trim_trailing(abs_homo_trans_def)}

        #{String.trim_trailing(abs_homo_reward_def)}

        def abs-homo-policy-correct : evidence Π (+ s : AbsState) → {absActToQ s (absPolicy s) ≡ qFollow : QAction} :=
          λ (+ s : AbsState) →
            match (absPolicy s) motive (λ (a : Action) →
              {(match (c-action-eq a a) motive (λ _ → QAction) | true => qFollow | false => qDeviate) ≡ qFollow : QAction})
        #{policy_correct_arms}

        def c-max-comm : evidence Π (a : Nat) → Π (b : Nat) → {max a b ≡ max b a : Nat} :=
          λ (a : Nat) →
            match a motive (λ (x : Nat) → Π (b : Nat) → {max x b ≡ max b x : Nat})
              | 0 => λ (b : Nat) →
                  match b motive (λ (y : Nat) → {y ≡ max y 0 : Nat}) | 0 => refl | suc _ => refl
              | suc a1 => λ (b : Nat) →
                  match b motive (λ (y : Nat) → {max (suc a1) y ≡ max y (suc a1) : Nat})
                    | 0 => refl
                    | suc b1 => cong Nat Nat (λ (z : Nat) → suc z) (max a1 b1) (max b1 a1) (c-max-comm a1 b1)

        def c-max-idem-eq : evidence Π (a : Nat) → {max a a ≡ a : Nat} :=
          λ (a : Nat) →
            match a motive (λ (x : Nat) → {max x x ≡ x : Nat})
              | 0 => refl
              | suc a1 => cong Nat Nat (λ (z : Nat) → suc z) (max a1 a1) a1 (c-max-idem-eq a1)

        def c-max-assoc : evidence Π (a : Nat) → Π (b : Nat) → Π (c : Nat) →
                                   {max (max a b) c ≡ max a (max b c) : Nat} :=
          λ (a : Nat) →
            match a motive (λ (x : Nat) → Π (b : Nat) → Π (c : Nat) → {max (max x b) c ≡ max x (max b c) : Nat})
              | 0 => λ (b : Nat) → λ (c : Nat) → refl
              | suc a1 => λ (b : Nat) →
                  match b motive (λ (y : Nat) → Π (c : Nat) → {max (max (suc a1) y) c ≡ max (suc a1) (max y c) : Nat})
                    | 0 => λ (c : Nat) → refl
                    | suc b1 => λ (c : Nat) →
                        match c motive (λ (z : Nat) → {max (suc (max a1 b1)) z ≡ max (suc a1) (max (suc b1) z) : Nat})
                          | 0 => refl
                          | suc c1 => cong Nat Nat (λ (w : Nat) → suc w) (max (max a1 b1) c1) (max a1 (max b1 c1)) (c-max-assoc a1 b1 c1)

        def absSolve : evidence Π (+ n : Nat) → Π (+ s : AbsState) → Nat :=
          λ (+ n : Nat) →
            match n motive (λ _ → Π (+ s : AbsState) → Nat)
              | 0 => λ (+ s : AbsState) → absReward s
              | suc m => λ (+ s : AbsState) → #{abs_solve_suc}

        def absValue : evidence Π (+ s : AbsState) → Stream Nat :=
          λ (+ s : AbsState) → tabulate Nat (λ (n : Nat) → absSolve n s) 0

        def absActionAt : evidence Π (+ s : AbsState) → Π (+ a : Action) → Π (n : Nat) → Nat :=
          λ (+ s : AbsState) → λ (+ a : Action) → λ (n : Nat) →
            match n motive (λ _ → Nat)
              | 0 => absReward s
              | suc m => absSolve m (absMove s a)

        def absActionValue : evidence Π (+ s : AbsState) → Π (+ a : Action) → Stream Nat :=
          λ (+ s : AbsState) → λ (+ a : Action) → tabulate Nat (λ (n : Nat) → absActionAt s a n) 0

        def absSuccessorValue : evidence Π (+ s : AbsState) → Π (+ a : Action) → Stream Nat :=
          λ (+ s : AbsState) → λ (+ a : Action) → absValue (absMove s a)

        #{abs_homo_solve_eq}

        def abs-homo-actionAt-eq : evidence
            Π (+ s : AbsState) → Π (+ a : Action) → Π (n : Nat) →
            {absActionAt s a n ≡ qActionAt (absToQ s) (absActToQ s a) n : Nat} :=
          λ (+ s : AbsState) → λ (+ a : Action) → λ (n : Nat) →
            match n motive (λ (k : Nat) → {absActionAt s a k ≡ qActionAt (absToQ s) (absActToQ s a) k : Nat})
              | 0 => abs-homo-reward s
              | suc m =>
                  c-eq-trans Nat (absSolve m (absMove s a)) (qSolve m (absToQ (absMove s a)))
                    (qSolve m (qMove (absToQ s) (absActToQ s a)))
                    (abs-homo-solve-eq m (absMove s a))
                    (cong QState Nat (λ (q : QState) → qSolve m q)
                      (absToQ (absMove s a)) (qMove (absToQ s) (absActToQ s a))
                      (abs-homo-trans s a))

        def abs-homo-actionValue-bisim : evidence
            Π (+ s : AbsState) → Π (+ a : Action) →
            Bisim Nat (absActionValue s a) (qActionValue (absToQ s) (absActToQ s a)) :=
          λ (+ s : AbsState) → λ (+ a : Action) →
            c-tabulate-bisim Nat
              (λ (n : Nat) → absActionAt s a n)
              (λ (n : Nat) → qActionAt (absToQ s) (absActToQ s a) n)
              (λ (n : Nat) → abs-homo-actionAt-eq s a n) 0

        def AbsCoindHomo : spec Π (r : AbsState → Action → Action → Type) → Type :=
          λ (r : AbsState → Action → Action → Type) →
            Π (+ a : Action) → Π (+ b : Action) → Π (+ s : AbsState) →
            Π (_ : r s a b) → Dom Nat Le (absActionValue s a) (absActionValue s b)

        def AbsCoinductiveHomomorphism : spec Π (r : AbsState → Action → Action → Type) → Type :=
          λ (r : AbsState → Action → Action → Type) →
            Π (+ a : Action) → Π (+ b : Action) → Π (+ s : AbsState) →
            Π (_ : r s a b) → Dom Nat Le (absSuccessorValue s a) (absSuccessorValue s b)

        def abs-coindHomo-to-successor : evidence
            Π (- r : AbsState → Action → Action → Type) →
            Π (h : AbsCoindHomo r) →
            AbsCoinductiveHomomorphism r :=
          λ (- r : AbsState → Action → Action → Type) → λ (h : AbsCoindHomo r) →
          λ (+ a : Action) → λ (+ b : Action) → λ (+ s : AbsState) → λ (hr : r s a b) →
            c-dom-shift Nat Le (λ (n : Nat) → absActionAt s a n) (λ (n : Nat) → absActionAt s b n) 0
              (tail (h a b s hr))

        def lift-quotient-coindHomo : evidence
            Π (- qr : QState → QAction → QAction → Type) →
            Π (qh : QCoindHomo qr) →
            AbsCoindHomo (λ (s : AbsState) → λ (a : Action) → λ (b : Action) →
              qr (absToQ s) (absActToQ s a) (absActToQ s b)) :=
          λ (- qr : QState → QAction → QAction → Type) → λ (qh : QCoindHomo qr) →
          λ (+ a : Action) → λ (+ b : Action) → λ (+ s : AbsState) →
          λ (hr : qr (absToQ s) (absActToQ s a) (absActToQ s b)) →
            c-bisim-dom-left Nat Le
              (absActionValue s a) (qActionValue (absToQ s) (absActToQ s a)) (absActionValue s b)
              (abs-homo-actionValue-bisim s a)
              (c-bisim-dom-right Nat Le
                (qActionValue (absToQ s) (absActToQ s a))
                (qActionValue (absToQ s) (absActToQ s b))
                (absActionValue s b)
                (c-tabulate-bisim Nat
                  (λ (n : Nat) → qActionAt (absToQ s) (absActToQ s b) n)
                  (λ (n : Nat) → absActionAt s b n)
                  (λ (n : Nat) → sym Nat (absActionAt s b n) (qActionAt (absToQ s) (absActToQ s b) n)
                                   (abs-homo-actionAt-eq s b n)) 0)
                (qh (absActToQ s a) (absActToQ s b) (absToQ s) hr))

        def absRank : spec Π (s : AbsState) → Π (a : Action) → Π (b : Action) → Type :=
          λ (s : AbsState) → λ (a : Action) → λ (b : Action) →
            qRank (absToQ s) (absActToQ s a) (absActToQ s b)

        def abs-coindHomo : evidence AbsCoindHomo absRank :=
          lift-quotient-coindHomo qRank q-coindHomo

        def abs-coinductiveHomomorphism : evidence AbsCoinductiveHomomorphism absRank :=
          abs-coindHomo-to-successor absRank abs-coindHomo

        def c-qMove-follow-top : evidence Π (q : QState) → Π (a : QAction) → qRank q a qFollow :=
          λ (q : QState) → λ (a : QAction) →
            match q motive (λ (s : QState) → Le (qStateRank (qMove s a)) (qStateRank (qMove s qFollow)))
              | qSafe => (match a motive (λ (qa : QAction) → Le (qStateRank (qMove qSafe qa)) 1) | qFollow => tt | qDeviate => tt)
              | qFail => tt

        def abs-policy-is-top : evidence Π (+ s : AbsState) → Π (+ a : Action) → absRank s a (absPolicy s) :=
          λ (+ s : AbsState) → λ (+ a : Action) →
            rewrite (abs-homo-policy-correct s)
              motive (λ qa → qRank (absToQ s) (absActToQ s a) qa) in
            c-qMove-follow-top (absToQ s) (absActToQ s a)

        def abs-policy-cshrl-optimal : evidence
            Π (+ s : AbsState) → Π (+ a : Action) →
            Dom Nat Le (absActionValue s a) (absActionValue s (absPolicy s)) :=
          λ (+ s : AbsState) → λ (+ a : Action) →
            abs-coindHomo a (absPolicy s) s (abs-policy-is-top s a)

        def abs-policy-subsumes-partial-sum : evidence
            Π (+ s : AbsState) → Π (+ a : Action) → Π (N : Nat) →
            Le (partialSumNat N (absActionValue s a)) (partialSumNat N (absActionValue s (absPolicy s))) :=
          λ (+ s : AbsState) → λ (+ a : Action) → λ (N : Nat) →
            partialSumNat-dom-mono N (absActionValue s a) (absActionValue s (absPolicy s))
              (abs-policy-cshrl-optimal s a)

        def absReturns : evidence Π (+ pol : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) → Stream Nat :=
          λ (+ pol : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) →
            unfold s (λ (+ x : AbsState) → (absReward x, absMove x (pol x)))

        def c-qMove-mono-top : evidence
            Π (q1 : QState) → Π (q2 : QState) → Π (a : QAction) →
            Π (_ : Le (qStateRank q1) (qStateRank q2)) →
            Le (qStateRank (qMove q1 a)) (qStateRank (qMove q2 qFollow)) :=
          λ (q1 : QState) →
            match q1 motive (λ (s1 : QState) → Π (q2 : QState) → Π (a : QAction) →
              Π (_ : Le (qStateRank s1) (qStateRank q2)) →
              Le (qStateRank (qMove s1 a)) (qStateRank (qMove q2 qFollow)))
              | qSafe => λ (q2 : QState) → λ (a : QAction) →
                  (match q2 motive (λ (s2 : QState) → Π (_ : Le 1 (qStateRank s2)) →
                     Le (qStateRank (qMove qSafe a)) (qStateRank (qMove s2 qFollow)))
                    | qSafe => λ (_ : Unit) → c-qMove-follow-top qSafe a
                    | qFail => λ (h : Empty) → matchEmpty h motive (λ _ → Le (qStateRank (qMove qSafe a)) 0))
              | qFail => λ (q2 : QState) → λ (a : QAction) → λ (_ : Le 0 (qStateRank q2)) → tt

        def c-abs-dominates-from : evidence
            Π (+ other : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) → Π (+ t : AbsState) →
            Π (hr : Le (qStateRank (absToQ s)) (qStateRank (absToQ t))) →
            Dom Nat Le (absReturns other s) (absReturns absPolicy t) :=
          λ (+ other : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) → λ (+ t : AbsState) →
          λ (hr : Le (qStateRank (absToQ s)) (qStateRank (absToQ t))) →
            unfold tt
              (rewrite (abs-homo-reward s) motive (λ z → Le z (absReward t)) in
               rewrite (abs-homo-reward t) motive (λ z → Le (qReward (absToQ s)) z) in
               c-qReward-mono (absToQ s) (absToQ t) hr,
               c-abs-dominates-from other (absMove s (other s)) (absMove t (absPolicy t))
                 (rewrite (abs-homo-trans s (other s))
                    motive (λ q1 → Le (qStateRank q1) (qStateRank (absToQ (absMove t (absPolicy t))))) in
                  rewrite (abs-homo-trans t (absPolicy t))
                    motive (λ q2 → Le (qStateRank (qMove (absToQ s) (absActToQ s (other s)))) (qStateRank q2)) in
                  rewrite (abs-homo-policy-correct t)
                    motive (λ qa → Le (qStateRank (qMove (absToQ s) (absActToQ s (other s))))
                                      (qStateRank (qMove (absToQ t) qa))) in
                  c-qMove-mono-top (absToQ s) (absToQ t) (absActToQ s (other s)) hr))

        def abs-policy-dominates-all-policies : evidence
            Π (+ other : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) →
            Dom Nat Le (absReturns other s) (absReturns absPolicy s) :=
          λ (+ other : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) →
            c-abs-dominates-from other s s (le-refl (qStateRank (absToQ s)))

        def abs-policy-dominates-returns-sum : evidence
            Π (+ other : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) → Π (N : Nat) →
            Le (partialSumNat N (absReturns other s)) (partialSumNat N (absReturns absPolicy s)) :=
          λ (+ other : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) → λ (N : Nat) →
            partialSumNat-dom-mono N (absReturns other s) (absReturns absPolicy s)
              (abs-policy-dominates-all-policies other s)

        #{String.trim_trailing(proj_safe_def)}

        def c-concreteReturns-at : evidence
            Π (+ pol : Π (+ s : State) → Action) → Π (t : Nat) → Π (+ s : State) →
            {streamAt Nat t (concreteReturns pol s)
             ≡ snd (step (rollout pol t s) (pol (rollout pol t s))) : Nat} :=
          λ (+ pol : Π (+ s : State) → Action) → λ (t : Nat) →
            match t motive (λ (k : Nat) → Π (+ s : State) →
              {streamAt Nat k (concreteReturns pol s)
               ≡ snd (step (rollout pol k s) (pol (rollout pol k s))) : Nat})
              | 0 => λ (+ s : State) → refl
              | suc t1 => λ (+ s : State) → c-concreteReturns-at pol t1 (fst (step s (pol s)))

        def c-abs-qsafe-return-at : evidence
            Π (t : Nat) → Π (+ s : AbsState) → Π (_ : {absToQ s ≡ qSafe : QState}) →
            {streamAt Nat t (absReturns absPolicy s) ≡ reward-max : Nat} :=
          λ (t : Nat) →
            match t motive (λ (k : Nat) → Π (+ s : AbsState) → Π (_ : {absToQ s ≡ qSafe : QState}) →
              {streamAt Nat k (absReturns absPolicy s) ≡ reward-max : Nat})
              | 0 => λ (+ s : AbsState) → λ (hq : {absToQ s ≡ qSafe : QState}) →
                  c-eq-trans Nat (absReward s) (qReward (absToQ s)) reward-max
                    (abs-homo-reward s)
                    (rewrite hq motive (λ q → {qReward q ≡ reward-max : Nat}) in refl)
              | suc t1 => λ (+ s : AbsState) → λ (hq : {absToQ s ≡ qSafe : QState}) →
                  c-abs-qsafe-return-at t1 (absMove s (absPolicy s))
                    (c-eq-trans QState (absToQ (absMove s (absPolicy s)))
                      (qMove (absToQ s) (absActToQ s (absPolicy s))) qSafe
                      (abs-homo-trans s (absPolicy s))
                      (rewrite hq motive (λ q → {qMove q (absActToQ s (absPolicy s)) ≡ qSafe : QState}) in
                       rewrite (abs-homo-policy-correct s) motive (λ qa → {qMove qSafe qa ≡ qSafe : QState}) in refl))

        def concrete-init-reward-matches-abs : evidence
            Π (t : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
            {streamAt Nat t (concreteReturns policy s)
             ≡ streamAt Nat t (absReturns absPolicy (project s)) : Nat} :=
          λ (t : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
            let (hi1, hi2) = c-in-box-at-copy init-box 0 s hi in
            c-eq-trans Nat
              (streamAt Nat t (concreteReturns policy s))
              reward-max
              (streamAt Nat t (absReturns absPolicy (project s)))
              (c-eq-trans Nat
                (streamAt Nat t (concreteReturns policy s))
                (snd (step (rollout policy t s) (policy (rollout policy t s))))
                reward-max
                (c-concreteReturns-at policy t s)
                (safe-reward (rollout policy t s) (policy (rollout policy t s)) (concrete-init-survives t s hi1)))
              (sym Nat (streamAt Nat t (absReturns absPolicy (project s))) reward-max
                (c-abs-qsafe-return-at t (project s) (concrete-init-proj-safe 0 s hi2)))
        """
        |> String.trim_trailing()

      {:ok, section}
    end
  end

  defp build_cshrl_all_actions(actions, default_act, out_state, cegar) do
    embed_arms =
      Enum.map_join(actions, "\n", fn a ->
        coords = Map.fetch!(cegar.witnesses, a)
        "            | #{a} => mk-state #{Features.muro_nlist(coords)}"
      end)

    sec_arms =
      Enum.map_join(actions, "\n", fn a ->
        "            | #{a} => refl"
      end)

    {
      """
      data AbsState : Type where
        absSafe : Π (+ a : Action) → AbsState
        absOut  : AbsState

      def project : evidence Π (+ s : State) → AbsState :=
        λ (+ s : State) →
          match (in-tree-bool inv-tree s) motive (λ _ → AbsState)
            | true => absSafe (policy s)
            | false => absOut

      def embed : evidence Π (+ q : AbsState) → State :=
        λ (+ q : AbsState) →
          match q motive (λ _ → State)
            | absSafe a =>
                (match a motive (λ _ → State)
      #{embed_arms})
            | absOut => #{out_state}

      def absPolicy : evidence Π (+ s : AbsState) → Action :=
        λ (+ s : AbsState) →
          match s motive (λ _ → Action)
            | absSafe a => a
            | absOut => #{default_act}

      def absReward : evidence Π (+ s : AbsState) → Nat :=
        λ (+ s : AbsState) →
          match s motive (λ _ → Nat)
            | absSafe _ => reward-max
            | absOut => 0
      """,
      """
      def abs-section : evidence Π (q : AbsState) → {project (embed q) ≡ q : AbsState} :=
        λ (q : AbsState) →
          match q motive (λ (x : AbsState) → {project (embed x) ≡ x : AbsState})
            | absSafe a =>
                (match a motive (λ (act : Action) → {project (embed (absSafe act)) ≡ absSafe act : AbsState})
      #{sec_arms})
            | absOut => refl
      """,
      """
      def policy-factors-through-abs : evidence
          Π (+ s : State) → Π (_ : InTree inv-tree s) → {absPolicy (project s) ≡ policy s : Action} :=
        λ (+ s : State) → λ (h : InTree inv-tree s) →
          rewrite (c-in-tree-bool-of-in inv-tree s h)
            motive (λ fl → {absPolicy (match fl motive (λ _ → AbsState) | true => absSafe (policy s) | false => absOut)
                            ≡ policy s : Action}) in refl

      def abs-reward-preserves : evidence
          Π (+ s : State) → Π (+ a : Action) → Π (_ : InTree inv-tree s) →
          {absReward (project s) ≡ snd (step s a) : Nat} :=
        λ (+ s : State) → λ (+ a : Action) → λ (h : InTree inv-tree s) →
          let (h1, h2) = c-in-tree-copy inv-tree s h in
          rewrite (c-in-tree-bool-of-in inv-tree s h1)
            motive (λ fl → {absReward (match fl motive (λ _ → AbsState) | true => absSafe (policy s) | false => absOut)
                            ≡ snd (step s a) : Nat}) in
          sym Nat (snd (step s a)) reward-max (safe-reward s a (concrete-inv-safe s h2))
      """,
      """
      def absToQ : evidence Π (+ s : AbsState) → QState :=
        λ (+ s : AbsState) →
          match s motive (λ _ → QState)
            | absSafe _ => qSafe
            | absOut => qFail
      """,
      """
      def absMove : evidence Π (+ s : AbsState) → Π (+ a : Action) → AbsState :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          match s motive (λ _ → AbsState)
            | absSafe p =>
                (match (c-action-eq a p) motive (λ _ → AbsState)
                  | true => absSafe p
                  | false => absOut)
            | absOut => absOut
      """,
      """
      def abs-homo-trans : evidence
          Π (+ s : AbsState) → Π (+ a : Action) →
          {absToQ (absMove s a) ≡ qMove (absToQ s) (absActToQ s a) : QState} :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          match s motive (λ (st : AbsState) →
            {absToQ (absMove st a) ≡ qMove (absToQ st) (absActToQ st a) : QState})
            | absSafe p =>
                (match (c-action-eq a p) motive (λ (fl : Bool) →
                   {absToQ (match fl motive (λ _ → AbsState) | true => absSafe p | false => absOut)
                    ≡ qMove qSafe (match fl motive (λ _ → QAction) | true => qFollow | false => qDeviate) : QState})
                  | true => refl
                  | false => refl)
            | absOut => refl
      """,
      """
      def abs-homo-reward : evidence Π (+ s : AbsState) → {absReward s ≡ qReward (absToQ s) : Nat} :=
        λ (+ s : AbsState) →
          match s motive (λ (st : AbsState) → {absReward st ≡ qReward (absToQ st) : Nat})
            | absSafe _ => refl
            | absOut => refl
      """,
      """
      def concrete-init-proj-safe : evidence
          Π (t : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
          {absToQ (project (rollout policy t s)) ≡ qSafe : QState} :=
        λ (t : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
          rewrite (c-in-tree-bool-of-in inv-tree (rollout policy t s)
                     (concrete-inv-forever t s (c-box-covered-sound inv-tree init-box s hi cegar-init-covered)))
            motive (λ fl → {absToQ (match fl motive (λ _ → AbsState)
                                     | true => absSafe (policy (rollout policy t s))
                                     | false => absOut) ≡ qSafe : QState}) in refl
      """
    }
  end

  # When the synthesized policy uses a proper subset of `Action` constructors
  # inside `inv-tree`, emit one nullary `AbsState` constructor per witnessed
  # action class plus `absOut`, keep `absPolicy` tied directly to the deployed
  # `policy`, and formally prove `abs-section`, `policy-factors-through-abs`,
  # `abs-reward-preserves`, and `concrete-init-proj-safe`.
  #
  # Never collapses to a constant `absPolicy` or drops `policy-factors-through-abs`:
  # if any action has a non-empty tightened branch box in `inv-tree` without a
  # concrete witness, returns `{:error, reason}` for an honest stop.
  defp build_cshrl_subset_actions(
         host,
         policy_prog,
         actions,
         witnessed_actions,
         default_act,
         out_state,
         cegar
       ) do
    witnessed_set = MapSet.new(witnessed_actions)
    syntactic_actions = Cegar.policy_actions(policy_prog)
    all_syntactic_witnessed? = Enum.all?(syntactic_actions, &MapSet.member?(witnessed_set, &1))

    leaf_boxes = Cegar.collect_pruned_boxes(cegar.tree, [])

    unwitnessed_reachable =
      leaf_boxes
      |> Enum.flat_map(fn box -> Cegar.policy_branches(policy_prog, [box]) end)
      |> Enum.map(fn {_tb, act} -> act end)
      |> Enum.reject(&MapSet.member?(witnessed_set, &1))
      |> Enum.uniq()

    if not all_syntactic_witnessed? and unwitnessed_reachable != [] do
      {:error,
       "cannot certify CSH-RL abstraction (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1): action(s) #{Enum.join(unwitnessed_reachable, ", ")} " <>
         "have non-empty tightened branch boxes in inv-tree without concrete witnesses"}
    else
      ctor_names =
        Map.new(witnessed_actions, fn a ->
          base = "absSafe-#{a}"
          name = if MapSet.member?(host.names, base), do: "c-#{base}", else: base
          {a, name}
        end)

      abs_ctors =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          "  #{Map.fetch!(ctor_names, a)} : AbsState"
        end)

      action_wit_arms =
        Enum.map_join(actions, "\n", fn a ->
          val = if MapSet.member?(witnessed_set, a), do: "true", else: "false"
          "      | #{a} => #{val}"
        end)

      project_act_arms =
        Enum.map_join(actions, "\n", fn a ->
          target = Map.get(ctor_names, a, "absOut")
          "      | #{a} => #{target}"
        end)

      embed_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          coords = Map.fetch!(cegar.witnesses, a)
          "      | #{Map.fetch!(ctor_names, a)} => mk-state #{Features.muro_nlist(coords)}"
        end)

      abs_policy_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          "      | #{Map.fetch!(ctor_names, a)} => #{a}"
        end)

      abs_reward_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          "      | #{Map.fetch!(ctor_names, a)} => reward-max"
        end)

      abs_section_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          "      | #{Map.fetch!(ctor_names, a)} => refl"
        end)

      abs_to_q_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          "      | #{Map.fetch!(ctor_names, a)} => qSafe"
        end)

      abs_move_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          c = Map.fetch!(ctor_names, a)

          """
                | #{c} =>
                    (match (c-action-eq a #{a}) motive (λ _ → AbsState)
                      | true => #{c}
                      | false => absOut)
          """
          |> String.trim_trailing()
        end)

      abs_homo_trans_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          c = Map.fetch!(ctor_names, a)

          """
                | #{c} =>
                    (match (c-action-eq a #{a}) motive (λ (fl : Bool) →
                       {absToQ (match fl motive (λ _ → AbsState) | true => #{c} | false => absOut)
                        ≡ qMove qSafe (match fl motive (λ _ → QAction) | true => qFollow | false => qDeviate) : QState})
                      | true => refl
                      | false => refl)
          """
          |> String.trim_trailing()
        end)

      abs_homo_reward_arms =
        Enum.map_join(witnessed_actions, "\n", fn a ->
          "      | #{Map.fetch!(ctor_names, a)} => refl"
        end)

      policy_of_wit_arms =
        Enum.map_join(actions, "\n", fn a ->
          if MapSet.member?(witnessed_set, a) do
            "      | #{a} => λ (_ : {true ≡ true : Bool}) → refl"
          else
            "      | #{a} => λ (hf : {false ≡ true : Bool}) → matchEmpty (c-neq-ft hf) motive (λ _ → {absPolicy absOut ≡ #{a} : Action})"
          end
        end)

      reward_of_wit_arms =
        Enum.map_join(actions, "\n", fn a ->
          if MapSet.member?(witnessed_set, a) do
            "      | #{a} => λ (_ : {true ≡ true : Bool}) → refl"
          else
            "      | #{a} => λ (hf : {false ≡ true : Bool}) → matchEmpty (c-neq-ft hf) motive (λ _ → {0 ≡ reward-max : Nat})"
          end
        end)

      to_q_of_wit_arms =
        Enum.map_join(actions, "\n", fn a ->
          if MapSet.member?(witnessed_set, a) do
            "      | #{a} => λ (_ : {true ≡ true : Bool}) → refl"
          else
            "      | #{a} => λ (hf : {false ≡ true : Bool}) → matchEmpty (c-neq-ft hf) motive (λ _ → {qFail ≡ qSafe : QState})"
          end
        end)

      policy_witnessed_defs =
        if all_syntactic_witnessed? do
          proof_body = build_syntactic_witnessed_proof(policy_prog)

          """
          def c-policy-action-witnessed : evidence
              Π (+ s : State) → Π (_ : InTree inv-tree s) → {c-action-witnessed (policy s) ≡ true : Bool} :=
            λ (+ s : State) → λ (_ : InTree inv-tree s) →
              rewrite (policy-eq-eval-policy s)
                motive (λ a → {c-action-witnessed a ≡ true : Bool}) in
              #{proof_body}
          """
          |> String.trim_trailing()
        else
          build_tree_actions_ok_defs(policy_prog, cegar.tree)
        end

      {:ok,
       {
         """
         data AbsState : Type where
         #{abs_ctors}
           absOut : AbsState

         def c-action-witnessed : evidence Π (a : Action) → Bool :=
           λ (a : Action) →
             match a motive (λ _ → Bool)
         #{action_wit_arms}

         def project-act : evidence Π (a : Action) → AbsState :=
           λ (a : Action) →
             match a motive (λ _ → AbsState)
         #{project_act_arms}

         def project : evidence Π (+ s : State) → AbsState :=
           λ (+ s : State) →
             match (in-tree-bool inv-tree s) motive (λ _ → AbsState)
               | true => project-act (policy s)
               | false => absOut

         def embed : evidence Π (+ q : AbsState) → State :=
           λ (+ q : AbsState) →
             match q motive (λ _ → State)
         #{embed_arms}
               | absOut => #{out_state}

         def absPolicy : evidence Π (+ s : AbsState) → Action :=
           λ (+ s : AbsState) →
             match s motive (λ _ → Action)
         #{abs_policy_arms}
               | absOut => #{default_act}

         def absReward : evidence Π (+ s : AbsState) → Nat :=
           λ (+ s : AbsState) →
             match s motive (λ _ → Nat)
         #{abs_reward_arms}
               | absOut => 0
         """,
         """
         def abs-section : evidence Π (q : AbsState) → {project (embed q) ≡ q : AbsState} :=
           λ (q : AbsState) →
             match q motive (λ (x : AbsState) → {project (embed x) ≡ x : AbsState})
         #{abs_section_arms}
               | absOut => refl
         """,
         """
         #{policy_witnessed_defs}

         def c-abs-policy-of-witnessed : evidence
             Π (a : Action) → Π (_ : {c-action-witnessed a ≡ true : Bool}) →
             {absPolicy (project-act a) ≡ a : Action} :=
           λ (a : Action) →
             match a motive (λ (act : Action) →
               Π (_ : {c-action-witnessed act ≡ true : Bool}) →
               {absPolicy (project-act act) ≡ act : Action})
         #{policy_of_wit_arms}

         def c-abs-reward-of-witnessed : evidence
             Π (a : Action) → Π (_ : {c-action-witnessed a ≡ true : Bool}) →
             {absReward (project-act a) ≡ reward-max : Nat} :=
           λ (a : Action) →
             match a motive (λ (act : Action) →
               Π (_ : {c-action-witnessed act ≡ true : Bool}) →
               {absReward (project-act act) ≡ reward-max : Nat})
         #{reward_of_wit_arms}

         def policy-factors-through-abs : evidence
             Π (+ s : State) → Π (_ : InTree inv-tree s) → {absPolicy (project s) ≡ policy s : Action} :=
           λ (+ s : State) → λ (h : InTree inv-tree s) →
             let (h1, h2) = c-in-tree-copy inv-tree s h in
             rewrite (c-in-tree-bool-of-in inv-tree s h1)
               motive (λ fl → {absPolicy (match fl motive (λ _ → AbsState) | true => project-act (policy s) | false => absOut)
                               ≡ policy s : Action}) in
             c-abs-policy-of-witnessed (policy s) (c-policy-action-witnessed s h2)

         def abs-reward-preserves : evidence
             Π (+ s : State) → Π (+ a : Action) → Π (_ : InTree inv-tree s) →
             {absReward (project s) ≡ snd (step s a) : Nat} :=
           λ (+ s : State) → λ (+ a : Action) → λ (h : InTree inv-tree s) →
             let (h1, h23) = c-in-tree-copy inv-tree s h in
             let (h2, h3) = c-in-tree-copy inv-tree s h23 in
             rewrite (c-in-tree-bool-of-in inv-tree s h1)
               motive (λ fl → {absReward (match fl motive (λ _ → AbsState) | true => project-act (policy s) | false => absOut)
                               ≡ snd (step s a) : Nat}) in
             c-eq-trans Nat (absReward (project-act (policy s))) reward-max (snd (step s a))
               (c-abs-reward-of-witnessed (policy s) (c-policy-action-witnessed s h2))
               (sym Nat (snd (step s a)) reward-max (safe-reward s a (concrete-inv-safe s h3)))
         """,
         """
         def absToQ : evidence Π (+ s : AbsState) → QState :=
           λ (+ s : AbsState) →
             match s motive (λ _ → QState)
         #{abs_to_q_arms}
               | absOut => qFail

         def c-abs-to-q-of-witnessed : evidence
             Π (a : Action) → Π (_ : {c-action-witnessed a ≡ true : Bool}) →
             {absToQ (project-act a) ≡ qSafe : QState} :=
           λ (a : Action) →
             match a motive (λ (act : Action) →
               Π (_ : {c-action-witnessed act ≡ true : Bool}) →
               {absToQ (project-act act) ≡ qSafe : QState})
         #{to_q_of_wit_arms}
         """,
         """
         def absMove : evidence Π (+ s : AbsState) → Π (+ a : Action) → AbsState :=
           λ (+ s : AbsState) → λ (+ a : Action) →
             match s motive (λ _ → AbsState)
         #{abs_move_arms}
               | absOut => absOut
         """,
         """
         def abs-homo-trans : evidence
             Π (+ s : AbsState) → Π (+ a : Action) →
             {absToQ (absMove s a) ≡ qMove (absToQ s) (absActToQ s a) : QState} :=
           λ (+ s : AbsState) → λ (+ a : Action) →
             match s motive (λ (st : AbsState) →
               {absToQ (absMove st a) ≡ qMove (absToQ st) (absActToQ st a) : QState})
         #{abs_homo_trans_arms}
               | absOut => refl
         """,
         """
         def abs-homo-reward : evidence Π (+ s : AbsState) → {absReward s ≡ qReward (absToQ s) : Nat} :=
           λ (+ s : AbsState) →
             match s motive (λ (st : AbsState) → {absReward st ≡ qReward (absToQ st) : Nat})
         #{abs_homo_reward_arms}
               | absOut => refl
         """,
         """
         def concrete-init-proj-safe : evidence
             Π (t : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
             {absToQ (project (rollout policy t s)) ≡ qSafe : QState} :=
           λ (t : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
             let (ht1, ht2) = c-in-tree-copy inv-tree (rollout policy t s)
               (concrete-inv-forever t s (c-box-covered-sound inv-tree init-box s hi cegar-init-covered)) in
             rewrite (c-in-tree-bool-of-in inv-tree (rollout policy t s) ht1)
               motive (λ fl → {absToQ (match fl motive (λ _ → AbsState)
                                        | true => project-act (policy (rollout policy t s))
                                        | false => absOut) ≡ qSafe : QState}) in
             c-abs-to-q-of-witnessed (policy (rollout policy t s))
               (c-policy-action-witnessed (rollout policy t s) ht2)
         """
       }}
    end
  end

  defp build_syntactic_witnessed_proof({:action, _act}), do: "refl"

  defp build_syntactic_witnessed_proof({:branch, true, tb, _fb}) do
    build_syntactic_witnessed_proof(tb)
  end

  defp build_syntactic_witnessed_proof({:branch, false, _tb, fb}) do
    build_syntactic_witnessed_proof(fb)
  end

  defp build_syntactic_witnessed_proof({:branch, pred, tb, fb}) do
    p_str = render_pred(pred)
    tb_str = render_policy_prog(tb, false)
    fb_str = render_policy_prog(fb, false)
    pt = build_syntactic_witnessed_proof(tb)
    pf = build_syntactic_witnessed_proof(fb)

    "(match (eval #{p_str} s) motive (λ (b : Bool) → {c-action-witnessed (match b motive (λ _ → Action) | true => eval-policy #{tb_str} s | false => eval-policy #{fb_str} s) ≡ true : Bool}) | true => #{pt} | false => #{pf})"
  end

  # Subcase B: some syntactic branch of `policy-prog` names an unwitnessed
  # action, and hyperplane box tightening (`tighten-pred`) proves every such
  # branch is empty (`blnil`) on every reachable leaf of `inv-tree`.
  defp build_tree_actions_ok_defs(policy_prog, tree) do
    {leaf_defs_rev, tuple_str, _cnt} = walk_actions_ok_proofs(policy_prog, tree, [], 0)
    leaf_defs = Enum.reverse(leaf_defs_rev) |> Enum.join("\n\n")

    """
    def c-policy-bl-actions-ok-bool : evidence
        Π (+ pp : PolicyProg) → Π (+ bs : BoxList) → Bool :=
      λ (+ pp : PolicyProg) → λ (+ bs : BoxList) →
        match pp motive (λ _ → Bool)
          | paction a =>
              (match bs motive (λ _ → Bool)
                | blnil => true
                | blcons _ _ => c-action-witnessed a)
          | pbranch p tb fb =>
              and (c-policy-bl-actions-ok-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs))
                  (c-policy-bl-actions-ok-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs))

    def c-policy-actions-branch-witness : evidence
        Π (+ p : PredProg) → Π (+ tb : PolicyProg) → Π (+ fb : PolicyProg) →
        Π (+ bs : BoxList) → Π (+ bsT : BoxList) → Π (+ bsF : BoxList) →
        Π (_ : {bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs ≡ bsT : BoxList}) →
        Π (_ : {c-policy-bl-actions-ok-bool tb bsT ≡ true : Bool}) →
        Π (_ : {bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs ≡ bsF : BoxList}) →
        Π (_ : {c-policy-bl-actions-ok-bool fb bsF ≡ true : Bool}) →
        {c-policy-bl-actions-ok-bool (pbranch p tb fb) bs ≡ true : Bool} :=
      λ (+ p : PredProg) → λ (+ tb : PolicyProg) → λ (+ fb : PolicyProg) →
      λ (+ bs : BoxList) → λ (+ bsT : BoxList) → λ (+ bsF : BoxList) →
      λ (heT : {bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs ≡ bsT : BoxList}) →
      λ (hpT : {c-policy-bl-actions-ok-bool tb bsT ≡ true : Bool}) →
      λ (heF : {bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs ≡ bsF : BoxList}) →
      λ (hpF : {c-policy-bl-actions-ok-bool fb bsF ≡ true : Bool}) →
        c-andb-intro
          (c-policy-bl-actions-ok-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs))
          (c-policy-bl-actions-ok-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs))
          (rewrite heT motive (λ z → {c-policy-bl-actions-ok-bool tb z ≡ true : Bool}) in hpT)
          (rewrite heF motive (λ z → {c-policy-bl-actions-ok-bool fb z ≡ true : Bool}) in hpF)

    def c-policy-bl-actions-ok-sound : evidence
        Π (+ pp : PolicyProg) → Π (+ bs : BoxList) → Π (+ s : State) →
        Π (_ : InBoxList bs s) →
        Π (_ : {c-policy-bl-actions-ok-bool pp bs ≡ true : Bool}) →
        {c-action-witnessed (eval-policy pp s) ≡ true : Bool} :=
      λ (+ pp : PolicyProg) →
        match pp motive (λ (p0 : PolicyProg) → Π (+ bs : BoxList) → Π (+ s : State) →
          Π (_ : InBoxList bs s) →
          Π (_ : {c-policy-bl-actions-ok-bool p0 bs ≡ true : Bool}) →
          {c-action-witnessed (eval-policy p0 s) ≡ true : Bool})
          | paction a => λ (+ bs : BoxList) → λ (+ s : State) →
              (match bs motive (λ (xs : BoxList) →
                Π (_ : InBoxList xs s) →
                Π (_ : {(match xs motive (λ _ → Bool) | blnil => true | blcons _ _ => c-action-witnessed a) ≡ true : Bool}) →
                {c-action-witnessed a ≡ true : Bool})
                | blnil => λ (h : Empty) → λ (_ : {true ≡ true : Bool}) →
                    matchEmpty h motive (λ _ → {c-action-witnessed a ≡ true : Bool})
                | blcons b1 r1 => λ (_ : InBoxList (blcons b1 r1) s) →
                    λ (ha : {c-action-witnessed a ≡ true : Bool}) → ha)
          | pbranch p tb fb => λ (+ bs : BoxList) → λ (+ s : State) →
              λ (hbs : InBoxList bs s) →
              λ (hok : {and (c-policy-bl-actions-ok-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs))
                            (c-policy-bl-actions-ok-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs)) ≡ true : Bool}) →
                let (hOkT, hOkF) = c-andb-split
                  (c-policy-bl-actions-ok-bool tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs))
                  (c-policy-bl-actions-ok-bool fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs)) hok in
                (match (eval p s) motive (λ (bt : Bool) →
                   Π (_ : {eval p s ≡ bt : Bool}) →
                   {c-action-witnessed (match bt motive (λ _ → Action) | true => eval-policy tb s | false => eval-policy fb s) ≡ true : Bool})
                  | true => λ (ht : {eval p s ≡ true : Bool}) →
                      c-policy-bl-actions-ok-sound tb (bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs) s
                        (c-in-bl-bind (λ (+ bx : Box) → tighten-pred p true bx) bs s
                          (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound p true bx s hbx ht) hbs)
                        hOkT
                  | false => λ (hf : {eval p s ≡ false : Bool}) →
                      c-policy-bl-actions-ok-sound fb (bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs) s
                        (c-in-bl-bind (λ (+ bx : Box) → tighten-pred p false bx) bs s
                          (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound p false bx s hbx hf) hbs)
                        hOkF) refl

    def TreeActionsOk : spec Π (t : CellTree) → Type :=
      λ (t : CellTree) →
        match t motive (λ _ → Type)
          | cleaf b => {c-policy-bl-actions-ok-bool policy-prog (blcons b blnil) ≡ true : Bool}
          | csplit _ _ left right => TreeActionsOk left × TreeActionsOk right
          | cfail => Unit

    #{leaf_defs}

    def cegar-tree-actions-ok : evidence TreeActionsOk inv-tree :=
      #{tuple_str}

    def c-tree-actions-ok-sound : evidence
        Π (t : CellTree) → Π (+ s : State) →
        Π (_ : InTree t s) → Π (_ : TreeActionsOk t) →
        {c-action-witnessed (policy s) ≡ true : Bool} :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ s : State) →
          Π (_ : InTree tr s) → Π (_ : TreeActionsOk tr) →
          {c-action-witnessed (policy s) ≡ true : Bool})
          | cleaf b => λ (+ s : State) → λ (hb : InBox b s) →
                       λ (hok : {c-policy-bl-actions-ok-bool policy-prog (blcons b blnil) ≡ true : Bool}) →
              rewrite (policy-eq-eval-policy s)
                motive (λ a → {c-action-witnessed a ≡ true : Bool}) in
              c-policy-bl-actions-ok-sound policy-prog (blcons b blnil) s (cinl hb) hok
          | csplit dim cut left right => λ (+ s : State) →
              λ (ht : InTree (csplit dim cut left right) s) →
              λ (hv : TreeActionsOk left × TreeActionsOk right) →
                let (hvL, hvR) = hv in
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   {c-action-witnessed (policy s) ≡ true : Bool})
                  | lt => λ (hl : InTree left s) → c-tree-actions-ok-sound left s hl hvL
                  | eq => λ (hr : InTree right s) → c-tree-actions-ok-sound right s hr hvR
                  | gt => λ (hr : InTree right s) → c-tree-actions-ok-sound right s hr hvR) ht
          | cfail => λ (+ s : State) → λ (h : Empty) → λ (_ : Unit) →
              matchEmpty h motive (λ _ → {c-action-witnessed (policy s) ≡ true : Bool})

    def c-policy-action-witnessed : evidence
        Π (+ s : State) → Π (_ : InTree inv-tree s) → {c-action-witnessed (policy s) ≡ true : Bool} :=
      λ (+ s : State) → λ (h : InTree inv-tree s) →
        c-tree-actions-ok-sound inv-tree s h cegar-tree-actions-ok
    """
    |> String.trim_trailing()
  end

  defp walk_actions_ok_proofs(_pol, :fail, defs, cnt), do: {defs, "tt", cnt}

  defp walk_actions_ok_proofs(pol, {:leaf, box}, defs, cnt) do
    b_str = render_box(box)
    name = "cegar-actions-leaf-#{cnt}"
    proof = build_policy_actions_ok_proof(pol, [box])

    def_str =
      """
      def #{name} : evidence {c-policy-bl-actions-ok-bool policy-prog (blcons #{b_str} blnil) ≡ true : Bool} :=
        #{proof}
      """
      |> String.trim_trailing()

    {[def_str | defs], name, cnt + 1}
  end

  defp walk_actions_ok_proofs(pol, {:split, _d, _c, l, r}, defs, cnt) do
    {defs1, pl, cnt1} = walk_actions_ok_proofs(pol, l, defs, cnt)
    {defs2, pr, cnt2} = walk_actions_ok_proofs(pol, r, defs1, cnt1)
    {defs2, "(#{pl}, #{pr})", cnt2}
  end

  defp build_policy_actions_ok_proof({:action, _act}, _boxes), do: "refl"

  defp build_policy_actions_ok_proof({:branch, pred, tb, fb}, boxes) do
    bs_str = render_box_list(boxes)
    t_boxes = Enum.flat_map(boxes, &Cegar.tighten_pred(pred, true, &1))
    f_boxes = Enum.flat_map(boxes, &Cegar.tighten_pred(pred, false, &1))
    pt = build_policy_actions_ok_proof(tb, t_boxes)
    pf = build_policy_actions_ok_proof(fb, f_boxes)

    "(c-policy-actions-branch-witness #{render_pred(pred)} #{render_policy_prog(tb, false)} #{render_policy_prog(fb, false)} #{bs_str} #{render_box_list(t_boxes)} #{render_box_list(f_boxes)} refl #{pt} refl #{pf})"
  end

  defp fold_max_expr([single]), do: single
  defp fold_max_expr([head | rest]), do: "(max #{head} #{fold_max_expr(rest)})"

  # Generates `abs-homo-solve-eq` for any k >= 2 actions using `c-max-comm`,
  # `c-max-idem-eq`, and `c-max-assoc`.
  defp build_abs_homo_solve_eq(actions) do
    k = length(actions)

    # First rewrite each `absSolve m (absMove s a_i)` to `qSolve m (absToQ (absMove s a_i))`,
    # then rewrite each `absToQ (absMove s a_i)` to `qMove (absToQ s) (absActToQ s a_i)`.
    indexed = Enum.with_index(actions)

    rewrites_solve =
      Enum.map_join(indexed, "\n", fn {a, i} ->
        terms =
          Enum.map(indexed, fn {aj, j} ->
            cond do
              j < i -> "(qSolve m (absToQ (absMove s #{aj})))"
              j == i -> "z#{i}"
              true -> "(absSolve m (absMove s #{aj}))"
            end
          end)

        "          rewrite (abs-homo-solve-eq m (absMove s #{a}))\n" <>
          "            motive (λ z#{i} → {#{fold_max_expr(terms)} ≡ qSolve (suc m) (absToQ s) : Nat}) in"
      end)

    rewrites_trans =
      Enum.map_join(indexed, "\n", fn {a, i} ->
        terms =
          Enum.map(indexed, fn {aj, j} ->
            cond do
              j < i -> "(qSolve m (qMove (absToQ s) (absActToQ s #{aj})))"
              j == i -> "(qSolve m q#{i})"
              true -> "(qSolve m (absToQ (absMove s #{aj})))"
            end
          end)

        "          rewrite (abs-homo-trans s #{a})\n" <>
          "            motive (λ q#{i} → {#{fold_max_expr(terms)} ≡ qSolve (suc m) (absToQ s) : Nat}) in"
      end)

    match_terms =
      Enum.map(actions, fn a ->
        "(qSolve m (qMove (absToQ s) (match (c-action-eq #{a} p) motive (λ _ → QAction) | true => qFollow | false => qDeviate)))"
      end)

    f_expr = "(qSolve m (qMove (absToQ s) qFollow))"
    d_expr = "(qSolve m (qMove (absToQ s) qDeviate))"

    match_arms =
      Enum.map_join(indexed, "\n", fn {a, i} ->
        proof = prove_max_fold_eq(i, k, f_expr, d_expr)
        "            | #{a} => #{proof}"
      end)

    """
    def abs-homo-solve-eq : evidence Π (n : Nat) → Π (+ s : AbsState) → {absSolve n s ≡ qSolve n (absToQ s) : Nat} :=
      λ (n : Nat) →
        match n motive (λ (k : Nat) → Π (+ s : AbsState) → {absSolve k s ≡ qSolve k (absToQ s) : Nat})
          | 0 => λ (+ s : AbsState) → abs-homo-reward s
          | suc m => λ (+ s : AbsState) →
    #{rewrites_solve}
    #{rewrites_trans}
              (match (absPolicy s) motive (λ (p : Action) →
                 {#{fold_max_expr(match_terms)}
                  ≡ max #{f_expr} #{d_expr} : Nat})
    #{match_arms})
    """
    |> String.trim_trailing()
  end

  # Proves `{max_fold([d,...,f_at_i,...,d]) ≡ max f d : Nat}` for k >= 2.
  defp prove_max_fold_eq(0, 2, _f, _d), do: "refl"
  defp prove_max_fold_eq(1, 2, f, d), do: "(c-max-comm #{d} #{f})"

  defp prove_max_fold_eq(0, k, f, d) when k >= 3 do
    # Right tail has (k - 1) copies of d -> collapses to d.
    {tail_expr, tail_proof} = prove_all_d(k - 1, d)
    "(cong Nat Nat (λ (z : Nat) → max #{f} z) #{tail_expr} #{d} #{tail_proof})"
  end

  defp prove_max_fold_eq(i, k, f, d) when i >= 1 and k >= 3 do
    # Tail of length (k - 1) has f at index (i - 1) -> reduces to `max f d`.
    tail_items =
      for j <- 1..(k - 1), do: if(j == i, do: f, else: d)

    tail_expr = fold_max_expr(tail_items)
    tail_proof = prove_max_fold_eq(i - 1, k - 1, f, d)

    # max d tail ≡ max d (max f d) ≡ max d (max d f) ≡ max (max d d) f ≡ max d f ≡ max f d
    s1 = "(max #{d} #{tail_expr})"
    s2 = "(max #{d} (max #{f} #{d}))"
    s3 = "(max #{d} (max #{d} #{f}))"
    s4 = "(max (max #{d} #{d}) #{f})"
    s5 = "(max #{d} #{f})"
    s6 = "(max #{f} #{d})"

    p12 = "(cong Nat Nat (λ (z : Nat) → max #{d} z) #{tail_expr} (max #{f} #{d}) #{tail_proof})"

    p23 =
      "(cong Nat Nat (λ (z : Nat) → max #{d} z) (max #{f} #{d}) (max #{d} #{f}) (c-max-comm #{f} #{d}))"

    p34 = "(sym Nat #{s4} #{s3} (c-max-assoc #{d} #{d} #{f}))"
    p45 = "(cong Nat Nat (λ (z : Nat) → max z #{f}) (max #{d} #{d}) #{d} (c-max-idem-eq #{d}))"
    p56 = "(c-max-comm #{d} #{f})"

    p13 = "(c-eq-trans Nat #{s1} #{s2} #{s3} #{p12} #{p23})"
    p14 = "(c-eq-trans Nat #{s1} #{s3} #{s4} #{p13} #{p34})"
    p15 = "(c-eq-trans Nat #{s1} #{s4} #{s5} #{p14} #{p45})"
    "(c-eq-trans Nat #{s1} #{s5} #{s6} #{p15} #{p56})"
  end

  defp prove_all_d(1, d), do: {d, "refl"}

  defp prove_all_d(n, d) when n >= 2 do
    {sub_expr, sub_proof} = prove_all_d(n - 1, d)
    expr = "(max #{d} #{sub_expr})"

    proof =
      if n == 2 do
        "(c-max-idem-eq #{d})"
      else
        p1 = "(cong Nat Nat (λ (z : Nat) → max #{d} z) #{sub_expr} #{d} #{sub_proof})"
        "(c-eq-trans Nat #{expr} (max #{d} #{d}) #{d} #{p1} (c-max-idem-eq #{d}))"
      end

    {expr, proof}
  end

  # Batched WGSL GPU policy kernel when environment imports `std:gpu` and the
  # synthesized policy reads 1 or 2 dimensions within U32 arithmetic bounds.
  #
  # Respects the environment's `actToU32` encoding when declared (never
  # assuming constructor declaration order), and formally proves:
  #   * `synth-policy-nat-agrees`: symbolically for every `s : State`, the
  #     exact Nat formula mirrored by `synthPolicyU32` equals `actToU32 (policy s)`;
  #   * `synth-policy-u32-no-overflow`: symbolically via `wlink` (`mulc`/`addc`)
  #     for every `U32` input in `safe-box`, every multiplication and addition in
  #     `synthPolicyU32` stays strictly below 2^32 (no wraparound) and equals
  #     `toU32` of that exact Nat sum;
  #   * `synth-policy-u32-witness-agrees`: directly on `synthPolicyU32` vs
  #     `actToU32 (policy ...)` at every witnessed action representative and
  #     `init-box` sample;
  #   * `batch-synth-policy-witness-agrees`: directly on `batchSynthPolicy` vs
  #     `actToU32 (policy ...)` on a concrete batch of those witness states;
  #   * `batch-synth-policy-lane`: symbolically for every `n`, vector(s), and
  #     lane `i : Fin n`, `vlookup` of `batchSynthPolicy` equals `synthPolicyU32`.
  defp build_gpu_section(%{gpu: %{enabled: false}}, _policy_prog, _cegar), do: ""

  defp build_gpu_section(host, policy_prog, cegar) do
    dims = policy_used_dims(policy_prog)

    cond do
      dims == [] or length(dims) > 2 ->
        ""

      not policy_fits_u32?(policy_prog, host.safe_box) ->
        ""

      true ->
        act_u32_map = host.gpu.action_u32
        var_map = dims |> Enum.with_index() |> Map.new(fn {d, pos} -> {d, "u#{pos}"} end)
        body = render_u32_policy(policy_prog, act_u32_map, var_map)
        nat_body = render_nat_policy(policy_prog, act_u32_map, var_map)

        {act_u32_fn, act_u32_helper_def} =
          if host.gpu.has_act_to_u32 do
            {"actToU32", ""}
          else
            arms =
              Enum.map_join(host.actions, "\n", fn a ->
                "      | #{a} => toU32 #{Map.fetch!(act_u32_map, a)}"
              end)

            helper =
              """
              def synthActToU32 : run Π (a : Action) → U32 :=
                λ (a : Action) →
                  match a motive (λ _ → U32)
              #{arms}
              """
              |> String.trim_trailing()

            {"synthActToU32", helper}
          end

        nat_agrees_def =
          build_synth_policy_nat_agrees(policy_prog, dims, act_u32_map, act_u32_fn)

        no_overflow_def =
          build_synth_policy_u32_no_overflow(host, policy_prog, dims)

        witness_agrees_defs =
          build_gpu_witness_agrees(host, cegar, dims, act_u32_fn)

        header =
          """
          -- ---------------------------------------------------------------------------
          -- 7. Batched GPU WGSL Policy Kernel and Formal Agreement with Deployed Policy
          -- ---------------------------------------------------------------------------
          --
          -- Note on Muro's U32 proof boundary: Muro's wlink links checked unsigned
          -- addc/mulc to Nat arithmetic, while --backend wgsl requires wrapping
          -- addi/muli/lti. Therefore synth-policy-nat-agrees and
          -- synth-policy-u32-no-overflow establish symbolic Nat agreement with the
          -- deployed policy and absence of U32 overflow on safe-box,
          -- synth-policy-u32-witness-agrees and batch-synth-policy-witness-agrees
          -- certify direct U32/batch agreement on concrete witnesses by refl, and
          -- batch-synth-policy-lane proves symbolic per-lane batchSynthPolicy
          -- agreement with synthPolicyU32.
          """
          |> String.trim_trailing()

        vec_eta_def =
          """
          def c-vec-suc-eta : evidence Π (- A : Type) → Π (- m : Nat) → Π (xs : Vec A (suc m)) →
              {xs ≡ vcons m (vhead A m xs) (vtail A m xs) : Vec A (suc m)} :=
            λ (- A : Type) → λ (- m : Nat) → λ (xs : Vec A (suc m)) →
              match xs motive (λ (k : Nat) → λ (vs : Vec A k) →
                (match k motive (λ (q : Nat) → Vec A q → Type)
                  | 0 => λ (_ : Vec A 0) → Unit
                  | suc p => λ (vs1 : Vec A (suc p)) →
                      {vs1 ≡ vcons p (vhead A p vs1) (vtail A p vs1) : Vec A (suc p)}) vs)
                | vnil => tt
                | vcons p x xs1 => refl
          """
          |> String.trim_trailing()

        {run_defs, nat_def, lane_defs} =
          case dims do
            [_d0] ->
              {
                """
                def synthPolicyU32 : run Π (+ u0 : U32) → U32 :=
                  λ (+ u0 : U32) →
                    #{body}

                def batchSynthPolicy : run Π (- n : Nat) → Π (v0 : Vec U32 n) → Vec U32 n :=
                  λ (- n : Nat) → λ (v0 : Vec U32 n) →
                    gmap U32 U32 n (λ (u0 : U32) → synthPolicyU32 u0) v0
                """
                |> String.trim_trailing(),
                """
                def synthPolicyNat : evidence Π (+ u0 : Nat) → U32 :=
                  λ (+ u0 : Nat) →
                    #{nat_body}
                """
                |> String.trim_trailing(),
                """
                def c-gmap-lane : evidence Π (- A : Type) → Π (- B : Type) →
                    Π (n : Nat) → Π (i : Fin n) → Π (+ f : A → B) → Π (xs : Vec A n) →
                    {vlookup B n i (gmap A B n f xs) ≡ f (vlookup A n i xs) : B} :=
                  λ (- A : Type) → λ (- B : Type) → λ (n : Nat) → λ (i : Fin n) → λ (+ f : A → B) →
                    match i motive (λ (k : Nat) → λ (j : Fin k) →
                      Π (xs : Vec A k) →
                      {vlookup B k j (gmap A B k f xs) ≡ f (vlookup A k j xs) : B})
                      | fzero m => λ (xs : Vec A (suc m)) →
                          rewrite (c-vec-suc-eta A m xs)
                            motive (λ z → {vhead B m (gmap A B (suc m) f z) ≡ f (vhead A m z) : B}) in
                          refl
                      | fsuc m j => λ (xs : Vec A (suc m)) →
                          rewrite (c-vec-suc-eta A m xs)
                            motive (λ z → {vlookup B m j (vtail B m (gmap A B (suc m) f z)) ≡
                                           f (vlookup A m j (vtail A m z)) : B}) in
                          c-gmap-lane A B m j f (vtail A m xs)

                def batch-synth-policy-lane : evidence
                    Π (n : Nat) → Π (v0 : Vec U32 n) → Π (i : Fin n) →
                    {vlookup U32 n i (batchSynthPolicy n v0) ≡ synthPolicyU32 (vlookup U32 n i v0) : U32} :=
                  λ (n : Nat) → λ (v0 : Vec U32 n) → λ (i : Fin n) →
                    c-gmap-lane U32 U32 n i (λ (u0 : U32) → synthPolicyU32 u0) v0
                """
                |> String.trim_trailing()
              }

            [_d0, _d1] ->
              {
                """
                def synthPolicyU32 : run Π (+ u0 : U32) → Π (+ u1 : U32) → U32 :=
                  λ (+ u0 : U32) → λ (+ u1 : U32) →
                    #{body}

                def batchSynthPolicy : run Π (- n : Nat) → Π (v0 : Vec U32 n) → Π (v1 : Vec U32 n) → Vec U32 n :=
                  λ (- n : Nat) → λ (v0 : Vec U32 n) → λ (v1 : Vec U32 n) →
                    gzip U32 U32 U32 n v0 (λ (u0 : U32) → λ (u1 : U32) → synthPolicyU32 u0 u1) v1
                """
                |> String.trim_trailing(),
                """
                def synthPolicyNat : evidence Π (+ u0 : Nat) → Π (+ u1 : Nat) → U32 :=
                  λ (+ u0 : Nat) → λ (+ u1 : Nat) →
                    #{nat_body}
                """
                |> String.trim_trailing(),
                """
                def c-gzip-lane : evidence Π (- A : Type) → Π (- B : Type) → Π (- C : Type) →
                    Π (n : Nat) → Π (i : Fin n) → Π (+ f : A → B → C) →
                    Π (xs : Vec A n) → Π (ys : Vec B n) →
                    {vlookup C n i (gzip A B C n xs f ys) ≡
                     f (vlookup A n i xs) (vlookup B n i ys) : C} :=
                  λ (- A : Type) → λ (- B : Type) → λ (- C : Type) → λ (n : Nat) → λ (i : Fin n) → λ (+ f : A → B → C) →
                    match i motive (λ (k : Nat) → λ (j : Fin k) →
                      Π (xs : Vec A k) → Π (ys : Vec B k) →
                      {vlookup C k j (gzip A B C k xs f ys) ≡
                       f (vlookup A k j xs) (vlookup B k j ys) : C})
                      | fzero m => λ (xs : Vec A (suc m)) → λ (ys : Vec B (suc m)) →
                          rewrite (c-vec-suc-eta A m xs)
                            motive (λ zx → {vhead C m (gzip A B C (suc m) zx f ys) ≡
                                            f (vhead A m zx) (vhead B m ys) : C}) in
                          rewrite (c-vec-suc-eta B m ys)
                            motive (λ zy → {vhead C m (gzip A B C (suc m) (vcons m (vhead A m xs) (vtail A m xs)) f zy) ≡
                                            f (vhead A m xs) (vhead B m zy) : C}) in
                          refl
                      | fsuc m j => λ (xs : Vec A (suc m)) → λ (ys : Vec B (suc m)) →
                          rewrite (c-vec-suc-eta A m xs)
                            motive (λ zx → {vlookup C m j (vtail C m (gzip A B C (suc m) zx f ys)) ≡
                                            f (vlookup A m j (vtail A m zx)) (vlookup B m j (vtail B m ys)) : C}) in
                          rewrite (c-vec-suc-eta B m ys)
                            motive (λ zy → {vlookup C m j (vtail C m (gzip A B C (suc m) (vcons m (vhead A m xs) (vtail A m xs)) f zy)) ≡
                                            f (vlookup A m j (vtail A m xs)) (vlookup B m j (vtail B m zy)) : C}) in
                          c-gzip-lane A B C m j f (vtail A m xs) (vtail B m ys)

                def batch-synth-policy-lane : evidence
                    Π (n : Nat) → Π (v0 : Vec U32 n) → Π (v1 : Vec U32 n) → Π (i : Fin n) →
                    {vlookup U32 n i (batchSynthPolicy n v0 v1)
                     ≡ synthPolicyU32 (vlookup U32 n i v0) (vlookup U32 n i v1) : U32} :=
                  λ (n : Nat) → λ (v0 : Vec U32 n) → λ (v1 : Vec U32 n) → λ (i : Fin n) →
                    c-gzip-lane U32 U32 U32 n i (λ (u0 : U32) → λ (u1 : U32) → synthPolicyU32 u0 u1) v0 v1
                """
                |> String.trim_trailing()
              }
          end

        [
          header,
          act_u32_helper_def,
          run_defs,
          nat_def,
          nat_agrees_def,
          no_overflow_def,
          witness_agrees_defs,
          vec_eta_def,
          lane_defs
        ]
        |> Enum.reject(&(&1 == ""))
        |> Enum.join("\n\n")
    end
  end

  defp render_nat_policy({:action, act}, act_u32_map, _var_map) do
    "(toU32 #{Map.fetch!(act_u32_map, act)})"
  end

  defp render_nat_policy({:branch, pred, tb, fb}, act_u32_map, var_map) do
    "(match #{render_nat_pred(pred, var_map)} motive (λ _ → U32) | true => #{render_nat_policy(tb, act_u32_map, var_map)} | false => #{render_nat_policy(fb, act_u32_map, var_map)})"
  end

  defp render_nat_pred(true, _var_map), do: "true"
  defp render_nat_pred(false, _var_map), do: "false"
  defp render_nat_pred({:not, q}, var_map), do: "(not #{render_nat_pred(q, var_map)})"

  defp render_nat_pred({:and, q, r}, var_map),
    do: "(and #{render_nat_pred(q, var_map)} #{render_nat_pred(r, var_map)})"

  defp render_nat_pred({:or, q, r}, var_map),
    do: "(or #{render_nat_pred(q, var_map)} #{render_nat_pred(r, var_map)})"

  defp render_nat_pred({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, var_map) do
    lhs = render_nat_sum(ps, cl, var_map)
    rhs = render_nat_sum(ns, cr, var_map)
    "(c-lt-nat #{lhs} #{rhs})"
  end

  defp render_nat_sum(ws, c, var_map) do
    terms =
      ws
      |> Enum.with_index()
      |> Enum.flat_map(fn {w, d} ->
        case w do
          0 -> []
          1 -> [Map.fetch!(var_map, d)]
          n -> ["(times #{n} #{Map.fetch!(var_map, d)})"]
        end
      end)

    all_terms = if c > 0, do: terms ++ ["#{c}"], else: terms

    case all_terms do
      [] -> "0"
      [one] -> one
      [first | rest] -> Enum.reduce(rest, first, fn term, acc -> "(plus #{acc} #{term})" end)
    end
  end

  defp build_synth_policy_nat_agrees(policy_prog, dims, act_u32_map, act_u32_fn) do
    dim_args = Enum.map_join(dims, " ", fn d -> "(get-dim s #{d})" end)
    dim_exprs = Map.new(dims, fn d -> {d, "(get-dim s #{d})"} end)
    proof = prove_nat_policy_eq(policy_prog, act_u32_map, act_u32_fn, dim_exprs)

    """
    def synth-policy-nat-agrees : evidence
        Π (+ s : State) →
        {synthPolicyNat #{dim_args} ≡ #{act_u32_fn} (policy s) : U32} :=
      λ (+ s : State) →
        rewrite (policy-eq-eval-policy s)
          motive (λ a → {synthPolicyNat #{dim_args} ≡ #{act_u32_fn} a : U32}) in
        #{proof}
    """
    |> String.trim_trailing()
  end

  defp prove_nat_policy_eq({:action, _act}, _act_u32_map, _act_u32_fn, _dim_exprs), do: "refl"

  defp prove_nat_policy_eq({:branch, pred, tb, fb}, act_u32_map, act_u32_fn, dim_exprs) do
    {nat_pred, pred_proof} = prove_nat_pred_eq(pred, dim_exprs)
    nat_tb = render_nat_policy(tb, act_u32_map, dim_exprs)
    nat_fb = render_nat_policy(fb, act_u32_map, dim_exprs)
    tb_str = render_policy_prog(tb, false)
    fb_str = render_policy_prog(fb, false)
    pt = prove_nat_policy_eq(tb, act_u32_map, act_u32_fn, dim_exprs)
    pf = prove_nat_policy_eq(fb, act_u32_map, act_u32_fn, dim_exprs)

    match_term =
      "(match #{nat_pred} motive (λ (b : Bool) → {(match b motive (λ _ → U32) | true => #{nat_tb} | false => #{nat_fb}) ≡ #{act_u32_fn} (match b motive (λ _ → Action) | true => eval-policy #{tb_str} s | false => eval-policy #{fb_str} s) : U32}) | true => #{pt} | false => #{pf})"

    if pred_proof == "refl" do
      match_term
    else
      "(rewrite #{pred_proof} motive (λ z → {(match #{nat_pred} motive (λ _ → U32) | true => #{nat_tb} | false => #{nat_fb}) ≡ #{act_u32_fn} (match z motive (λ _ → Action) | true => eval-policy #{tb_str} s | false => eval-policy #{fb_str} s) : U32}) in #{match_term})"
    end
  end

  # Proves `{eval pred s ≡ nat_pred : Bool}` and returns `{nat_pred, proof}`.
  defp prove_nat_pred_eq(true, _dim_exprs), do: {"true", "refl"}
  defp prove_nat_pred_eq(false, _dim_exprs), do: {"false", "refl"}

  defp prove_nat_pred_eq({:not, q}, dim_exprs) do
    {q_nat, q_pf} = prove_nat_pred_eq(q, dim_exprs)
    expr = "(not #{q_nat})"

    pf =
      if q_pf == "refl" do
        "refl"
      else
        "(cong Bool Bool (λ (z : Bool) → not z) (eval #{render_pred(q)} s) #{q_nat} #{q_pf})"
      end

    {expr, pf}
  end

  defp prove_nat_pred_eq({op, q, r}, dim_exprs) when op in [:and, :or] do
    op_name = Atom.to_string(op)
    {q_nat, q_pf} = prove_nat_pred_eq(q, dim_exprs)
    {r_nat, r_pf} = prove_nat_pred_eq(r, dim_exprs)
    q_ev = "(eval #{render_pred(q)} s)"
    r_ev = "(eval #{render_pred(r)} s)"
    expr = "(#{op_name} #{q_nat} #{r_nat})"

    pf =
      combine_bin_eq(
        "Bool",
        "(#{op_name} #{q_ev} #{r_ev})",
        "(#{op_name} #{q_nat} #{r_ev})",
        expr,
        q_pf,
        r_pf,
        fn ->
          "(cong Bool Bool (λ (z : Bool) → #{op_name} z #{r_ev}) #{q_ev} #{q_nat} #{q_pf})"
        end,
        fn ->
          "(cong Bool Bool (λ (z : Bool) → #{op_name} #{q_nat} z) #{r_ev} #{r_nat} #{r_pf})"
        end
      )

    {expr, pf}
  end

  defp prove_nat_pred_eq({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, _dim_exprs) do
    {lhs_nat, lhs_pf} = prove_lin_plus_c_eq(ps, cl)
    {rhs_nat, rhs_pf} = prove_lin_plus_c_eq(ns, cr)
    lhs_raw = "(plus (eval-lin #{Features.muro_nlist(ps)} 0 s) #{cl})"
    rhs_raw = "(plus (eval-lin #{Features.muro_nlist(ns)} 0 s) #{cr})"
    expr = "(c-lt-nat #{lhs_nat} #{rhs_nat})"

    pf =
      combine_bin_eq(
        "Bool",
        "(c-lt-nat #{lhs_raw} #{rhs_raw})",
        "(c-lt-nat #{lhs_nat} #{rhs_raw})",
        expr,
        lhs_pf,
        rhs_pf,
        fn ->
          "(cong Nat Bool (λ (z : Nat) → c-lt-nat z #{rhs_raw}) #{lhs_raw} #{lhs_nat} #{lhs_pf})"
        end,
        fn ->
          "(cong Nat Bool (λ (z : Nat) → c-lt-nat #{lhs_nat} z) #{rhs_raw} #{rhs_nat} #{rhs_pf})"
        end
      )

    {expr, pf}
  end

  # Proves `{plus (eval-lin ws 0 s) c ≡ nat_sum : Nat}`.
  defp prove_lin_plus_c_eq(ws, c) do
    {lin_expr, lin_pf} = prove_eval_lin_eq(ws, 0)
    raw_lin = "(eval-lin #{Features.muro_nlist(ws)} 0 s)"

    p_step1 =
      if lin_pf == "refl" do
        "refl"
      else
        "(cong Nat Nat (λ (z : Nat) → plus z #{c}) #{raw_lin} #{lin_expr} #{lin_pf})"
      end

    cond do
      lin_expr == "0" ->
        {"#{c}", p_step1}

      c == 0 ->
        p_zero = "(c-plus-zero #{lin_expr})"

        pf =
          if p_step1 == "refl" do
            p_zero
          else
            "(c-eq-trans Nat (plus #{raw_lin} 0) (plus #{lin_expr} 0) #{lin_expr} #{p_step1} #{p_zero})"
          end

        {lin_expr, pf}

      true ->
        {"(plus #{lin_expr} #{c})", p_step1}
    end
  end

  # Proves `{eval-lin ws d s ≡ expr : Nat}`, dropping 0 weights and simplifying 1*u to u.
  defp prove_eval_lin_eq([], _d), do: {"0", "refl"}

  defp prove_eval_lin_eq([w | rest], d) do
    {rest_expr, rest_pf} = prove_eval_lin_eq(rest, d + 1)
    ws_str = Features.muro_nlist([w | rest])
    rest_str = Features.muro_nlist(rest)
    raw = "(eval-lin #{ws_str} #{d} s)"
    raw_head = "(times #{w} (get-dim s #{d}))"
    raw_tail = "(eval-lin #{rest_str} #{d + 1} s)"
    unfolded = "(plus #{raw_head} #{raw_tail})"
    p_unfold = "(c-eval-lin-cons #{w} #{rest_str} #{d} s)"

    {head_expr, head_pf} =
      case w do
        0 -> {"0", "(c-times-zero-left (get-dim s #{d}))"}
        1 -> {"(get-dim s #{d})", "(c-times-one-left (get-dim s #{d}))"}
        _ -> {raw_head, "refl"}
      end

    mid = "(plus #{head_expr} #{rest_expr})"

    p_both =
      combine_bin_eq(
        "Nat",
        unfolded,
        "(plus #{head_expr} #{raw_tail})",
        mid,
        head_pf,
        rest_pf,
        fn ->
          "(cong Nat Nat (λ (z : Nat) → plus z #{raw_tail}) #{raw_head} #{head_expr} #{head_pf})"
        end,
        fn ->
          "(cong Nat Nat (λ (z : Nat) → plus #{head_expr} z) #{raw_tail} #{rest_expr} #{rest_pf})"
        end
      )

    p_to_mid =
      if p_both == "refl" do
        p_unfold
      else
        "(c-eq-trans Nat #{raw} #{unfolded} #{mid} #{p_unfold} #{p_both})"
      end

    cond do
      head_expr == "0" ->
        {rest_expr, p_to_mid}

      rest_expr == "0" ->
        p_zero = "(c-plus-zero #{head_expr})"
        {head_expr, "(c-eq-trans Nat #{raw} #{mid} #{head_expr} #{p_to_mid} #{p_zero})"}

      true ->
        {mid, p_to_mid}
    end
  end

  defp combine_bin_eq(_ty, _s0, _s1, _s2, "refl", "refl", _p1_fn, _p2_fn), do: "refl"
  defp combine_bin_eq(_ty, _s0, _s1, _s2, _pf1, "refl", p1_fn, _p2_fn), do: p1_fn.()
  defp combine_bin_eq(_ty, _s0, _s1, _s2, "refl", _pf2, _p1_fn, p2_fn), do: p2_fn.()

  defp combine_bin_eq(ty, s0, s1, s2, _pf1, _pf2, p1_fn, p2_fn) do
    "(c-eq-trans #{ty} #{s0} #{s1} #{s2} #{p1_fn.()} #{p2_fn.()})"
  end

  # Generates `synth-policy-u32-no-overflow`, formally proving via `wlink`
  # (`mulc-some-u32`, `addc-some-u32`) that every multiplication and addition
  # in `synthPolicyU32` stays strictly below 2^32 on `safe-box` and yields
  # `toU32` of the exact Nat sum.
  defp build_synth_policy_u32_no_overflow(host, policy_prog, dims) do
    has_wlink =
      MapSet.member?(host.names, "addc-some-u32") or not MapSet.member?(host.names, "times")

    if not has_wlink do
      ""
    else
      dim_pos = dims |> Enum.with_index() |> Map.new()

      hi_map =
        dims
        |> Enum.with_index()
        |> Map.new(fn {d, pos} -> {pos, elem(Enum.at(host.safe_box, d), 1)} end)

      sums = collect_policy_sums(policy_prog)

      {obligations, counts} =
        Enum.reduce(sums, {[], %{0 => 0, 1 => 0}}, fn {ws, c}, {obs_acc, cnt_acc} ->
          tree = build_sum_tree(ws, c, dim_pos)
          {node_obs, cnt_acc2} = collect_sum_obligations(tree, hi_map, cnt_acc)
          {obs_acc ++ node_obs, cnt_acc2}
        end)

      {final_obs, final_counts} =
        if obligations == [] do
          # Policy compares bare coordinates against constants (no mul/add ops);
          # still formally prove each input coordinate fits strictly below 2^32.
          Enum.reduce(0..(length(dims) - 1), {[], counts}, fn pos, {acc, cnt} ->
            hi = Map.fetch!(hi_map, pos)
            {v, cnt2} = alloc_le_var(cnt, pos)
            ty = "Le (suc (toNat u#{pos})) 4294967296"
            pf = "(le-trans (suc (toNat u#{pos})) (suc #{hi}) 4294967296 #{v} tt)"
            {acc ++ [{ty, pf}], cnt2}
          end)
        else
          {obligations, counts}
        end

      u_binders =
        Enum.map_join(0..(length(dims) - 1), " → ", fn pos -> "Π (+ u#{pos} : U32)" end)

      le_binders =
        Enum.map_join(0..(length(dims) - 1), " → ", fn pos ->
          "Π (_ : Le (toNat u#{pos}) #{Map.fetch!(hi_map, pos)})"
        end)

      u_lams =
        Enum.map_join(0..(length(dims) - 1), " → ", fn pos -> "λ (+ u#{pos} : U32)" end)

      le_lams =
        Enum.map_join(0..(length(dims) - 1), " → ", fn pos ->
          "λ (hu#{pos} : Le (toNat u#{pos}) #{Map.fetch!(hi_map, pos)})"
        end)

      copy_lets =
        Enum.flat_map(0..(length(dims) - 1), fn pos ->
          n = Map.get(final_counts, pos, 0)
          hi = Map.fetch!(hi_map, pos)
          build_le_copy_lets(pos, hi, n)
        end)
        |> Enum.join("\n")

      ret_type = fold_prod_type(Enum.map(final_obs, &elem(&1, 0)))
      body_tuple = fold_pair_expr(Enum.map(final_obs, &elem(&1, 1)))

      copy_block = if copy_lets == "", do: "", else: copy_lets <> "\n    "

      """
      def c-u32-mul-fits : evidence
          Π (+ w : Nat) → Π (+ u : U32) → Π (+ ub : Nat) →
          Π (_ : {toNat (toU32 w) ≡ w : Nat}) →
          Π (_ : Le (toNat u) ub) →
          Π (_ : Le (suc (times w ub)) 4294967296) →
          {mulc (toU32 w) u ≡ wsome (toU32 (times w (toNat u))) : Opt U32} :=
        λ (+ w : Nat) → λ (+ u : U32) → λ (+ ub : Nat) →
        λ (hw : {toNat (toU32 w) ≡ w : Nat}) →
        λ (hu : Le (toNat u) ub) →
        λ (hfit : Le (suc (times w ub)) 4294967296) →
          let (hw1, hw2) = c-eq-copy Nat (toNat (toU32 w)) w hw in
          rewrite (sym Nat (toNat (toU32 w)) w hw1)
            motive (λ z → {mulc (toU32 w) u ≡ wsome (toU32 (times z (toNat u))) : Opt U32}) in
          mulc-some-u32 (toU32 w) u
            (rewrite hw2 motive (λ z → Le (suc (times z (toNat u))) 4294967296) in
             le-trans (suc (times w (toNat u))) (suc (times w ub)) 4294967296
               (c-times-mono-right w (toNat u) ub hu) hfit)

      def c-u32-mul-tonat : evidence
          Π (+ w : Nat) → Π (+ u : U32) →
          Π (_ : {toNat (toU32 w) ≡ w : Nat}) →
          Π (_ : {mulc (toU32 w) u ≡ wsome (toU32 (times w (toNat u))) : Opt U32}) →
          {toNat (toU32 (times w (toNat u))) ≡ times w (toNat u) : Nat} :=
        λ (+ w : Nat) → λ (+ u : U32) →
        λ (hw : {toNat (toU32 w) ≡ w : Nat}) →
        λ (h : {mulc (toU32 w) u ≡ wsome (toU32 (times w (toNat u))) : Opt U32}) →
          rewrite (sym Nat (toNat (toU32 w)) w hw)
            motive (λ z → {toNat (toU32 (times w (toNat u))) ≡ times z (toNat u) : Nat}) in
          mulc-val-u32 (toU32 w) u (toU32 (times w (toNat u))) h

      def c-u32-add-fits : evidence
          Π (+ a : U32) → Π (+ b : U32) →
          Π (+ na : Nat) → Π (+ nb : Nat) →
          Π (+ ua : Nat) → Π (+ ub : Nat) →
          Π (_ : {toNat a ≡ na : Nat}) →
          Π (_ : {toNat b ≡ nb : Nat}) →
          Π (_ : Le na ua) →
          Π (_ : Le nb ub) →
          Π (_ : Le (suc (plus ua ub)) 4294967296) →
          {addc a b ≡ wsome (toU32 (plus na nb)) : Opt U32} :=
        λ (+ a : U32) → λ (+ b : U32) →
        λ (+ na : Nat) → λ (+ nb : Nat) →
        λ (+ ua : Nat) → λ (+ ub : Nat) →
        λ (ha : {toNat a ≡ na : Nat}) →
        λ (hb : {toNat b ≡ nb : Nat}) →
        λ (hua : Le na ua) →
        λ (hub : Le nb ub) →
        λ (hfit : Le (suc (plus ua ub)) 4294967296) →
          let (ha1, ha2) = c-eq-copy Nat (toNat a) na ha in
          let (hb1, hb2) = c-eq-copy Nat (toNat b) nb hb in
          rewrite (sym Nat (toNat a) na ha1)
            motive (λ za → {addc a b ≡ wsome (toU32 (plus za nb)) : Opt U32}) in
          rewrite (sym Nat (toNat b) nb hb1)
            motive (λ zb → {addc a b ≡ wsome (toU32 (plus (toNat a) zb)) : Opt U32}) in
          addc-some-u32 a b
            (rewrite ha2 motive (λ za → Le (suc (plus za (toNat b))) 4294967296) in
             rewrite hb2 motive (λ zb → Le (suc (plus na zb)) 4294967296) in
             le-trans (suc (plus na nb)) (suc (plus ua ub)) 4294967296
               (c-plus-mono na ua nb ub hua hub) hfit)

      def c-u32-add-tonat : evidence
          Π (+ a : U32) → Π (+ b : U32) → Π (+ na : Nat) → Π (+ nb : Nat) →
          Π (_ : {toNat a ≡ na : Nat}) → Π (_ : {toNat b ≡ nb : Nat}) →
          Π (_ : {addc a b ≡ wsome (toU32 (plus na nb)) : Opt U32}) →
          {toNat (toU32 (plus na nb)) ≡ plus na nb : Nat} :=
        λ (+ a : U32) → λ (+ b : U32) → λ (+ na : Nat) → λ (+ nb : Nat) →
        λ (ha : {toNat a ≡ na : Nat}) → λ (hb : {toNat b ≡ nb : Nat}) →
        λ (h : {addc a b ≡ wsome (toU32 (plus na nb)) : Opt U32}) →
          rewrite (sym Nat (toNat a) na ha)
            motive (λ za → {toNat (toU32 (plus na nb)) ≡ plus za nb : Nat}) in
          rewrite (sym Nat (toNat b) nb hb)
            motive (λ zb → {toNat (toU32 (plus na nb)) ≡ plus (toNat a) zb : Nat}) in
          addc-val-u32 a b (toU32 (plus na nb)) h

      def synth-policy-u32-no-overflow : evidence
          #{u_binders} →
          #{le_binders} →
          #{ret_type} :=
        #{u_lams} →
        #{le_lams} →
          #{copy_block}#{body_tuple}
      """
      |> String.trim_trailing()
    end
  end

  defp collect_policy_sums({:action, _}), do: []

  defp collect_policy_sums({:branch, pred, tb, fb}) do
    collect_pred_sums(pred) ++ collect_policy_sums(tb) ++ collect_policy_sums(fb)
  end

  defp collect_pred_sums(true), do: []
  defp collect_pred_sums(false), do: []
  defp collect_pred_sums({:not, q}), do: collect_pred_sums(q)
  defp collect_pred_sums({:and, q, r}), do: collect_pred_sums(q) ++ collect_pred_sums(r)
  defp collect_pred_sums({:or, q, r}), do: collect_pred_sums(q) ++ collect_pred_sums(r)
  defp collect_pred_sums({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}), do: [{ps, cl}, {ns, cr}]

  defp build_sum_tree(ws, c, dim_pos) do
    terms =
      ws
      |> Enum.with_index()
      |> Enum.flat_map(fn {w, d} ->
        case w do
          0 -> []
          1 -> [{:var, Map.fetch!(dim_pos, d)}]
          n -> [{:mul, n, Map.fetch!(dim_pos, d)}]
        end
      end)

    all_terms = if c > 0, do: terms ++ [{:const, c}], else: terms

    case all_terms do
      [] -> {:const, 0}
      [one] -> one
      [first | rest] -> Enum.reduce(rest, first, fn term, acc -> {:add, acc, term} end)
    end
  end

  defp collect_sum_obligations(node, hi_map, counts) do
    {_info, obs, counts2} = emit_sum_node(node, hi_map, counts)
    {obs, counts2}
  end

  defp emit_sum_node({:var, pos}, hi_map, counts) do
    hi = Map.fetch!(hi_map, pos)

    info = %{
      u32: "u#{pos}",
      nat: "(toNat u#{pos})",
      ub: hi,
      tonat_fn: fn c -> {"refl", c} end,
      le_fn: fn c -> alloc_le_var(c, pos) end
    }

    {info, [], counts}
  end

  defp emit_sum_node({:const, val}, _hi_map, counts) do
    info = %{
      u32: "(toU32 #{val})",
      nat: "#{val}",
      ub: val,
      tonat_fn: fn c -> {"refl", c} end,
      le_fn: fn c -> {"tt", c} end
    }

    {info, [], counts}
  end

  defp emit_sum_node({:mul, w, pos}, hi_map, counts) do
    hi = Map.fetch!(hi_map, pos)
    ub = w * hi
    nat = "(times #{w} (toNat u#{pos}))"
    u32 = "(toU32 #{nat})"
    fit_ty = "{mulc (toU32 #{w}) u#{pos} ≡ wsome #{u32} : Opt U32}"

    mk_fit = fn c ->
      {v, c2} = alloc_le_var(c, pos)
      {"(c-u32-mul-fits #{w} u#{pos} #{hi} refl #{v} tt)", c2}
    end

    {fit_pf, counts2} = mk_fit.(counts)

    info = %{
      u32: u32,
      nat: nat,
      ub: ub,
      tonat_fn: fn c ->
        {fp, c2} = mk_fit.(c)
        {"(c-u32-mul-tonat #{w} u#{pos} refl #{fp})", c2}
      end,
      le_fn: fn c ->
        {v, c2} = alloc_le_var(c, pos)
        {"(c-times-mono-right #{w} (toNat u#{pos}) #{hi} #{v})", c2}
      end
    }

    {info, [{fit_ty, fit_pf}], counts2}
  end

  defp emit_sum_node({:add, left, right}, hi_map, counts) do
    {li, l_obs, counts1} = emit_sum_node(left, hi_map, counts)
    {ri, r_obs, counts2} = emit_sum_node(right, hi_map, counts1)

    ub = li.ub + ri.ub
    nat = "(plus #{li.nat} #{ri.nat})"
    u32 = "(toU32 #{nat})"
    fit_ty = "{addc #{li.u32} #{ri.u32} ≡ wsome #{u32} : Opt U32}"

    mk_fit = fn c ->
      {l_tonat, c1} = li.tonat_fn.(c)
      {r_tonat, c2} = ri.tonat_fn.(c1)
      {l_le, c3} = li.le_fn.(c2)
      {r_le, c4} = ri.le_fn.(c3)

      pf =
        "(c-u32-add-fits #{li.u32} #{ri.u32} #{li.nat} #{ri.nat} #{li.ub} #{ri.ub} #{l_tonat} #{r_tonat} #{l_le} #{r_le} tt)"

      {pf, c4}
    end

    {fit_pf, counts3} = mk_fit.(counts2)

    info = %{
      u32: u32,
      nat: nat,
      ub: ub,
      tonat_fn: fn c ->
        {l_tonat, c1} = li.tonat_fn.(c)
        {r_tonat, c2} = ri.tonat_fn.(c1)
        {fp, c3} = mk_fit.(c2)

        {"(c-u32-add-tonat #{li.u32} #{ri.u32} #{li.nat} #{ri.nat} #{l_tonat} #{r_tonat} #{fp})",
         c3}
      end,
      le_fn: fn c ->
        {l_le, c1} = li.le_fn.(c)
        {r_le, c2} = ri.le_fn.(c1)
        {"(c-plus-mono #{li.nat} #{li.ub} #{ri.nat} #{ri.ub} #{l_le} #{r_le})", c2}
      end
    }

    {info, l_obs ++ r_obs ++ [{fit_ty, fit_pf}], counts3}
  end

  defp alloc_le_var(counts, pos) do
    idx = Map.get(counts, pos, 0)
    {"hu#{pos}_#{idx}", Map.put(counts, pos, idx + 1)}
  end

  defp build_le_copy_lets(_pos, _hi, 0), do: []

  defp build_le_copy_lets(pos, hi, 1) do
    ["    let (hu#{pos}_0, _) = c-le-copy (toNat u#{pos}) #{hi} hu#{pos} in"]
  end

  defp build_le_copy_lets(pos, hi, n) when n >= 2 do
    Enum.map(0..(n - 2), fn i ->
      src = if i == 0, do: "hu#{pos}", else: "hu#{pos}_r#{i}"
      rhs = if i == n - 2, do: "hu#{pos}_#{n - 1}", else: "hu#{pos}_r#{i + 1}"
      "    let (hu#{pos}_#{i}, #{rhs}) = c-le-copy (toNat u#{pos}) #{hi} #{src} in"
    end)
  end

  defp fold_pair_expr([single]), do: single
  defp fold_pair_expr([head | rest]), do: "(#{head}, #{fold_pair_expr(rest)})"

  defp fold_prod_type([single]), do: single
  defp fold_prod_type([head | rest]), do: "#{head} ×\n        (#{fold_prod_type(rest)})"

  # Direct closed-witness U32 and batchSynthPolicy agreement proofs against
  # `actToU32 (policy (mk-state ...))` across every witnessed action class and
  # `init-box` center/endpoints.
  defp build_gpu_witness_agrees(host, cegar, dims, act_u32_fn) do
    action_pts =
      host.actions
      |> Enum.flat_map(fn a ->
        case Map.fetch(cegar.witnesses, a) do
          {:ok, coords} -> [coords]
          :error -> []
        end
      end)

    init_pts =
      Cegar.sample_box_points(host.init_box, 5)
      |> Enum.filter(fn coords ->
        host.get_coords.(host.mk_state.(coords)) == coords
      end)

    pts = (action_pts ++ init_pts) |> Enum.uniq()

    if pts == [] do
      ""
    else
      k = length(pts)

      single_types =
        Enum.map(pts, fn coords ->
          u_args = Enum.map_join(dims, " ", fn d -> "(toU32 #{Enum.at(coords, d)})" end)
          st = "(mk-state #{Features.muro_nlist(coords)})"
          "{synthPolicyU32 #{u_args} ≡ #{act_u32_fn} (policy #{st}) : U32}"
        end)

      single_ty = fold_prod_type(single_types)
      single_pf = fold_pair_expr(List.duplicate("refl", k))

      vec_args =
        Enum.map_join(dims, " ", fn d ->
          vals = Enum.map(pts, fn coords -> "(toU32 #{Enum.at(coords, d)})" end)
          render_u32_vec(vals)
        end)

      expected_vals =
        Enum.map(pts, fn coords ->
          "(#{act_u32_fn} (policy (mk-state #{Features.muro_nlist(coords)})))"
        end)

      expected_vec = render_u32_vec(expected_vals)

      """
      def synth-policy-u32-witness-agrees : evidence
          #{single_ty} :=
        #{single_pf}

      def batch-synth-policy-witness-agrees : evidence
          {batchSynthPolicy #{k} #{vec_args} ≡ #{expected_vec} : Vec U32 #{k}} :=
        refl
      """
      |> String.trim_trailing()
    end
  end

  defp render_u32_vec([]), do: "vnil"

  defp render_u32_vec([head | rest]) do
    "(vcons #{length(rest)} #{head} #{render_u32_vec(rest)})"
  end

  defp policy_used_dims({:action, _}), do: []

  defp policy_used_dims({:branch, pred, tb, fb}) do
    (pred_used_dims(pred) ++ policy_used_dims(tb) ++ policy_used_dims(fb))
    |> Enum.uniq()
    |> Enum.sort()
  end

  defp pred_used_dims(true), do: []
  defp pred_used_dims(false), do: []
  defp pred_used_dims({:feat, f}), do: Features.used_dims(f)
  defp pred_used_dims({:not, q}), do: pred_used_dims(q)
  defp pred_used_dims({:and, q, r}), do: Enum.uniq(pred_used_dims(q) ++ pred_used_dims(r))
  defp pred_used_dims({:or, q, r}), do: Enum.uniq(pred_used_dims(q) ++ pred_used_dims(r))

  defp policy_fits_u32?({:action, _}, _safe_box), do: true

  defp policy_fits_u32?({:branch, pred, tb, fb}, safe_box) do
    pred_fits_u32?(pred, safe_box) and
      policy_fits_u32?(tb, safe_box) and
      policy_fits_u32?(fb, safe_box)
  end

  defp pred_fits_u32?(true, _), do: true
  defp pred_fits_u32?(false, _), do: true
  defp pred_fits_u32?({:not, q}, sb), do: pred_fits_u32?(q, sb)
  defp pred_fits_u32?({:and, q, r}, sb), do: pred_fits_u32?(q, sb) and pred_fits_u32?(r, sb)
  defp pred_fits_u32?({:or, q, r}, sb), do: pred_fits_u32?(q, sb) and pred_fits_u32?(r, sb)

  defp pred_fits_u32?({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, safe_box) do
    max_lhs =
      Enum.zip(ps, safe_box)
      |> Enum.reduce(cl, fn {w, {_lo, hi}}, acc -> acc + w * hi end)

    max_rhs =
      Enum.zip(ns, safe_box)
      |> Enum.reduce(cr, fn {w, {_lo, hi}}, acc -> acc + w * hi end)

    max_lhs <= @u32_max and max_rhs <= @u32_max
  end

  defp render_u32_policy({:action, act}, act_idx, _var_map) do
    "toU32 #{Map.fetch!(act_idx, act)}"
  end

  defp render_u32_policy({:branch, pred, tb, fb}, act_idx, var_map) do
    "(match #{render_u32_pred(pred, var_map)} motive (λ _ → U32) | wtrue => #{render_u32_policy(tb, act_idx, var_map)} | wfalse => #{render_u32_policy(fb, act_idx, var_map)})"
  end

  defp render_u32_pred(true, _var_map), do: "wtrue"
  defp render_u32_pred(false, _var_map), do: "wfalse"

  defp render_u32_pred({:not, q}, var_map) do
    "(match #{render_u32_pred(q, var_map)} motive (λ _ → WBool) | wtrue => wfalse | wfalse => wtrue)"
  end

  defp render_u32_pred({:and, q, r}, var_map) do
    "(match #{render_u32_pred(q, var_map)} motive (λ _ → WBool) | wtrue => #{render_u32_pred(r, var_map)} | wfalse => wfalse)"
  end

  defp render_u32_pred({:or, q, r}, var_map) do
    "(match #{render_u32_pred(q, var_map)} motive (λ _ → WBool) | wtrue => wtrue | wfalse => #{render_u32_pred(r, var_map)})"
  end

  defp render_u32_pred({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, var_map) do
    lhs = render_u32_sum(ps, cl, var_map)
    rhs = render_u32_sum(ns, cr, var_map)
    "(lti #{lhs} #{rhs})"
  end

  defp render_u32_sum(ws, c, var_map) do
    terms =
      ws
      |> Enum.with_index()
      |> Enum.flat_map(fn {w, d} ->
        case w do
          0 -> []
          1 -> [Map.fetch!(var_map, d)]
          n -> ["(muli (toU32 #{n}) #{Map.fetch!(var_map, d)})"]
        end
      end)

    all_terms = if c > 0, do: terms ++ ["(toU32 #{c})"], else: terms

    case all_terms do
      [] -> "(toU32 0)"
      [one] -> one
      [first | rest] -> Enum.reduce(rest, first, fn term, acc -> "(addi #{acc} #{term})" end)
    end
  end

  # Builds parallel per-leaf proof definitions `cegar-leaf-0 .. cegar-leaf-(M-1)`
  # and the nested `TreeValid` tuple expression.
  defp build_leaf_proofs(host, policy_prog, tree) do
    {defs_rev, tuple_str, count} = walk_leaf_proofs(host, policy_prog, tree, [], 0)
    {Enum.reverse(defs_rev), tuple_str, count}
  end

  defp walk_leaf_proofs(_host, _pol, :fail, defs, cnt), do: {defs, "tt", cnt}

  defp walk_leaf_proofs(host, pol, {:leaf, box}, defs, cnt) do
    b_str = render_box(box)
    name = "cegar-leaf-#{cnt}"
    pol_proof = build_policy_bl_proof(host, pol, [box])

    def_str =
      """
      def #{name} : evidence {leaf-valid-bool #{b_str} inv-tree ≡ true : Bool} :=
        c-leaf-valid-witness #{b_str} inv-tree refl
          #{pol_proof}
      """
      |> String.trim_trailing()

    {[def_str | defs], name, cnt + 1}
  end

  defp walk_leaf_proofs(host, pol, {:split, _d, _c, l, r}, defs, cnt) do
    {defs1, pl, cnt1} = walk_leaf_proofs(host, pol, l, defs, cnt)
    {defs2, pr, cnt2} = walk_leaf_proofs(host, pol, r, defs1, cnt1)
    {defs2, "(#{pl}, #{pr})", cnt2}
  end

  defp build_policy_bl_proof(host, {:action, act}, boxes) do
    build_step_bl_proof(host, act, boxes)
  end

  defp build_policy_bl_proof(host, {:branch, pred, tb, fb}, boxes) do
    bs_str = render_box_list(boxes)
    t_boxes = Enum.flat_map(boxes, &Cegar.tighten_pred(pred, true, &1))
    f_boxes = Enum.flat_map(boxes, &Cegar.tighten_pred(pred, false, &1))

    pt = build_policy_bl_proof(host, tb, t_boxes)
    pf = build_policy_bl_proof(host, fb, f_boxes)

    "(c-policy-branch-witness #{render_pred(pred)} #{render_policy_prog(tb, false)} #{render_policy_prog(fb, false)} #{bs_str} #{render_box_list(t_boxes)} #{render_box_list(f_boxes)} inv-tree refl #{pt} refl #{pf})"
  end

  defp build_step_bl_proof(_host, _act, []), do: "refl"

  defp build_step_bl_proof(host, act, [box | rest]) do
    nxt = host.step_box.(box, act)
    rest_proof = build_step_bl_proof(host, act, rest)

    "(c-step-bl-cons #{render_box(box)} #{render_box_list(rest)} #{render_box(nxt)} #{act} inv-tree refl refl refl #{rest_proof})"
  end

  @doc false
  def render_box([]), do: "bnil"
  def render_box([{lo, hi} | rest]), do: "(bcons #{lo} #{hi} #{render_box(rest)})"

  defp render_box_list([]), do: "blnil"
  defp render_box_list([b | rest]), do: "(blcons #{render_box(b)} #{render_box_list(rest)})"

  defp render_tree(:fail), do: "cfail"
  defp render_tree({:leaf, box}), do: "(cleaf #{render_box(box)})"

  defp render_tree({:split, dim, cut, l, r}) do
    "(csplit #{dim} #{cut} #{render_tree(l)} #{render_tree(r)})"
  end

  @doc false
  def render_pred(true), do: "truep"
  def render_pred(false), do: "falsep"
  def render_pred({:feat, f}), do: "(feat #{Features.muro_term(f)})"
  def render_pred({:not, q}), do: "(notp #{render_pred(q)})"
  def render_pred({:and, q, r}), do: "(andp #{render_pred(q)} #{render_pred(r)})"
  def render_pred({:or, q, r}), do: "(orp #{render_pred(q)} #{render_pred(r)})"

  defp render_policy_prog({:action, act}, _use_survivor), do: "(paction #{act})"

  defp render_policy_prog({:branch, _pred, tb, fb}, true) do
    "(pbranch survivor #{render_policy_prog(tb, false)} #{render_policy_prog(fb, false)})"
  end

  defp render_policy_prog({:branch, pred, tb, fb}, false) do
    "(pbranch #{render_pred(pred)} #{render_policy_prog(tb, false)} #{render_policy_prog(fb, false)})"
  end

  @doc false
  def render_pred_readable(true), do: "true"
  def render_pred_readable(false), do: "false"
  def render_pred_readable({:feat, f}), do: Features.render(f)
  def render_pred_readable({:not, q}), do: "not (#{render_pred_readable(q)})"

  def render_pred_readable({:and, q, r}),
    do: "(#{render_pred_readable(q)} and #{render_pred_readable(r)})"

  def render_pred_readable({:or, q, r}),
    do: "(#{render_pred_readable(q)} or #{render_pred_readable(r)})"

  @doc false
  def render_policy_comment({:action, act}), do: act

  def render_policy_comment({:periodic, prog, period}) do
    "periodic(P=#{period}): #{render_policy_comment(prog)}"
  end

  def render_policy_comment({:factored, ctor, axis_progs, 1}) do
    parts = Enum.map_join(axis_progs, ", ", &render_policy_comment/1)
    "#{ctor}(#{parts})"
  end

  def render_policy_comment({:factored, ctor, axis_progs, period}) do
    parts =
      axis_progs
      |> Enum.with_index()
      |> Enum.map_join("; ", fn {p, i} -> "axis#{i}: #{render_policy_comment(p)}" end)

    "periodic(P=#{period}) #{ctor}[#{parts}]"
  end

  def render_policy_comment({:branch, pred, tb, fb}) do
    "if #{render_pred_readable(pred)} then #{render_policy_comment(tb)} else #{render_policy_comment(fb)}"
  end

  defp rel(anchor, target) do
    Path.relative_to(Path.expand(target), Path.expand(anchor))
  end
end
