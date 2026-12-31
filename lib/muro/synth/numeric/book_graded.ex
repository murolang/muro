defmodule Muro.Synth.Numeric.BookGraded do
  @moduledoc false

  # Renders a complete, self-contained, zero-axiom Muro policy book for a
  # graded average-reward (and/or periodic, factored-action) numeric
  # environment certified by `Muro.Synth.Numeric.Cegar.verify_graded/3`.
  #
  # The output book:
  #   * deploys `policy-at` directly from the synthesized `PolicyProg`
  #     (factored per-axis `PolicyProg`s when `Action` is a product type,
  #     or flat `PolicyProg Action`), together with `policy-period` and
  #     zero-division `next-phase`;
  #   * verifies the per-phase potential-carrying CEGAR KD-tree invariant
  #     `inv-tree-0 .. inv-tree-(P-1)` via parallel O(1) per-leaf witnesses
  #     and `TreeValid`;
  #   * formally proves concrete infinite-horizon safety (`concrete-init-survives`),
  #     exact per-step Bellman-Ford potential progress (`concrete-inv-step-progress`),
  #     telescoping cumulative return lower bounds for every horizon `n` and
  #     every number `k` of gait periods (`concrete-init-return-bound`,
  #     `concrete-init-period-progress`), target-rate and strictly-positive
  #     net rate certificates (`concrete-cert-rate-exceeds-target`,
  #     `concrete-cert-rate-positive-net`), and full-horizon strictly-positive
  #     net progress from every state in `init-box`
  #     (`concrete-init-horizon-net-progress`,
  #     `concrete-init-horizon-strictly-positive`);
  #   * formally proves the CSH-RL (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
  #     finite state abstraction (`AbsState`,
  #     `project`, `embed`, `abs-section`, `policy-factors-through-abs`),
  #     quotient homomorphism (`QState`, `q-coindHomo`,
  #     `lift-quotient-coindHomo`, `abs-coindHomo`,
  #     `abs-coinductiveHomomorphism`), abstract optimality and dominance
  #     (`abs-policy-cshrl-optimal`, `abs-policy-dominates-all-policies`,
  #     `abs-policy-dominates-returns-sum`), and concrete transfer theorems
  #     (`concrete-init-proj-safe`, `concrete-init-tracks-abs-return`)
  #     (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1);
  #   * when the environment imports `std:gpu`, emits batched WGSL kernels
  #     (`synthPolicyU32`, `batchSynthPolicy`, and for periodic policies
  #     `nextPhaseU32`, `batchNextPhase`) with formal agreement and per-lane
  #     theorems.

  alias Muro.Synth.Numeric.{Book, BookGradedFaithful, Cegar, Features}

  @u32_max 4_294_967_295

  @doc false
  def render(host, policy_prog, cegar, anchor, opts \\ []) do
    env_import = rel(anchor, host.path)
    period = cegar.period
    policy_summary = Book.render_policy_comment(policy_prog)
    total_reachable = cegar.reachable_leaves

    faithful_plan = BookGradedFaithful.plan(host, policy_prog, cegar)
    imports = build_imports(host.names, env_import, match?({:ok, _}, faithful_plan))
    stream_defs = build_stream_defs(host.names)

    cshrl_result =
      case faithful_plan do
        {:ok, plan} -> BookGradedFaithful.render(host, policy_prog, cegar, plan)
        :fallback -> build_cshrl_section(host, policy_prog, cegar)
      end

    with {:ok, cshrl_section} <- cshrl_result do
      gpu_section = build_gpu_section(host, policy_prog, cegar)
      header = build_header(host, policy_summary, cegar, total_reachable, opts)

      text =
        [
          header,
          imports,
          helpers_section(period),
          feature_policy_section(host, policy_prog, period),
          tightening_section(),
          tree_section(host, policy_prog, cegar, period),
          concrete_section(host, cegar, period, stream_defs),
          cshrl_section,
          gpu_section
        ]
        |> Enum.reject(&(&1 == ""))
        |> Enum.join("\n\n")

      {:ok, text <> "\n"}
    end
  end

  defp build_header(host, policy_summary, cegar, leaf_count, opts) do
    regeneration = Keyword.get(opts, :regen_cmd)

    regen_line =
      if is_binary(regeneration) do
        "-- Regenerate with:\n--   #{regeneration}\n--\n"
      else
        ""
      end

    rate_line =
      if host.mode == :graded do
        net_num = cegar.cert_rate_num - host.reward_offset * cegar.cert_rate_den

        "-- Certified average rate: #{cegar.cert_rate_num}/#{cegar.cert_rate_den} (net +#{net_num}/#{cegar.cert_rate_den} above reward-offset #{host.reward_offset})"
      else
        "-- Certified survival rate: #{cegar.cert_rate_num}/#{cegar.cert_rate_den} (reward-max #{host.reward_max})"
      end

    """
    -- Synthesized numeric policy and formal graded-progress + CSH-RL certificate
    -- (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).
    -- Method: CEGAR + CEGIS with Bellman-Ford potential certification over
    -- generic CSH-RL Feature Template Language and periodic oscillator features
    -- (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1).
    --
    -- Synthesized policy (period #{cegar.period}): #{policy_summary}
    #{rate_line}
    -- Transient potential bound: cert-phi-max = #{cegar.phi_max}
    -- CEGAR partition: #{leaf_count} reachable safe leaves across #{cegar.period} phase(s) (#{cegar.splits} refinements).
    -- Zero axioms, postulates and admits, and zero holes.
    #{regen_line}-- All proofs are erased evidence; only run definitions are emitted.
    """
    |> String.trim_trailing()
  end

  defp build_imports(env_names, env_import, include_path?) do
    base =
      [
        unless(MapSet.member?(env_names, "Bool"), do: ~s(import "std:bool.muro")),
        unless(MapSet.member?(env_names, "Ordering"), do: ~s(import "std:ord.muro")),
        unless(MapSet.member?(env_names, "times"), do: ~s(import "std:word.muro")),
        if(include_path? and not MapSet.member?(env_names, "reflP"),
          do: ~s(import "std:path.muro")
        ),
        ~s(import "#{env_import}")
      ]
      |> Enum.reject(&is_nil/1)

    Enum.join(base, "\n")
  end

  # ---------------------------------------------------------------------------
  # 1. General Nat, Ordering, Division, Phase, and Potential Helpers
  # ---------------------------------------------------------------------------

  defp helpers_section(period) do
    """
    -- ---------------------------------------------------------------------------
    -- 1. General Nat, Ordering, Division, Phase, and Potential Helpers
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

    def c-bool-eq : evidence Π (a : Bool) → Π (b : Bool) → Bool :=
      λ (a : Bool) → λ (b : Bool) →
        match a motive (λ _ → Bool)
          | true => b
          | false => not b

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

    def c-plus-mid-swap : evidence Π (+ a : Nat) → Π (+ b : Nat) → Π (+ c : Nat) →
                                   {plus a (plus b c) ≡ plus b (plus a c) : Nat} :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (+ c : Nat) →
        c-eq-trans Nat (plus a (plus b c)) (plus (plus a b) c) (plus b (plus a c))
          (sym Nat (plus (plus a b) c) (plus a (plus b c)) (c-plus-assoc a b c))
          (c-eq-trans Nat (plus (plus a b) c) (plus (plus b a) c) (plus b (plus a c))
            (cong Nat Nat (λ (z : Nat) → plus z c) (plus a b) (plus b a) (c-plus-comm a b))
            (c-plus-assoc b a c))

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

    def c-minus-le-add : evidence Π (b : Nat) → Π (+ a : Nat) → Π (+ c : Nat) →
                                  Π (_ : Le (minus a b) c) → Le a (plus b c) :=
      λ (b : Nat) →
        match b motive (λ (k : Nat) → Π (+ a : Nat) → Π (+ c : Nat) →
          Π (_ : Le (minus a k) c) → Le a (plus k c))
          | 0 => λ (+ a : Nat) → λ (+ c : Nat) → λ (h : Le a c) → h
          | suc b1 => λ (+ a : Nat) → λ (+ c : Nat) →
              (match a motive (λ (x : Nat) → Π (_ : Le (minus x (suc b1)) c) → Le x (suc (plus b1 c)))
                | 0 => λ (_ : Le 0 c) → tt
                | suc a1 => λ (h : Le (minus a1 b1) c) → c-minus-le-add b1 a1 c h)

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

    def c-times-dist-right : evidence Π (+ q : Nat) → Π (a : Nat) → Π (+ b : Nat) →
                                      {times q (plus a b) ≡ plus (times q a) (times q b) : Nat} :=
      λ (+ q : Nat) → λ (a : Nat) → λ (+ b : Nat) →
        match a motive (λ (x : Nat) → {times q (plus x b) ≡ plus (times q x) (times q b) : Nat})
          | 0 => refl
          | suc a1 =>
              c-eq-trans Nat
                (plus q (times q (plus a1 b)))
                (plus q (plus (times q a1) (times q b)))
                (plus (plus q (times q a1)) (times q b))
                (cong Nat Nat (λ (z : Nat) → plus q z)
                  (times q (plus a1 b)) (plus (times q a1) (times q b))
                  (c-times-dist-right q a1 b))
                (sym Nat (plus (plus q (times q a1)) (times q b)) (plus q (plus (times q a1) (times q b)))
                  (c-plus-assoc q (times q a1) (times q b)))

    def c-potential-step : evidence
        Π (+ p : Nat) → Π (+ q : Nat) → Π (+ pot0 : Nat) → Π (+ pot1 : Nat) →
        Π (+ rlo : Nat) → Π (+ r : Nat) →
        Π (_ : Le (minus (plus p pot0) (times q rlo)) pot1) →
        Π (_ : Le rlo r) →
        Le (plus p pot0) (plus (times q r) pot1) :=
      λ (+ p : Nat) → λ (+ q : Nat) → λ (+ pot0 : Nat) → λ (+ pot1 : Nat) →
      λ (+ rlo : Nat) → λ (+ r : Nat) →
      λ (hpot : Le (minus (plus p pot0) (times q rlo)) pot1) →
      λ (hr : Le rlo r) →
        le-trans (plus p pot0) (plus (times q rlo) pot1) (plus (times q r) pot1)
          (c-minus-le-add (times q rlo) (plus p pot0) pot1 hpot)
          (plus-mono-left (times q rlo) (times q r) pot1 (c-times-mono-right q rlo r hr))

    def c-potential-combine : evidence
        Π (+ p : Nat) → Π (+ q : Nat) → Π (+ m : Nat) →
        Π (+ pot0 : Nat) → Π (+ pot1 : Nat) → Π (+ potN : Nat) →
        Π (+ r0 : Nat) → Π (+ rM : Nat) →
        Π (_ : Le (plus p pot0) (plus (times q r0) pot1)) →
        Π (_ : Le (plus (times p m) pot1) (plus (times q rM) potN)) →
        Le (plus (times p (suc m)) pot0) (plus (times q (plus r0 rM)) potN) :=
      λ (+ p : Nat) → λ (+ q : Nat) → λ (+ m : Nat) →
      λ (+ pot0 : Nat) → λ (+ pot1 : Nat) → λ (+ potN : Nat) →
      λ (+ r0 : Nat) → λ (+ rM : Nat) →
      λ (h0 : Le (plus p pot0) (plus (times q r0) pot1)) →
      λ (hm : Le (plus (times p m) pot1) (plus (times q rM) potN)) →
        rewrite (sym Nat (plus (times p m) (plus p pot0)) (plus (plus p (times p m)) pot0)
                   (c-eq-trans Nat (plus (times p m) (plus p pot0)) (plus (plus (times p m) p) pot0) (plus (plus p (times p m)) pot0)
                     (sym Nat (plus (plus (times p m) p) pot0) (plus (times p m) (plus p pot0)) (c-plus-assoc (times p m) p pot0))
                     (cong Nat Nat (λ (z : Nat) → plus z pot0) (plus (times p m) p) (plus p (times p m)) (c-plus-comm (times p m) p))))
          motive (λ z → Le z (plus (times q (plus r0 rM)) potN)) in
        rewrite (sym Nat (plus (times q r0) (plus (times q rM) potN)) (plus (times q (plus r0 rM)) potN)
                   (c-eq-trans Nat (plus (times q r0) (plus (times q rM) potN)) (plus (plus (times q r0) (times q rM)) potN) (plus (times q (plus r0 rM)) potN)
                     (sym Nat (plus (plus (times q r0) (times q rM)) potN) (plus (times q r0) (plus (times q rM) potN)) (c-plus-assoc (times q r0) (times q rM) potN))
                     (cong Nat Nat (λ (z : Nat) → plus z potN) (plus (times q r0) (times q rM)) (times q (plus r0 rM))
                       (sym Nat (times q (plus r0 rM)) (plus (times q r0) (times q rM)) (c-times-dist-right q r0 rM)))))
          motive (λ z → Le (plus (times p m) (plus p pot0)) z) in
        le-trans (plus (times p m) (plus p pot0)) (plus (times p m) (plus (times q r0) pot1)) (plus (times q r0) (plus (times q rM) potN))
          (plus-mono-right (plus p pot0) (plus (times q r0) pot1) (times p m) h0)
          (rewrite (c-plus-mid-swap (times p m) (times q r0) pot1)
             motive (λ z → Le z (plus (times q r0) (plus (times q rM) potN))) in
           plus-mono-right (plus (times p m) pot1) (plus (times q rM) potN) (times q r0) hm)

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

    def policy-period : run Nat := #{period}

    def next-phase : run Π (+ phi : Nat) → Nat :=
      λ (+ phi : Nat) →
        match (compare (suc phi) policy-period) motive (λ _ → Nat)
          | lt => suc phi
          | eq => 0
          | gt => 0

    def next-phase-lt-period : evidence Π (+ phi : Nat) → Le (suc (next-phase phi)) policy-period :=
      λ (+ phi : Nat) →
        (match (compare (suc phi) policy-period) motive (λ (o : Ordering) →
           Π (_ : CompareAt (suc phi) policy-period o) →
           Le (suc (match o motive (λ _ → Nat) | lt => suc phi | eq => 0 | gt => 0)) policy-period)
          | lt => λ (hlt : Le (suc (suc phi)) policy-period) → hlt
          | eq => λ (_ : {suc phi ≡ policy-period : Nat}) → tt
          | gt => λ (_ : Le (suc policy-period) (suc phi)) → tt) (compare-sound (suc phi) policy-period)

    def c-phase-shift : run Π (+ phi : Nat) → Π (+ off : Nat) → Π (+ per : Nat) → Nat :=
      λ (+ phi : Nat) → λ (+ off : Nat) → λ (+ per : Nat) →
        c-with-nat Nat (plus phi off) (λ (+ sm : Nat) →
          match (compare sm per) motive (λ _ → Nat)
            | lt => sm
            | eq => minus sm per
            | gt => minus sm per)
    """
    |> String.trim_trailing()
  end

  # ---------------------------------------------------------------------------
  # 2. General Features (Linear + Periodic Oscillator), PolicyProg, Policy
  # ---------------------------------------------------------------------------

  defp feature_policy_section(host, policy_prog, _period) do
    policy_defs = build_policy_defs(host.action_spec, policy_prog)

    """
    -- ---------------------------------------------------------------------------
    -- 2. General Linear & Periodic Oscillator Features, PolicyProg, and Policy
    -- ---------------------------------------------------------------------------

    data Feature : Type where
      linFeat : Π (+ ps : NList) → Π (+ ns : NList) → Π (+ cl : Nat) → Π (+ cr : Nat) → Feature
      oscFeat : Π (+ off : Nat) → Π (+ wid : Nat) → Π (+ per : Nat) → Feature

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

    def eval-feature : run Π (+ f : Feature) → Π (+ phi : Nat) → Π (+ s : State) → Bool :=
      λ (+ f : Feature) → λ (+ phi : Nat) → λ (+ s : State) →
        match f motive (λ _ → Bool)
          | linFeat ps ns cl cr =>
              c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr)
          | oscFeat off wid per =>
              c-lt-nat (c-phase-shift phi off per) wid

    data PredProg : Type where
      feat   : Π (+ f : Feature) → PredProg
      andp   : Π (+ q : PredProg) → Π (+ r : PredProg) → PredProg
      orp    : Π (+ q : PredProg) → Π (+ r : PredProg) → PredProg
      notp   : Π (+ q : PredProg) → PredProg
      truep  : PredProg
      falsep : PredProg

    def eval : run Π (p : PredProg) → Π (+ phi : Nat) → Π (+ s : State) → Bool :=
      λ (p : PredProg) → λ (+ phi : Nat) → λ (+ s : State) →
        match p motive (λ _ → Bool)
          | feat f => eval-feature f phi s
          | andp q r => and (eval q phi s) (eval r phi s)
          | orp q r => or (eval q phi s) (eval r phi s)
          | notp q => not (eval q phi s)
          | truep => true
          | falsep => false

    #{build_policy_prog_defs(host.action_spec)}

    #{policy_defs}
    """
    |> String.trim_trailing()
  end

  defp policy_prog_types(%{kind: :factored, axes: axes}) do
    axes |> Enum.map(& &1.type) |> Enum.uniq()
  end

  defp policy_prog_types(_), do: ["Action"]

  defp pp_names("Action") do
    %{
      type: "PolicyProg",
      paction: "paction",
      pbranch: "pbranch",
      eval: "eval-policy",
      bl_check: "policy-bl-check",
      bl_sound: "c-policy-bl-check-sound",
      branch_wit: "c-policy-check-branch-witness"
    }
  end

  defp pp_names(ty) do
    %{
      type: "PolicyProg#{ty}",
      paction: "paction#{ty}",
      pbranch: "pbranch#{ty}",
      eval: "eval-policy-#{ty}",
      bl_check: "policy-bl-check-#{ty}",
      bl_sound: "c-policy-bl-check-sound-#{ty}",
      branch_wit: "c-policy-check-branch-witness-#{ty}"
    }
  end

  defp build_policy_prog_defs(action_spec) do
    action_spec
    |> policy_prog_types()
    |> Enum.map_join("\n\n", fn ty ->
      n = pp_names(ty)

      """
      data #{n.type} : Type where
        #{n.paction} : Π (+ a : #{ty}) → #{n.type}
        #{n.pbranch} : Π (+ p : PredProg) → Π (+ tb : #{n.type}) → Π (+ fb : #{n.type}) → #{n.type}

      def #{n.eval} : run Π (+ pp : #{n.type}) → Π (+ phi : Nat) → Π (+ s : State) → #{ty} :=
        λ (+ pp : #{n.type}) → λ (+ phi : Nat) → λ (+ s : State) →
          match pp motive (λ _ → #{ty})
            | #{n.paction} a => a
            | #{n.pbranch} p tb fb =>
                (match (eval p phi s) motive (λ _ → #{ty})
                  | true => #{n.eval} tb phi s
                  | false => #{n.eval} fb phi s)
      """
      |> String.trim_trailing()
    end)
  end

  defp build_policy_defs(
         %{kind: :factored, ctor: ctor, axes: axes},
         {:factored, ctor, axis_progs, _p}
       ) do
    axis_defs =
      axes
      |> Enum.zip(axis_progs)
      |> Enum.with_index()
      |> Enum.map_join("\n\n", fn {{%{type: ty}, prog}, idx} ->
        n = pp_names(ty)

        """
        def axis-prog-#{idx} : run #{n.type} :=
          #{render_poly_policy_prog(prog, ty)}
        """
        |> String.trim_trailing()
      end)

    axis_calls =
      axes
      |> Enum.with_index()
      |> Enum.map_join(" ", fn {%{type: ty}, idx} ->
        n = pp_names(ty)
        "(#{n.eval} axis-prog-#{idx} phi s)"
      end)

    """
    #{axis_defs}

    def policy-at : run Π (+ phi : Nat) → Π (+ s : State) → Action :=
      λ (+ phi : Nat) → λ (+ s : State) →
        #{ctor} #{axis_calls}

    def policy : run Π (+ s : State) → Action :=
      λ (+ s : State) → policy-at 0 s
    """
    |> String.trim_trailing()
  end

  defp build_policy_defs(_action_spec, pol) do
    inner =
      case pol do
        {:periodic, p, _} -> p
        other -> other
      end

    """
    def policy-prog : run PolicyProg :=
      #{render_poly_policy_prog(inner, "Action")}

    def policy-at : run Π (+ phi : Nat) → Π (+ s : State) → Action :=
      λ (+ phi : Nat) → λ (+ s : State) → eval-policy policy-prog phi s

    def policy : run Π (+ s : State) → Action :=
      λ (+ s : State) → policy-at 0 s
    """
    |> String.trim_trailing()
  end

  defp render_poly_policy_prog({:action, act}, ty) do
    n = pp_names(ty)
    "(#{n.paction} #{act})"
  end

  defp render_poly_policy_prog({:branch, pred, tb, fb}, ty) do
    n = pp_names(ty)

    "(#{n.pbranch} #{Book.render_pred(pred)} #{render_poly_policy_prog(tb, ty)} #{render_poly_policy_prog(fb, ty)})"
  end

  # ---------------------------------------------------------------------------
  # 3. Sound Linear + Phase Box Tightening for Arbitrary PredProgs
  # ---------------------------------------------------------------------------

  defp tightening_section do
    """
    -- ---------------------------------------------------------------------------
    -- 3. Sound Box Tightening for Linear and Periodic Oscillator PredProgs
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

    def tighten-feat : evidence Π (+ f : Feature) → Π (+ phi : Nat) → Π (+ bit : Bool) → Π (+ b : Box) → BoxList :=
      λ (+ f : Feature) → λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) →
        match f motive (λ _ → BoxList)
          | linFeat ps ns cl cr =>
              (match bit motive (λ _ → BoxList)
                | true => tighten-le-box ps (suc cl) ns cr b
                | false => tighten-le-box ns cr ps cl b)
          | oscFeat off wid per =>
              (match (c-bool-eq (c-lt-nat (c-phase-shift phi off per) wid) bit) motive (λ _ → BoxList)
                | true => blcons b blnil
                | false => blnil)

    def c-tighten-feat-sound : evidence
        Π (+ f : Feature) → Π (+ phi : Nat) → Π (+ bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
        Π (_ : InBox b s) → Π (_ : {eval-feature f phi s ≡ bit : Bool}) →
        InBoxList (tighten-feat f phi bit b) s :=
      λ (+ f : Feature) →
        match f motive (λ (ft : Feature) → Π (+ phi : Nat) → Π (+ bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
          Π (_ : InBox b s) → Π (_ : {eval-feature ft phi s ≡ bit : Bool}) →
          InBoxList (tighten-feat ft phi bit b) s)
          | linFeat ps ns cl cr => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) →
              λ (hb : InBox b s) →
                (match bit motive (λ (bt : Bool) →
                  Π (_ : {c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ≡ bt : Bool}) →
                  InBoxList (tighten-feat (linFeat ps ns cl cr) phi bt b) s)
                  | true => λ (ht : {c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ≡ true : Bool}) →
                      c-tighten-le-box-sound ps (suc cl) ns cr b s hb
                        (rewrite (plus_suc (eval-lin ps 0 s) cl)
                           motive (λ z → Le z (plus (eval-lin ns 0 s) cr)) in
                         c-lt-true (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ht)
                  | false => λ (hf : {c-lt-nat (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) ≡ false : Bool}) →
                      c-tighten-le-box-sound ns cr ps cl b s hb
                        (c-lt-false (plus (eval-lin ps 0 s) cl) (plus (eval-lin ns 0 s) cr) hf))
          | oscFeat off wid per => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) →
              λ (hb : InBox b s) →
              λ (he : {c-lt-nat (c-phase-shift phi off per) wid ≡ bit : Bool}) →
                rewrite he motive (λ z →
                  InBoxList (match (c-bool-eq z bit) motive (λ _ → BoxList) | true => blcons b blnil | false => blnil) s) in
                (match bit motive (λ (bt : Bool) →
                   InBoxList (match (c-bool-eq bt bt) motive (λ _ → BoxList) | true => blcons b blnil | false => blnil) s)
                  | true => cinl hb
                  | false => cinl hb)

    def tighten-pred : evidence Π (+ p : PredProg) → Π (+ phi : Nat) → Π (+ bit : Bool) → Π (+ b : Box) → BoxList :=
      λ (+ p : PredProg) → λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) →
        match p motive (λ _ → BoxList)
          | feat f => tighten-feat f phi bit b
          | andp q r =>
              (match bit motive (λ _ → BoxList)
                | true => bl-bind (λ (+ bx : Box) → tighten-pred r phi true bx) (tighten-pred q phi true b)
                | false => bl-append (tighten-pred q phi false b) (tighten-pred r phi false b))
          | orp q r =>
              (match bit motive (λ _ → BoxList)
                | true => bl-append (tighten-pred q phi true b) (tighten-pred r phi true b)
                | false => bl-bind (λ (+ bx : Box) → tighten-pred r phi false bx) (tighten-pred q phi false b))
          | notp q => tighten-pred q phi (not bit) b
          | truep => (match bit motive (λ _ → BoxList) | true => blcons b blnil | false => blnil)
          | falsep => (match bit motive (λ _ → BoxList) | true => blnil | false => blcons b blnil)

    def c-tighten-pred-sound : evidence
        Π (+ p : PredProg) → Π (+ phi : Nat) → Π (+ bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
        Π (_ : InBox b s) → Π (_ : {eval p phi s ≡ bit : Bool}) →
        InBoxList (tighten-pred p phi bit b) s :=
      λ (+ p : PredProg) →
        match p motive (λ (pp : PredProg) → Π (+ phi : Nat) → Π (+ bit : Bool) → Π (+ b : Box) → Π (+ s : State) →
          Π (_ : InBox b s) → Π (_ : {eval pp phi s ≡ bit : Bool}) →
          InBoxList (tighten-pred pp phi bit b) s)
          | feat f => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) →
                      λ (hb : InBox b s) → λ (he : {eval-feature f phi s ≡ bit : Bool}) →
              c-tighten-feat-sound f phi bit b s hb he
          | andp q r => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) →
                Π (_ : {and (eval q phi s) (eval r phi s) ≡ bt : Bool}) →
                InBoxList (tighten-pred (andp q r) phi bt b) s)
                | true => λ (he : {and (eval q phi s) (eval r phi s) ≡ true : Bool}) →
                    let (hq, hr) = c-andb-split (eval q phi s) (eval r phi s) he in
                    c-in-bl-bind (λ (+ bx : Box) → tighten-pred r phi true bx) (tighten-pred q phi true b) s
                      (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound r phi true bx s hbx hr)
                      (c-tighten-pred-sound q phi true b s hb hq)
                | false => λ (he : {and (eval q phi s) (eval r phi s) ≡ false : Bool}) →
                    (match (eval q phi s) motive (λ (bq : Bool) →
                       Π (_ : {eval q phi s ≡ bq : Bool}) →
                       Π (_ : {and bq (eval r phi s) ≡ false : Bool}) →
                       InBoxList (bl-append (tighten-pred q phi false b) (tighten-pred r phi false b)) s)
                      | true => λ (_ : {eval q phi s ≡ true : Bool}) → λ (hr : {eval r phi s ≡ false : Bool}) →
                          c-in-bl-append-r (tighten-pred q phi false b) (tighten-pred r phi false b) s
                            (c-tighten-pred-sound r phi false b s hb hr)
                      | false => λ (hq : {eval q phi s ≡ false : Bool}) → λ (_ : {false ≡ false : Bool}) →
                          c-in-bl-append-l (tighten-pred q phi false b) (tighten-pred r phi false b) s
                            (c-tighten-pred-sound q phi false b s hb hq)) refl he)
          | orp q r => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) →
                Π (_ : {or (eval q phi s) (eval r phi s) ≡ bt : Bool}) →
                InBoxList (tighten-pred (orp q r) phi bt b) s)
                | true => λ (he : {or (eval q phi s) (eval r phi s) ≡ true : Bool}) →
                    (match (eval q phi s) motive (λ (bq : Bool) →
                       Π (_ : {eval q phi s ≡ bq : Bool}) →
                       Π (_ : {or bq (eval r phi s) ≡ true : Bool}) →
                       InBoxList (bl-append (tighten-pred q phi true b) (tighten-pred r phi true b)) s)
                      | true => λ (hq : {eval q phi s ≡ true : Bool}) → λ (_ : {true ≡ true : Bool}) →
                          c-in-bl-append-l (tighten-pred q phi true b) (tighten-pred r phi true b) s
                            (c-tighten-pred-sound q phi true b s hb hq)
                      | false => λ (_ : {eval q phi s ≡ false : Bool}) → λ (hr : {eval r phi s ≡ true : Bool}) →
                          c-in-bl-append-r (tighten-pred q phi true b) (tighten-pred r phi true b) s
                            (c-tighten-pred-sound r phi true b s hb hr)) refl he
                | false => λ (he : {or (eval q phi s) (eval r phi s) ≡ false : Bool}) →
                    (match (eval q phi s) motive (λ (bq : Bool) →
                       Π (_ : {eval q phi s ≡ bq : Bool}) →
                       Π (_ : {or bq (eval r phi s) ≡ false : Bool}) →
                       InBoxList (bl-bind (λ (+ bx : Box) → tighten-pred r phi false bx) (tighten-pred q phi false b)) s)
                      | true => λ (_ : {eval q phi s ≡ true : Bool}) → λ (ht : {true ≡ false : Bool}) →
                          matchEmpty (c-neq-ft (sym Bool true false ht)) motive (λ _ →
                            InBoxList (bl-bind (λ (+ bx : Box) → tighten-pred r phi false bx) (tighten-pred q phi false b)) s)
                      | false => λ (hq : {eval q phi s ≡ false : Bool}) → λ (hr : {eval r phi s ≡ false : Bool}) →
                          c-in-bl-bind (λ (+ bx : Box) → tighten-pred r phi false bx) (tighten-pred q phi false b) s
                            (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound r phi false bx s hbx hr)
                            (c-tighten-pred-sound q phi false b s hb hq)) refl he)
          | notp q => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) →
                Π (_ : {not (eval q phi s) ≡ bt : Bool}) →
                InBoxList (tighten-pred q phi (not bt) b) s)
                | true => λ (he : {not (eval q phi s) ≡ true : Bool}) →
                    c-tighten-pred-sound q phi false b s hb
                      ((match (eval q phi s) motive (λ (bq : Bool) →
                         Π (_ : {not bq ≡ true : Bool}) → {bq ≡ false : Bool})
                        | true => λ (hf : {false ≡ true : Bool}) → matchEmpty (c-neq-ft hf) motive (λ _ → {true ≡ false : Bool})
                        | false => λ (_ : {true ≡ true : Bool}) → refl) he)
                | false => λ (he : {not (eval q phi s) ≡ false : Bool}) →
                    c-tighten-pred-sound q phi true b s hb
                      ((match (eval q phi s) motive (λ (bq : Bool) →
                         Π (_ : {not bq ≡ false : Bool}) → {bq ≡ true : Bool})
                        | true => λ (_ : {false ≡ false : Bool}) → refl
                        | false => λ (ht : {true ≡ false : Bool}) →
                            matchEmpty (c-neq-ft (sym Bool true false ht)) motive (λ _ → {false ≡ true : Bool})) he))
          | truep => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) →
                Π (_ : {true ≡ bt : Bool}) →
                InBoxList (match bt motive (λ _ → BoxList) | true => blcons b blnil | false => blnil) s)
                | true => λ (_ : {true ≡ true : Bool}) → cinl hb
                | false => λ (ht : {true ≡ false : Bool}) → c-neq-ft (sym Bool true false ht))
          | falsep => λ (+ phi : Nat) → λ (+ bit : Bool) → λ (+ b : Box) → λ (+ s : State) → λ (hb : InBox b s) →
              (match bit motive (λ (bt : Bool) →
                Π (_ : {false ≡ bt : Bool}) →
                InBoxList (match bt motive (λ _ → BoxList) | true => blnil | false => blcons b blnil) s)
                | true => λ (hf : {false ≡ true : Bool}) → c-neq-ft hf
                | false => λ (_ : {false ≡ false : Bool}) → cinl hb)
    """
    |> String.trim_trailing()
  end

  # ---------------------------------------------------------------------------
  # 4. Potential-Carrying Per-Phase CEGAR KD-Tree Invariant
  # ---------------------------------------------------------------------------

  defp tree_section(host, policy_prog, cegar, period) do
    inv_tree_defs =
      Enum.map_join(0..(period - 1), "\n\n", fn phi ->
        tree = Map.fetch!(cegar.trees, phi)

        """
        def inv-tree-#{phi} : evidence CellTree :=
          #{render_pot_tree(tree)}
        """
        |> String.trim_trailing()
      end)

    inv_tree_at_body =
      render_nat_dispatch("phi", period, "CellTree", fn k -> "inv-tree-#{k}" end, "cfail")

    {all_leaf_defs, valid_defs, pot_max_defs} =
      Enum.reduce(0..(period - 1), {[], [], []}, fn phi, {ld_acc, vd_acc, pm_acc} ->
        nxt_phi = rem(phi + 1, period)
        tree = Map.fetch!(cegar.trees, phi)

        {leaf_defs, tuple_str} =
          build_phase_leaf_proofs(host, policy_prog, cegar, phi, nxt_phi, tree)

        valid_def =
          """
          def cegar-tree-valid-#{phi} : evidence TreeValid #{phi} inv-tree-#{phi} inv-tree-#{nxt_phi} :=
            #{tuple_str}
          """
          |> String.trim_trailing()

        pm_def =
          """
          def cegar-pot-le-max-#{phi} : evidence {tree-pot-le-max-bool inv-tree-#{phi} cert-phi-max ≡ true : Bool} := refl
          """
          |> String.trim_trailing()

        {ld_acc ++ leaf_defs, vd_acc ++ [valid_def], pm_acc ++ [pm_def]}
      end)

    step_bl_def = build_step_bl_progress_defs(host.has_step_box_moves, host.mode)
    pol_bl_check_defs = build_policy_bl_check_defs(host.action_spec)
    pol_at_check_defs = build_policy_at_check_defs(host.action_spec)

    """
    -- ---------------------------------------------------------------------------
    -- 4. Per-Phase Potential-Carrying CEGAR KD-Tree Invariant
    -- ---------------------------------------------------------------------------

    def cert-rate-num : run Nat := #{cegar.cert_rate_num}
    def cert-rate-den : run Nat := #{cegar.cert_rate_den}
    def cert-phi-max  : run Nat := #{cegar.phi_max}

    data CellTree : Type where
      cleaf  : Π (+ b : Box) → Π (+ pot : Nat) → CellTree
      csplit : Π (+ dim : Nat) → Π (+ cut : Nat) → Π (+ left : CellTree) → Π (+ right : CellTree) → CellTree
      cfail  : CellTree

    def InTree : spec Π (t : CellTree) → Π (+ s : State) → Type :=
      λ (t : CellTree) → λ (+ s : State) →
        match t motive (λ _ → Type)
          | cleaf b _ => InBox b s
          | csplit dim cut left right =>
              (match (compare (get-dim s dim) cut) motive (λ _ → Type)
                | lt => InTree left s
                | eq => InTree right s
                | gt => InTree right s)
          | cfail => Empty

    def tree-pot : evidence Π (t : CellTree) → Π (+ s : State) → Nat :=
      λ (t : CellTree) → λ (+ s : State) →
        match t motive (λ _ → Nat)
          | cleaf _ pot => pot
          | csplit dim cut left right =>
              (match (compare (get-dim s dim) cut) motive (λ _ → Nat)
                | lt => tree-pot left s
                | eq => tree-pot right s
                | gt => tree-pot right s)
          | cfail => 0

    def tree-pot-le-max-bool : evidence Π (t : CellTree) → Π (+ ub : Nat) → Bool :=
      λ (t : CellTree) → λ (+ ub : Nat) →
        match t motive (λ _ → Bool)
          | cleaf _ pot => c-le-nat pot ub
          | csplit _ _ left right => and (tree-pot-le-max-bool left ub) (tree-pot-le-max-bool right ub)
          | cfail => true

    def c-tree-pot-le-sound : evidence
        Π (t : CellTree) → Π (+ ub : Nat) → Π (+ s : State) →
        Π (_ : InTree t s) → Π (_ : {tree-pot-le-max-bool t ub ≡ true : Bool}) →
        Le (tree-pot t s) ub :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ ub : Nat) → Π (+ s : State) →
          Π (_ : InTree tr s) → Π (_ : {tree-pot-le-max-bool tr ub ≡ true : Bool}) →
          Le (tree-pot tr s) ub)
          | cleaf b pot => λ (+ ub : Nat) → λ (+ s : State) → λ (_ : InBox b s) →
                           λ (h : {c-le-nat pot ub ≡ true : Bool}) → c-le-true pot ub h
          | csplit dim cut left right => λ (+ ub : Nat) → λ (+ s : State) →
              λ (ht : InTree (csplit dim cut left right) s) →
              λ (hb : {and (tree-pot-le-max-bool left ub) (tree-pot-le-max-bool right ub) ≡ true : Bool}) →
                let (hL, hR) = c-andb-split (tree-pot-le-max-bool left ub) (tree-pot-le-max-bool right ub) hb in
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   Le (match o motive (λ _ → Nat) | lt => tree-pot left s | eq => tree-pot right s | gt => tree-pot right s) ub)
                  | lt => λ (hl : InTree left s) → c-tree-pot-le-sound left ub s hl hL
                  | eq => λ (hr : InTree right s) → c-tree-pot-le-sound right ub s hr hR
                  | gt => λ (hr : InTree right s) → c-tree-pot-le-sound right ub s hr hR) ht
          | cfail => λ (+ ub : Nat) → λ (+ s : State) → λ (h : Empty) → λ (_ : {true ≡ true : Bool}) →
              matchEmpty h motive (λ _ → Le 0 ub)

    def box-has-dim : evidence Π (k : Nat) → Π (b : Box) → Bool :=
      λ (k : Nat) → λ (b : Box) →
        match b motive (λ _ → Bool)
          | bnil => false
          | bcons _ _ rest =>
              (match k motive (λ _ → Bool)
                | 0 => true
                | suc k1 => box-has-dim k1 rest)

    def box-get-lo : evidence Π (k : Nat) → Π (b : Box) → Nat :=
      λ (k : Nat) → λ (b : Box) →
        match b motive (λ _ → Nat)
          | bnil => 0
          | bcons lo _ rest =>
              (match k motive (λ _ → Nat)
                | 0 => lo
                | suc k1 => box-get-lo k1 rest)

    def box-get-hi : evidence Π (k : Nat) → Π (b : Box) → Nat :=
      λ (k : Nat) → λ (b : Box) →
        match b motive (λ _ → Nat)
          | bnil => 0
          | bcons _ hi rest =>
              (match k motive (λ _ → Nat)
                | 0 => hi
                | suc k1 => box-get-hi k1 rest)

    def box-set-hi : evidence Π (k : Nat) → Π (+ nh : Nat) → Π (b : Box) → Box :=
      λ (k : Nat) → λ (+ nh : Nat) → λ (b : Box) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo hi rest =>
              (match k motive (λ _ → Box)
                | 0 => bcons lo nh rest
                | suc k1 => bcons lo hi (box-set-hi k1 nh rest))

    def box-set-lo : evidence Π (k : Nat) → Π (+ nl : Nat) → Π (b : Box) → Box :=
      λ (k : Nat) → λ (+ nl : Nat) → λ (b : Box) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo hi rest =>
              (match k motive (λ _ → Box)
                | 0 => bcons nl hi rest
                | suc k1 => bcons lo hi (box-set-lo k1 nl rest))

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

    def box-phi-ge-bool : evidence Π (+ b : Box) → Π (t : CellTree) → Π (+ req : Nat) → Bool :=
      λ (+ b : Box) → λ (t : CellTree) → λ (+ req : Nat) →
        match t motive (λ _ → Bool)
          | cleaf c pot => and (box-sub-bool b c) (c-le-nat req pot)
          | csplit dim cut left right =>
              (match (box-has-dim dim b) motive (λ _ → Bool)
                | true =>
                    (match (c-lt-nat (box-get-hi dim b) cut) motive (λ _ → Bool)
                      | true => box-phi-ge-bool b left req
                      | false =>
                          (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                            | true => box-phi-ge-bool b right req
                            | false =>
                                and (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                    (box-phi-ge-bool (box-set-lo dim cut b) right req)))
                | false => false)
          | cfail => false

    def c-box-phi-ge-sound : evidence
        Π (t : CellTree) → Π (+ b : Box) → Π (+ req : Nat) → Π (+ s : State) →
        Π (_ : InBox b s) → Π (_ : {box-phi-ge-bool b t req ≡ true : Bool}) →
        InTree t s × Le req (tree-pot t s) :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ b : Box) → Π (+ req : Nat) → Π (+ s : State) →
          Π (_ : InBox b s) → Π (_ : {box-phi-ge-bool b tr req ≡ true : Bool}) →
          InTree tr s × Le req (tree-pot tr s))
          | cleaf c pot => λ (+ b : Box) → λ (+ req : Nat) → λ (+ s : State) →
              λ (hb : InBox b s) →
              λ (hcov : {and (box-sub-bool b c) (c-le-nat req pot) ≡ true : Bool}) →
                let (hsub, hpot) = c-andb-split (box-sub-bool b c) (c-le-nat req pot) hcov in
                (c-box-sub-at-sound c b 0 s hb hsub, c-le-true req pot hpot)
          | csplit dim cut left right => λ (+ b : Box) → λ (+ req : Nat) → λ (+ s : State) →
              λ (hb : InBox b s) →
              λ (hcov : {box-phi-ge-bool b (csplit dim cut left right) req ≡ true : Bool}) →
                (match (box-has-dim dim b) motive (λ (hd : Bool) →
                   Π (_ : {box-has-dim dim b ≡ hd : Bool}) →
                   Π (_ : {(match hd motive (λ _ → Bool)
                             | true =>
                                 (match (c-lt-nat (box-get-hi dim b) cut) motive (λ _ → Bool)
                                   | true => box-phi-ge-bool b left req
                                   | false =>
                                       (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                         | true => box-phi-ge-bool b right req
                                         | false =>
                                             and (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                                 (box-phi-ge-bool (box-set-lo dim cut b) right req)))
                             | false => false) ≡ true : Bool}) →
                   InTree (csplit dim cut left right) s × Le req (tree-pot (csplit dim cut left right) s))
                  | true => λ (hdim : {box-has-dim dim b ≡ true : Bool}) →
                            λ (hcov1 : {(match (c-lt-nat (box-get-hi dim b) cut) motive (λ _ → Bool)
                                          | true => box-phi-ge-bool b left req
                                          | false =>
                                              (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                                | true => box-phi-ge-bool b right req
                                                | false =>
                                                    and (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                                        (box-phi-ge-bool (box-set-lo dim cut b) right req))) ≡ true : Bool}) →
                      let (hb1, hb2) = c-in-box-at-copy b 0 s hb in
                      let (huLo, huHi) = c-in-box-at-get b 0 dim s hdim hb1 in
                      (match (c-lt-nat (box-get-hi dim b) cut) motive (λ (fLt : Bool) →
                         Π (_ : {c-lt-nat (box-get-hi dim b) cut ≡ fLt : Bool}) →
                         Π (_ : {(match fLt motive (λ _ → Bool)
                                   | true => box-phi-ge-bool b left req
                                   | false =>
                                       (match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                         | true => box-phi-ge-bool b right req
                                         | false =>
                                             and (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                                 (box-phi-ge-bool (box-set-lo dim cut b) right req))) ≡ true : Bool}) →
                         InTree (csplit dim cut left right) s × Le req (tree-pot (csplit dim cut left right) s))
                        | true => λ (hhiLt : {c-lt-nat (box-get-hi dim b) cut ≡ true : Bool}) →
                                  λ (hcL : {box-phi-ge-bool b left req ≡ true : Bool}) →
                            (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                               Π (_ : CompareAt (get-dim s dim) cut o) →
                               (match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) ×
                               Le req (match o motive (λ _ → Nat) | lt => tree-pot left s | eq => tree-pot right s | gt => tree-pot right s))
                              | lt => λ (_ : Le (suc (get-dim s dim)) cut) → c-box-phi-ge-sound left b req s hb2 hcL
                              | eq => λ (heq : {get-dim s dim ≡ cut : Nat}) →
                                  matchEmpty (c-le-not-gt cut cut (le-refl cut)
                                               (rewrite (sym Nat (get-dim s dim) cut heq) motive (λ z → Le (suc z) cut) in
                                                le-trans (suc (get-dim s dim)) (suc (box-get-hi dim b)) cut huHi
                                                  (c-lt-true (box-get-hi dim b) cut hhiLt)))
                                    motive (λ _ → InTree right s × Le req (tree-pot right s))
                              | gt => λ (hgt : Le (suc cut) (get-dim s dim)) →
                                  matchEmpty (c-le-not-gt cut (get-dim s dim)
                                               (le-trans cut (suc cut) (get-dim s dim) (c-le-suc-step cut) hgt)
                                               (le-trans (suc (get-dim s dim)) (suc (box-get-hi dim b)) cut huHi
                                                 (c-lt-true (box-get-hi dim b) cut hhiLt)))
                                    motive (λ _ → InTree right s × Le req (tree-pot right s))) (compare-sound (get-dim s dim) cut)
                        | false => λ (_ : {c-lt-nat (box-get-hi dim b) cut ≡ false : Bool}) →
                                   λ (hcov2 : {(match (c-le-nat cut (box-get-lo dim b)) motive (λ _ → Bool)
                                                 | true => box-phi-ge-bool b right req
                                                 | false =>
                                                     and (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                                         (box-phi-ge-bool (box-set-lo dim cut b) right req)) ≡ true : Bool}) →
                            (match (c-le-nat cut (box-get-lo dim b)) motive (λ (fLe : Bool) →
                               Π (_ : {c-le-nat cut (box-get-lo dim b) ≡ fLe : Bool}) →
                               Π (_ : {(match fLe motive (λ _ → Bool)
                                         | true => box-phi-ge-bool b right req
                                         | false =>
                                             and (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                                 (box-phi-ge-bool (box-set-lo dim cut b) right req)) ≡ true : Bool}) →
                               InTree (csplit dim cut left right) s × Le req (tree-pot (csplit dim cut left right) s))
                              | true => λ (hloGe : {c-le-nat cut (box-get-lo dim b) ≡ true : Bool}) →
                                        λ (hcR : {box-phi-ge-bool b right req ≡ true : Bool}) →
                                  (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                                     Π (_ : CompareAt (get-dim s dim) cut o) →
                                     (match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) ×
                                     Le req (match o motive (λ _ → Nat) | lt => tree-pot left s | eq => tree-pot right s | gt => tree-pot right s))
                                    | lt => λ (hlt : Le (suc (get-dim s dim)) cut) →
                                        matchEmpty (c-le-not-gt cut (get-dim s dim)
                                                     (le-trans cut (box-get-lo dim b) (get-dim s dim)
                                                       (c-le-true cut (box-get-lo dim b) hloGe) huLo) hlt)
                                          motive (λ _ → InTree left s × Le req (tree-pot left s))
                                    | eq => λ (_ : {get-dim s dim ≡ cut : Nat}) → c-box-phi-ge-sound right b req s hb2 hcR
                                    | gt => λ (_ : Le (suc cut) (get-dim s dim)) → c-box-phi-ge-sound right b req s hb2 hcR)
                                    (compare-sound (get-dim s dim) cut)
                              | false => λ (_ : {c-le-nat cut (box-get-lo dim b) ≡ false : Bool}) →
                                         λ (hboth : {and (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                                         (box-phi-ge-bool (box-set-lo dim cut b) right req) ≡ true : Bool}) →
                                  let (hcL, hcR) = c-andb-split
                                    (box-phi-ge-bool (box-set-hi dim (minus cut 1) b) left req)
                                    (box-phi-ge-bool (box-set-lo dim cut b) right req) hboth in
                                  (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                                     Π (_ : CompareAt (get-dim s dim) cut o) →
                                     (match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) ×
                                     Le req (match o motive (λ _ → Nat) | lt => tree-pot left s | eq => tree-pot right s | gt => tree-pot right s))
                                    | lt => λ (hlt : Le (suc (get-dim s dim)) cut) →
                                        c-box-phi-ge-sound left (box-set-hi dim (minus cut 1) b) req s
                                          (c-in-box-set-hi b 0 dim (minus cut 1) s hb2 (c-le-suc-minus-one (get-dim s dim) cut hlt))
                                          hcL
                                    | eq => λ (heq : {get-dim s dim ≡ cut : Nat}) →
                                        c-box-phi-ge-sound right (box-set-lo dim cut b) req s
                                          (c-in-box-set-lo b 0 dim cut s hb2
                                            (rewrite (sym Nat (get-dim s dim) cut heq) motive (λ z → Le z (get-dim s dim)) in
                                             le-refl (get-dim s dim)))
                                          hcR
                                    | gt => λ (hgt : Le (suc cut) (get-dim s dim)) →
                                        c-box-phi-ge-sound right (box-set-lo dim cut b) req s
                                          (c-in-box-set-lo b 0 dim cut s hb2
                                            (le-trans cut (suc cut) (get-dim s dim) (c-le-suc-step cut) hgt))
                                          hcR) (compare-sound (get-dim s dim) cut)) refl hcov2) refl hcov1
                  | false => λ (_ : {box-has-dim dim b ≡ false : Bool}) → λ (hf : {false ≡ true : Bool}) →
                      matchEmpty (c-neq-ft hf) motive (λ _ →
                        InTree (csplit dim cut left right) s × Le req (tree-pot (csplit dim cut left right) s))) refl hcov
          | cfail => λ (+ b : Box) → λ (+ req : Nat) → λ (+ s : State) → λ (_ : InBox b s) →
                     λ (hf : {false ≡ true : Bool}) →
              matchEmpty (c-neq-ft hf) motive (λ _ → Empty × Le req 0)

    def c-in-tree-copy : evidence
        Π (t : CellTree) → Π (+ s : State) → Π (_ : InTree t s) → InTree t s × InTree t s :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ s : State) → Π (_ : InTree tr s) → InTree tr s × InTree tr s)
          | cleaf b _ => λ (+ s : State) → λ (hb : InBox b s) → c-in-box-at-copy b 0 s hb
          | csplit dim cut left right => λ (+ s : State) → λ (ht : InTree (csplit dim cut left right) s) →
              (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                 Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                 (match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) ×
                 (match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s))
                | lt => λ (hl : InTree left s) → c-in-tree-copy left s hl
                | eq => λ (hr : InTree right s) → c-in-tree-copy right s hr
                | gt => λ (hr : InTree right s) → c-in-tree-copy right s hr) ht
          | cfail => λ (+ s : State) → λ (h : Empty) → matchEmpty h motive (λ _ → Empty × Empty)

    #{step_bl_def}

    #{pol_bl_check_defs}

    #{pol_at_check_defs}

    def leaf-valid-bool : evidence Π (+ phi : Nat) → Π (+ b : Box) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Bool :=
      λ (+ phi : Nat) → λ (+ b : Box) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
        and (box-sub-bool b safe-box)
            (policy-at-bl-valid-bool phi pot (blcons b blnil) nxtRoot)

    def TreeValid : spec Π (+ phi : Nat) → Π (t : CellTree) → Π (nxtRoot : CellTree) → Type :=
      λ (+ phi : Nat) → λ (t : CellTree) → λ (nxtRoot : CellTree) →
        match t motive (λ _ → Type)
          | cleaf b pot => {leaf-valid-bool phi b pot nxtRoot ≡ true : Bool}
          | csplit _ _ left right => TreeValid phi left nxtRoot × TreeValid phi right nxtRoot
          | cfail => Unit

    def c-leaf-valid-witness : evidence
        Π (+ phi : Nat) → Π (+ b : Box) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) →
        Π (_ : {box-sub-bool b safe-box ≡ true : Bool}) →
        Π (_ : {policy-at-bl-valid-bool phi pot (blcons b blnil) nxtRoot ≡ true : Bool}) →
        {leaf-valid-bool phi b pot nxtRoot ≡ true : Bool} :=
      λ (+ phi : Nat) → λ (+ b : Box) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
      λ (hs : {box-sub-bool b safe-box ≡ true : Bool}) →
      λ (hp : {policy-at-bl-valid-bool phi pot (blcons b blnil) nxtRoot ≡ true : Bool}) →
        c-andb-intro (box-sub-bool b safe-box) (policy-at-bl-valid-bool phi pot (blcons b blnil) nxtRoot) hs hp

    #{inv_tree_defs}

    def inv-tree-at : evidence Π (+ phi : Nat) → CellTree :=
      λ (+ phi : Nat) →
    #{indent_lines(inv_tree_at_body, 4)}

    def cegar-init-covered : evidence {box-phi-ge-bool init-box inv-tree-0 0 ≡ true : Bool} := refl

    #{Enum.join(all_leaf_defs, "\n\n")}

    #{Enum.join(valid_defs, "\n\n")}

    #{Enum.join(pot_max_defs, "\n\n")}

    def c-tree-valid-safe : evidence
        Π (+ phi : Nat) → Π (t : CellTree) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InTree t s) → Π (_ : TreeValid phi t nxtRoot) →
        InBox safe-box s :=
      λ (+ phi : Nat) → λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
          Π (_ : InTree tr s) → Π (_ : TreeValid phi tr nxtRoot) → InBox safe-box s)
          | cleaf b pot => λ (+ nxtRoot : CellTree) → λ (+ s : State) → λ (hb : InBox b s) →
                       λ (hv : {leaf-valid-bool phi b pot nxtRoot ≡ true : Bool}) →
              let (hsub, _) = c-andb-split (box-sub-bool b safe-box)
                (policy-at-bl-valid-bool phi pot (blcons b blnil) nxtRoot) hv in
              c-box-sub-at-sound safe-box b 0 s hb hsub
          | csplit dim cut left right => λ (+ nxtRoot : CellTree) → λ (+ s : State) →
              λ (ht : InTree (csplit dim cut left right) s) →
              λ (hv : TreeValid phi left nxtRoot × TreeValid phi right nxtRoot) →
                let (hvL, hvR) = hv in
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   InBox safe-box s)
                  | lt => λ (hl : InTree left s) → c-tree-valid-safe phi left nxtRoot s hl hvL
                  | eq => λ (hr : InTree right s) → c-tree-valid-safe phi right nxtRoot s hr hvR
                  | gt => λ (hr : InTree right s) → c-tree-valid-safe phi right nxtRoot s hr hvR) ht
          | cfail => λ (+ nxtRoot : CellTree) → λ (+ s : State) → λ (h : Empty) → λ (_ : Unit) →
              matchEmpty h motive (λ _ → InBox safe-box s)

    def c-tree-valid-step-progress : evidence
        Π (+ phi : Nat) → Π (t : CellTree) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InTree t s) → Π (_ : TreeValid phi t nxtRoot) →
        InTree nxtRoot (fst (step s (policy-at phi s))) ×
        Le (plus cert-rate-num (tree-pot t s))
           (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                 (tree-pot nxtRoot (fst (step s (policy-at phi s))))) :=
      λ (+ phi : Nat) → λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
          Π (_ : InTree tr s) → Π (_ : TreeValid phi tr nxtRoot) →
          InTree nxtRoot (fst (step s (policy-at phi s))) ×
          Le (plus cert-rate-num (tree-pot tr s))
             (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                   (tree-pot nxtRoot (fst (step s (policy-at phi s))))))
          | cleaf b pot => λ (+ nxtRoot : CellTree) → λ (+ s : State) → λ (hb : InBox b s) →
                       λ (hv : {leaf-valid-bool phi b pot nxtRoot ≡ true : Bool}) →
              let (hb1, hb2) = c-in-box-at-copy b 0 s hb in
              let (hsub, hpol) = c-andb-split (box-sub-bool b safe-box)
                (policy-at-bl-valid-bool phi pot (blcons b blnil) nxtRoot) hv in
              c-policy-at-bl-valid-sound phi pot (blcons b blnil) nxtRoot s (cinl hb2)
                (c-box-sub-at-sound safe-box b 0 s hb1 hsub) hpol
          | csplit dim cut left right => λ (+ nxtRoot : CellTree) → λ (+ s : State) →
              λ (ht : InTree (csplit dim cut left right) s) →
              λ (hv : TreeValid phi left nxtRoot × TreeValid phi right nxtRoot) →
                let (hvL, hvR) = hv in
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   InTree nxtRoot (fst (step s (policy-at phi s))) ×
                   Le (plus cert-rate-num (match o motive (λ _ → Nat) | lt => tree-pot left s | eq => tree-pot right s | gt => tree-pot right s))
                      (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                            (tree-pot nxtRoot (fst (step s (policy-at phi s))))))
                  | lt => λ (hl : InTree left s) → c-tree-valid-step-progress phi left nxtRoot s hl hvL
                  | eq => λ (hr : InTree right s) → c-tree-valid-step-progress phi right nxtRoot s hr hvR
                  | gt => λ (hr : InTree right s) → c-tree-valid-step-progress phi right nxtRoot s hr hvR) ht
          | cfail => λ (+ nxtRoot : CellTree) → λ (+ s : State) → λ (h : Empty) → λ (_ : Unit) →
              matchEmpty h motive (λ _ →
                InTree nxtRoot (fst (step s (policy-at phi s))) ×
                Le (plus cert-rate-num 0)
                   (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                         (tree-pot nxtRoot (fst (step s (policy-at phi s))))))
    """
    |> String.trim_trailing()
  end

  defp build_step_bl_progress_defs(true = _has_step_box_moves, :graded) do
    """
    def step-bl-progress-bool : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Bool :=
      λ (bs : BoxList) → λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
        match bs motive (λ _ → Bool)
          | blnil => true
          | blcons b rest =>
              and (box-phi-ge-bool (step-box b a) nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))
                  (step-bl-progress-bool rest a pot nxtRoot)

    def c-step-bl-progress-cons : evidence
        Π (+ b : Box) → Π (+ rest : BoxList) → Π (+ nxt : Box) → Π (+ rlo : Nat) →
        Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) →
        Π (_ : {step-box b a ≡ nxt : Box}) →
        Π (_ : {reward-box-lo b a ≡ rlo : Nat}) →
        Π (_ : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
        Π (_ : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        {step-bl-progress-bool (blcons b rest) a pot nxtRoot ≡ true : Bool} :=
      λ (+ b : Box) → λ (+ rest : BoxList) → λ (+ nxt : Box) → λ (+ rlo : Nat) →
      λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
      λ (hstep : {step-box b a ≡ nxt : Box}) →
      λ (hrlo : {reward-box-lo b a ≡ rlo : Nat}) →
      λ (hnxt : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
      λ (hrest : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        rewrite hstep motive (λ z → {and (box-phi-ge-bool z nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hrlo motive (λ z → {and (box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den z))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hnxt motive (λ z → {and z (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        hrest

    def c-step-bl-progress-sound : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {step-bl-progress-bool bs a pot nxtRoot ≡ true : Bool}) →
        InTree nxtRoot (fst (step s a)) ×
        Le (plus cert-rate-num pot)
           (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))) :=
      λ (bs : BoxList) →
        match bs motive (λ (as : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
          Π (_ : InBoxList as s) → Π (_ : InBox safe-box s) →
          Π (_ : {step-bl-progress-bool as a pot nxtRoot ≡ true : Bool}) →
          InTree nxtRoot (fst (step s a)) ×
          Le (plus cert-rate-num pot)
             (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blnil => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
                     λ (h : Empty) → λ (_ : InBox safe-box s) → λ (_ : {true ≡ true : Bool}) →
              matchEmpty h motive (λ _ →
                InTree nxtRoot (fst (step s a)) ×
                Le (plus cert-rate-num pot)
                   (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blcons b rest => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
              λ (h : COr (InBox b s) (InBoxList rest s)) → λ (hsafe : InBox safe-box s) →
              λ (hcov : {and (box-phi-ge-bool (step-box b a) nxtRoot
                                (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))
                             (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) →
                let (hstepCov, hrestCov) = c-andb-split
                  (box-phi-ge-bool (step-box b a) nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))
                  (step-bl-progress-bool rest a pot nxtRoot) hcov in
                match h motive (λ _ →
                  InTree nxtRoot (fst (step s a)) ×
                  Le (plus cert-rate-num pot)
                     (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
                  | cinl hb =>
                      let (hb1, hb2) = c-in-box-at-copy b 0 s hb in
                      let (hs1, hs2) = c-in-box-at-copy safe-box 0 s hsafe in
                      let (hinNxt, hpotNxt) =
                        c-box-phi-ge-sound nxtRoot (step-box b a)
                          (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))
                          (fst (step s a))
                          (step-box-moves b s a hb1 hs1)
                          hstepCov in
                      (hinNxt,
                       c-potential-step cert-rate-num cert-rate-den pot
                         (tree-pot nxtRoot (fst (step s a)))
                         (reward-box-lo b a) (snd (step s a))
                         hpotNxt
                         (reward-box-lo-sound b s a hb2 hs2))
                  | cinr hr => c-step-bl-progress-sound rest a pot nxtRoot s hr hsafe hrestCov
    """
    |> String.trim_trailing()
  end

  defp build_step_bl_progress_defs(false = _has_step_box_moves, :graded) do
    """
    def step-bl-progress-bool : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Bool :=
      λ (bs : BoxList) → λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
        match bs motive (λ _ → Bool)
          | blnil => true
          | blcons b rest =>
              and (and (box-phi-ge-bool (step-box b a) nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))
                       (box-phi-ge-bool b nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))))
                  (step-bl-progress-bool rest a pot nxtRoot)

    def c-step-bl-progress-cons : evidence
        Π (+ b : Box) → Π (+ rest : BoxList) → Π (+ nxt : Box) → Π (+ rlo : Nat) →
        Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) →
        Π (_ : {step-box b a ≡ nxt : Box}) →
        Π (_ : {reward-box-lo b a ≡ rlo : Nat}) →
        Π (_ : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
        Π (_ : {box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
        Π (_ : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        {step-bl-progress-bool (blcons b rest) a pot nxtRoot ≡ true : Bool} :=
      λ (+ b : Box) → λ (+ rest : BoxList) → λ (+ nxt : Box) → λ (+ rlo : Nat) →
      λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
      λ (hstep : {step-box b a ≡ nxt : Box}) →
      λ (hrlo : {reward-box-lo b a ≡ rlo : Nat}) →
      λ (hnxt : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
      λ (hstay : {box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
      λ (hrest : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        rewrite hstep motive (λ z → {and (and (box-phi-ge-bool z nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))) (box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hrlo motive (λ z → {and (and (box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den z))) (box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den z)))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hnxt motive (λ z → {and (and z (box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hstay motive (λ z → {and z (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        hrest

    def c-step-bl-progress-sound : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {step-bl-progress-bool bs a pot nxtRoot ≡ true : Bool}) →
        InTree nxtRoot (fst (step s a)) ×
        Le (plus cert-rate-num pot)
           (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))) :=
      λ (bs : BoxList) →
        match bs motive (λ (as : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
          Π (_ : InBoxList as s) → Π (_ : InBox safe-box s) →
          Π (_ : {step-bl-progress-bool as a pot nxtRoot ≡ true : Bool}) →
          InTree nxtRoot (fst (step s a)) ×
          Le (plus cert-rate-num pot)
             (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blnil => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
                     λ (h : Empty) → λ (_ : InBox safe-box s) → λ (_ : {true ≡ true : Bool}) →
              matchEmpty h motive (λ _ →
                InTree nxtRoot (fst (step s a)) ×
                Le (plus cert-rate-num pot)
                   (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blcons b rest => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
              λ (h : COr (InBox b s) (InBoxList rest s)) → λ (hsafe : InBox safe-box s) →
              λ (hcov : {and (and (box-phi-ge-bool (step-box b a) nxtRoot
                                     (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))
                                  (box-phi-ge-bool b nxtRoot
                                     (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))))
                             (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) →
                let (hpair, hrestCov) = c-andb-split
                  (and (box-phi-ge-bool (step-box b a) nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))
                       (box-phi-ge-bool b nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))))
                  (step-bl-progress-bool rest a pot nxtRoot) hcov in
                let (hstepCov, hstayCov) = c-andb-split
                  (box-phi-ge-bool (step-box b a) nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a))))
                  (box-phi-ge-bool b nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))) hpair in
                match h motive (λ _ →
                  InTree nxtRoot (fst (step s a)) ×
                  Le (plus cert-rate-num pot)
                     (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
                  | cinl hb =>
                      let (hb1, hb2) = c-in-box-at-copy b 0 s hb in
                      let (hs1, hs2) = c-in-box-at-copy safe-box 0 s hsafe in
                      let (hinNxt, hpotNxt) =
                        (match (step-box-sound b s a hb1 hs1) motive (λ _ →
                           InTree nxtRoot (fst (step s a)) ×
                           Le (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))
                              (tree-pot nxtRoot (fst (step s a))))
                          | moved hm =>
                              c-box-phi-ge-sound nxtRoot (step-box b a)
                                (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))
                                (fst (step s a)) hm hstepCov
                          | stayed hs =>
                              c-box-phi-ge-sound nxtRoot b
                                (minus (plus cert-rate-num pot) (times cert-rate-den (reward-box-lo b a)))
                                (fst (step s a)) hs hstayCov) in
                      (hinNxt,
                       c-potential-step cert-rate-num cert-rate-den pot
                         (tree-pot nxtRoot (fst (step s a)))
                         (reward-box-lo b a) (snd (step s a))
                         hpotNxt
                         (reward-box-lo-sound b s a hb2 hs2))
                  | cinr hr => c-step-bl-progress-sound rest a pot nxtRoot s hr hsafe hrestCov
    """
    |> String.trim_trailing()
  end

  defp build_step_bl_progress_defs(true = _has_step_box_moves, :survival) do
    """
    def step-bl-progress-bool : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Bool :=
      λ (bs : BoxList) → λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
        match bs motive (λ _ → Bool)
          | blnil => true
          | blcons b rest =>
              and (box-phi-ge-bool (step-box b a) nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))
                  (step-bl-progress-bool rest a pot nxtRoot)

    def c-step-bl-progress-cons : evidence
        Π (+ b : Box) → Π (+ rest : BoxList) → Π (+ nxt : Box) → Π (+ rlo : Nat) →
        Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) →
        Π (_ : {step-box b a ≡ nxt : Box}) →
        Π (_ : {reward-max ≡ rlo : Nat}) →
        Π (_ : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
        Π (_ : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        {step-bl-progress-bool (blcons b rest) a pot nxtRoot ≡ true : Bool} :=
      λ (+ b : Box) → λ (+ rest : BoxList) → λ (+ nxt : Box) → λ (+ rlo : Nat) →
      λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
      λ (hstep : {step-box b a ≡ nxt : Box}) →
      λ (hrlo : {reward-max ≡ rlo : Nat}) →
      λ (hnxt : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
      λ (hrest : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        rewrite hstep motive (λ z → {and (box-phi-ge-bool z nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hrlo motive (λ z → {and (box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den z))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hnxt motive (λ z → {and z (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        hrest

    def c-step-bl-progress-sound : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {step-bl-progress-bool bs a pot nxtRoot ≡ true : Bool}) →
        InTree nxtRoot (fst (step s a)) ×
        Le (plus cert-rate-num pot)
           (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))) :=
      λ (bs : BoxList) →
        match bs motive (λ (as : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
          Π (_ : InBoxList as s) → Π (_ : InBox safe-box s) →
          Π (_ : {step-bl-progress-bool as a pot nxtRoot ≡ true : Bool}) →
          InTree nxtRoot (fst (step s a)) ×
          Le (plus cert-rate-num pot)
             (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blnil => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
                     λ (h : Empty) → λ (_ : InBox safe-box s) → λ (_ : {true ≡ true : Bool}) →
              matchEmpty h motive (λ _ →
                InTree nxtRoot (fst (step s a)) ×
                Le (plus cert-rate-num pot)
                   (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blcons b rest => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
              λ (h : COr (InBox b s) (InBoxList rest s)) → λ (hsafe : InBox safe-box s) →
              λ (hcov : {and (box-phi-ge-bool (step-box b a) nxtRoot
                                (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))
                             (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) →
                let (hstepCov, hrestCov) = c-andb-split
                  (box-phi-ge-bool (step-box b a) nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))
                  (step-bl-progress-bool rest a pot nxtRoot) hcov in
                match h motive (λ _ →
                  InTree nxtRoot (fst (step s a)) ×
                  Le (plus cert-rate-num pot)
                     (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
                  | cinl hb =>
                      let (hs1, hs2) = c-in-box-at-copy safe-box 0 s hsafe in
                      let (hinNxt, hpotNxt) =
                        c-box-phi-ge-sound nxtRoot (step-box b a)
                          (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))
                          (fst (step s a))
                          (step-box-moves b s a hb hs1)
                          hstepCov in
                      (hinNxt,
                       c-potential-step cert-rate-num cert-rate-den pot
                         (tree-pot nxtRoot (fst (step s a)))
                         reward-max (snd (step s a))
                         hpotNxt
                         (rewrite (safe-reward s a hs2)
                            motive (λ z → Le reward-max z) in le-refl reward-max))
                  | cinr hr => c-step-bl-progress-sound rest a pot nxtRoot s hr hsafe hrestCov
    """
    |> String.trim_trailing()
  end

  defp build_step_bl_progress_defs(false = _has_step_box_moves, :survival) do
    """
    def step-bl-progress-bool : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Bool :=
      λ (bs : BoxList) → λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
        match bs motive (λ _ → Bool)
          | blnil => true
          | blcons b rest =>
              and (and (box-phi-ge-bool (step-box b a) nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))
                       (box-phi-ge-bool b nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))))
                  (step-bl-progress-bool rest a pot nxtRoot)

    def c-step-bl-progress-cons : evidence
        Π (+ b : Box) → Π (+ rest : BoxList) → Π (+ nxt : Box) → Π (+ rlo : Nat) →
        Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) →
        Π (_ : {step-box b a ≡ nxt : Box}) →
        Π (_ : {reward-max ≡ rlo : Nat}) →
        Π (_ : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
        Π (_ : {box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
        Π (_ : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        {step-bl-progress-bool (blcons b rest) a pot nxtRoot ≡ true : Bool} :=
      λ (+ b : Box) → λ (+ rest : BoxList) → λ (+ nxt : Box) → λ (+ rlo : Nat) →
      λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) →
      λ (hstep : {step-box b a ≡ nxt : Box}) →
      λ (hrlo : {reward-max ≡ rlo : Nat}) →
      λ (hnxt : {box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
      λ (hstay : {box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)) ≡ true : Bool}) →
      λ (hrest : {step-bl-progress-bool rest a pot nxtRoot ≡ true : Bool}) →
        rewrite hstep motive (λ z → {and (and (box-phi-ge-bool z nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))) (box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hrlo motive (λ z → {and (and (box-phi-ge-bool nxt nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den z))) (box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den z)))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hnxt motive (λ z → {and (and z (box-phi-ge-bool b nxtRoot (minus (plus cert-rate-num pot) (times cert-rate-den rlo)))) (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        rewrite hstay motive (λ z → {and z (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) in
        hrest

    def c-step-bl-progress-sound : evidence
        Π (bs : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {step-bl-progress-bool bs a pot nxtRoot ≡ true : Bool}) →
        InTree nxtRoot (fst (step s a)) ×
        Le (plus cert-rate-num pot)
           (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))) :=
      λ (bs : BoxList) →
        match bs motive (λ (as : BoxList) → Π (+ a : Action) → Π (+ pot : Nat) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
          Π (_ : InBoxList as s) → Π (_ : InBox safe-box s) →
          Π (_ : {step-bl-progress-bool as a pot nxtRoot ≡ true : Bool}) →
          InTree nxtRoot (fst (step s a)) ×
          Le (plus cert-rate-num pot)
             (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blnil => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
                     λ (h : Empty) → λ (_ : InBox safe-box s) → λ (_ : {true ≡ true : Bool}) →
              matchEmpty h motive (λ _ →
                InTree nxtRoot (fst (step s a)) ×
                Le (plus cert-rate-num pot)
                   (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          | blcons b rest => λ (+ a : Action) → λ (+ pot : Nat) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
              λ (h : COr (InBox b s) (InBoxList rest s)) → λ (hsafe : InBox safe-box s) →
              λ (hcov : {and (and (box-phi-ge-bool (step-box b a) nxtRoot
                                     (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))
                                  (box-phi-ge-bool b nxtRoot
                                     (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))))
                             (step-bl-progress-bool rest a pot nxtRoot) ≡ true : Bool}) →
                let (hpair, hrestCov) = c-andb-split
                  (and (box-phi-ge-bool (step-box b a) nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))
                       (box-phi-ge-bool b nxtRoot
                          (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))))
                  (step-bl-progress-bool rest a pot nxtRoot) hcov in
                let (hstepCov, hstayCov) = c-andb-split
                  (box-phi-ge-bool (step-box b a) nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den reward-max)))
                  (box-phi-ge-bool b nxtRoot
                     (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))) hpair in
                match h motive (λ _ →
                  InTree nxtRoot (fst (step s a)) ×
                  Le (plus cert-rate-num pot)
                     (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
                  | cinl hb =>
                      let (hs1, hs2) = c-in-box-at-copy safe-box 0 s hsafe in
                      let (hinNxt, hpotNxt) =
                        (match (step-box-sound b s a hb hs1) motive (λ _ →
                           InTree nxtRoot (fst (step s a)) ×
                           Le (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))
                              (tree-pot nxtRoot (fst (step s a))))
                          | moved hm =>
                              c-box-phi-ge-sound nxtRoot (step-box b a)
                                (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))
                                (fst (step s a)) hm hstepCov
                          | stayed hs =>
                              c-box-phi-ge-sound nxtRoot b
                                (minus (plus cert-rate-num pot) (times cert-rate-den reward-max))
                                (fst (step s a)) hs hstayCov) in
                      (hinNxt,
                       c-potential-step cert-rate-num cert-rate-den pot
                         (tree-pot nxtRoot (fst (step s a)))
                         reward-max (snd (step s a))
                         hpotNxt
                         (rewrite (safe-reward s a hs2)
                            motive (λ z → Le reward-max z) in le-refl reward-max))
                  | cinr hr => c-step-bl-progress-sound rest a pot nxtRoot s hr hsafe hrestCov
    """
    |> String.trim_trailing()
  end

  defp build_policy_bl_check_defs(action_spec) do
    action_spec
    |> policy_prog_types()
    |> Enum.map_join("\n\n", fn ty ->
      n = pp_names(ty)

      """
      def #{n.bl_check} : evidence
          Π (+ pp : #{n.type}) → Π (+ phi : Nat) → Π (+ bs : BoxList) →
          Π (+ k : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Bool) → Bool :=
        λ (+ pp : #{n.type}) → λ (+ phi : Nat) → λ (+ bs : BoxList) →
        λ (+ k : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Bool) →
          match bs motive (λ _ → Bool)
            | blnil => true
            | blcons b0 r0 =>
                (match pp motive (λ _ → Bool)
                  | #{n.paction} a => k a (blcons b0 r0)
                  | #{n.pbranch} p tb fb =>
                      and (#{n.bl_check} tb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0)) k)
                          (#{n.bl_check} fb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0)) k))

      def #{n.bl_sound} : evidence
          Π (+ pp : #{n.type}) → Π (+ phi : Nat) → Π (+ bs : BoxList) →
          Π (+ k : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Bool) →
          Π (- P : #{ty} → Type) → Π (+ s : State) →
          Π (+ hk : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Π (_ : InBoxList bs1 s) →
                    Π (_ : {k a bs1 ≡ true : Bool}) → P a) →
          Π (_ : InBoxList bs s) →
          Π (_ : {#{n.bl_check} pp phi bs k ≡ true : Bool}) →
          P (#{n.eval} pp phi s) :=
        λ (+ pp : #{n.type}) →
          match pp motive (λ (p0 : #{n.type}) →
            Π (+ phi : Nat) → Π (+ bs : BoxList) →
            Π (+ k : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Bool) →
            Π (- P : #{ty} → Type) → Π (+ s : State) →
            Π (+ hk : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Π (_ : InBoxList bs1 s) →
                      Π (_ : {k a bs1 ≡ true : Bool}) → P a) →
            Π (_ : InBoxList bs s) →
            Π (_ : {#{n.bl_check} p0 phi bs k ≡ true : Bool}) →
            P (#{n.eval} p0 phi s))
            | #{n.paction} a => λ (+ phi : Nat) → λ (+ bs : BoxList) →
                λ (+ k : Π (+ x : #{ty}) → Π (+ bs1 : BoxList) → Bool) →
                λ (- P : #{ty} → Type) → λ (+ s : State) →
                λ (+ hk : Π (+ x : #{ty}) → Π (+ bs1 : BoxList) → Π (_ : InBoxList bs1 s) →
                          Π (_ : {k x bs1 ≡ true : Bool}) → P x) →
                (match bs motive (λ (xs : BoxList) →
                   Π (_ : InBoxList xs s) →
                   Π (_ : {(match xs motive (λ _ → Bool) | blnil => true | blcons b0 r0 => k a (blcons b0 r0)) ≡ true : Bool}) →
                   P a)
                  | blnil => λ (h : Empty) → λ (_ : {true ≡ true : Bool}) → matchEmpty h motive (λ _ → P a)
                  | blcons b0 r0 => λ (hbs : InBoxList (blcons b0 r0) s) →
                      λ (hc : {k a (blcons b0 r0) ≡ true : Bool}) → hk a (blcons b0 r0) hbs hc)
            | #{n.pbranch} p tb fb => λ (+ phi : Nat) → λ (+ bs : BoxList) →
                λ (+ k : Π (+ x : #{ty}) → Π (+ bs1 : BoxList) → Bool) →
                λ (- P : #{ty} → Type) → λ (+ s : State) →
                λ (+ hk : Π (+ x : #{ty}) → Π (+ bs1 : BoxList) → Π (_ : InBoxList bs1 s) →
                          Π (_ : {k x bs1 ≡ true : Bool}) → P x) →
                (match bs motive (λ (xs : BoxList) →
                   Π (_ : InBoxList xs s) →
                   Π (_ : {(match xs motive (λ _ → Bool)
                             | blnil => true
                             | blcons b0 r0 =>
                                 and (#{n.bl_check} tb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0)) k)
                                     (#{n.bl_check} fb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0)) k)) ≡ true : Bool}) →
                   P (match (eval p phi s) motive (λ _ → #{ty}) | true => #{n.eval} tb phi s | false => #{n.eval} fb phi s))
                  | blnil => λ (h : Empty) → λ (_ : {true ≡ true : Bool}) →
                      matchEmpty h motive (λ _ →
                        P (match (eval p phi s) motive (λ _ → #{ty}) | true => #{n.eval} tb phi s | false => #{n.eval} fb phi s))
                  | blcons b0 r0 => λ (hbs : InBoxList (blcons b0 r0) s) →
                      λ (hc : {and (#{n.bl_check} tb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0)) k)
                                   (#{n.bl_check} fb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0)) k) ≡ true : Bool}) →
                        let (hcT, hcF) = c-andb-split
                          (#{n.bl_check} tb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0)) k)
                          (#{n.bl_check} fb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0)) k) hc in
                        (match (eval p phi s) motive (λ (bt : Bool) →
                           Π (_ : {eval p phi s ≡ bt : Bool}) →
                           P (match bt motive (λ _ → #{ty}) | true => #{n.eval} tb phi s | false => #{n.eval} fb phi s))
                          | true => λ (ht : {eval p phi s ≡ true : Bool}) →
                              #{n.bl_sound} tb phi
                                (bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0))
                                k P s hk
                                (c-in-bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0) s
                                  (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound p phi true bx s hbx ht) hbs)
                                hcT
                          | false => λ (hf : {eval p phi s ≡ false : Bool}) →
                              #{n.bl_sound} fb phi
                                (bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0))
                                k P s hk
                                (c-in-bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0) s
                                  (λ (+ bx : Box) → λ (hbx : InBox bx s) → c-tighten-pred-sound p phi false bx s hbx hf) hbs)
                                hcF) refl)

      def #{n.branch_wit} : evidence
          Π (+ p : PredProg) → Π (+ tb : #{n.type}) → Π (+ fb : #{n.type}) →
          Π (+ phi : Nat) → Π (+ b0 : Box) → Π (+ r0 : BoxList) →
          Π (+ bsT : BoxList) → Π (+ bsF : BoxList) →
          Π (+ k : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Bool) →
          Π (_ : {bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0) ≡ bsT : BoxList}) →
          Π (_ : {#{n.bl_check} tb phi bsT k ≡ true : Bool}) →
          Π (_ : {bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0) ≡ bsF : BoxList}) →
          Π (_ : {#{n.bl_check} fb phi bsF k ≡ true : Bool}) →
          {#{n.bl_check} (#{n.pbranch} p tb fb) phi (blcons b0 r0) k ≡ true : Bool} :=
        λ (+ p : PredProg) → λ (+ tb : #{n.type}) → λ (+ fb : #{n.type}) →
        λ (+ phi : Nat) → λ (+ b0 : Box) → λ (+ r0 : BoxList) →
        λ (+ bsT : BoxList) → λ (+ bsF : BoxList) →
        λ (+ k : Π (+ a : #{ty}) → Π (+ bs1 : BoxList) → Bool) →
        λ (heT : {bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0) ≡ bsT : BoxList}) →
        λ (hpT : {#{n.bl_check} tb phi bsT k ≡ true : Bool}) →
        λ (heF : {bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0) ≡ bsF : BoxList}) →
        λ (hpF : {#{n.bl_check} fb phi bsF k ≡ true : Bool}) →
          c-andb-intro
            (#{n.bl_check} tb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi true bx) (blcons b0 r0)) k)
            (#{n.bl_check} fb phi (bl-bind (λ (+ bx : Box) → tighten-pred p phi false bx) (blcons b0 r0)) k)
            (rewrite heT motive (λ z → {#{n.bl_check} tb phi z k ≡ true : Bool}) in hpT)
            (rewrite heF motive (λ z → {#{n.bl_check} fb phi z k ≡ true : Bool}) in hpF)
      """
      |> String.trim_trailing()
    end)
  end

  defp build_policy_at_check_defs(%{kind: :factored, ctor: ctor, axes: axes}) do
    # Nested continuation-passing check over every axis i = 0..k-1.
    bool_body =
      build_factored_check_bool(axes, 0, ctor, [])

    sound_body =
      build_factored_check_sound(axes, 0, ctor, [])

    """
    def policy-at-bl-valid-bool : evidence
        Π (+ phi : Nat) → Π (+ pot : Nat) → Π (+ bs : BoxList) → Π (+ nxtRoot : CellTree) → Bool :=
      λ (+ phi : Nat) → λ (+ pot : Nat) → λ (+ bs : BoxList) → λ (+ nxtRoot : CellTree) →
        #{bool_body}

    def c-policy-at-bl-valid-sound : evidence
        Π (+ phi : Nat) → Π (+ pot : Nat) → Π (+ bs : BoxList) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {policy-at-bl-valid-bool phi pot bs nxtRoot ≡ true : Bool}) →
        InTree nxtRoot (fst (step s (policy-at phi s))) ×
        Le (plus cert-rate-num pot)
           (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                 (tree-pot nxtRoot (fst (step s (policy-at phi s))))) :=
      λ (+ phi : Nat) → λ (+ pot : Nat) → λ (+ bs : BoxList) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
      λ (hbs0 : InBoxList bs s) → λ (hsafe : InBox safe-box s) →
      λ (hcov0 : {policy-at-bl-valid-bool phi pot bs nxtRoot ≡ true : Bool}) →
        #{sound_body}
    """
    |> String.trim_trailing()
  end

  defp build_policy_at_check_defs(_flat_spec) do
    """
    def policy-at-bl-valid-bool : evidence
        Π (+ phi : Nat) → Π (+ pot : Nat) → Π (+ bs : BoxList) → Π (+ nxtRoot : CellTree) → Bool :=
      λ (+ phi : Nat) → λ (+ pot : Nat) → λ (+ bs : BoxList) → λ (+ nxtRoot : CellTree) →
        policy-bl-check policy-prog phi bs
          (λ (+ a : Action) → λ (+ bs1 : BoxList) → step-bl-progress-bool bs1 a pot nxtRoot)

    def c-policy-at-bl-valid-sound : evidence
        Π (+ phi : Nat) → Π (+ pot : Nat) → Π (+ bs : BoxList) → Π (+ nxtRoot : CellTree) → Π (+ s : State) →
        Π (_ : InBoxList bs s) → Π (_ : InBox safe-box s) →
        Π (_ : {policy-at-bl-valid-bool phi pot bs nxtRoot ≡ true : Bool}) →
        InTree nxtRoot (fst (step s (policy-at phi s))) ×
        Le (plus cert-rate-num pot)
           (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                 (tree-pot nxtRoot (fst (step s (policy-at phi s))))) :=
      λ (+ phi : Nat) → λ (+ pot : Nat) → λ (+ bs : BoxList) → λ (+ nxtRoot : CellTree) → λ (+ s : State) →
      λ (hbs : InBoxList bs s) → λ (hsafe : InBox safe-box s) →
      λ (hcov : {policy-at-bl-valid-bool phi pot bs nxtRoot ≡ true : Bool}) →
        c-policy-bl-check-sound policy-prog phi bs
          (λ (+ a : Action) → λ (+ bs1 : BoxList) → step-bl-progress-bool bs1 a pot nxtRoot)
          (λ (a : Action) →
            InTree nxtRoot (fst (step s a)) ×
            Le (plus cert-rate-num pot)
               (plus (times cert-rate-den (snd (step s a))) (tree-pot nxtRoot (fst (step s a)))))
          s
          (λ (+ a : Action) → λ (+ bs1 : BoxList) → λ (hbs1 : InBoxList bs1 s) →
           λ (hc1 : {step-bl-progress-bool bs1 a pot nxtRoot ≡ true : Bool}) →
             c-step-bl-progress-sound bs1 a pot nxtRoot s hbs1 hsafe hc1)
          hbs hcov
    """
    |> String.trim_trailing()
  end

  defp build_factored_check_bool([], _idx, ctor, vars) do
    act = "(#{ctor} #{Enum.join(Enum.reverse(vars), " ")})"
    bs_var = "bs#{length(vars)}"
    "step-bl-progress-bool #{bs_var} #{act} pot nxtRoot"
  end

  defp build_factored_check_bool([%{type: ty} | rest], idx, ctor, vars) do
    n = pp_names(ty)
    in_bs = if idx == 0, do: "bs", else: "bs#{idx}"
    out_bs = "bs#{idx + 1}"
    inner = build_factored_check_bool(rest, idx + 1, ctor, ["a#{idx}" | vars])

    "#{n.bl_check} axis-prog-#{idx} phi #{in_bs} (λ (+ a#{idx} : #{ty}) → λ (+ #{out_bs} : BoxList) → #{inner})"
  end

  defp build_factored_check_sound(axes, idx, ctor, chosen_vars) do
    %{type: ty} = Enum.at(axes, idx)
    n = pp_names(ty)
    rest = Enum.drop(axes, idx + 1)
    in_bs = if idx == 0, do: "bs", else: "bs#{idx}"
    out_bs = "bs#{idx + 1}"
    k_body = build_factored_check_bool(rest, idx + 1, ctor, ["a#{idx}" | chosen_vars])
    k_lam = "(λ (+ a#{idx} : #{ty}) → λ (+ #{out_bs} : BoxList) → #{k_body})"

    # Motive P(x) fixes chosen_vars[0..idx-1], takes x at idx, and evaluates remaining axes.
    rem_calls =
      axes
      |> Enum.with_index()
      |> Enum.drop(idx + 1)
      |> Enum.map(fn {%{type: rty}, ridx} ->
        rn = pp_names(rty)
        "(#{rn.eval} axis-prog-#{ridx} phi s)"
      end)

    act_with_x =
      "(#{ctor} #{Enum.join(Enum.reverse(chosen_vars) ++ ["x"] ++ rem_calls, " ")})"

    p_lam =
      "(λ (x : #{ty}) → InTree nxtRoot (fst (step s #{act_with_x})) × Le (plus cert-rate-num pot) (plus (times cert-rate-den (snd (step s #{act_with_x}))) (tree-pot nxtRoot (fst (step s #{act_with_x})))))"

    inner_proof =
      if rest == [] do
        act_final = "(#{ctor} #{Enum.join(Enum.reverse(["a#{idx}" | chosen_vars]), " ")})"

        "c-step-bl-progress-sound #{out_bs} #{act_final} pot nxtRoot s hbs#{idx + 1} hsafe hcov#{idx + 1}"
      else
        build_factored_check_sound(axes, idx + 1, ctor, ["a#{idx}" | chosen_vars])
      end

    hk_lam =
      "(λ (+ a#{idx} : #{ty}) → λ (+ #{out_bs} : BoxList) → λ (hbs#{idx + 1} : InBoxList #{out_bs} s) → λ (hcov#{idx + 1} : {#{k_body} ≡ true : Bool}) → #{inner_proof})"

    "#{n.bl_sound} axis-prog-#{idx} phi #{in_bs} #{k_lam} #{p_lam} s #{hk_lam} hbs#{idx} hcov#{idx}"
  end

  defp build_phase_leaf_proofs(host, pol, cegar, phi, nxt_phi, tree) do
    {defs_rev, tuple_str, _cnt} =
      walk_phase_leaf_proofs(host, pol, cegar, phi, nxt_phi, tree, [], 0)

    {Enum.reverse(defs_rev), tuple_str}
  end

  defp walk_phase_leaf_proofs(_host, _pol, _cegar, _phi, _nxt_phi, :fail, defs, cnt),
    do: {defs, "tt", cnt}

  defp walk_phase_leaf_proofs(host, pol, _cegar, phi, nxt_phi, {:leaf, box, pot}, defs, cnt) do
    b_str = Book.render_box(box)
    name = "cegar-leaf-#{phi}-#{cnt}"
    nxt_tree_name = "inv-tree-#{nxt_phi}"
    pol_proof = build_policy_at_proof(host, pol, phi, pot, [box], nxt_tree_name)

    def_str =
      """
      def #{name} : evidence {leaf-valid-bool #{phi} #{b_str} #{pot} #{nxt_tree_name} ≡ true : Bool} :=
        c-leaf-valid-witness #{phi} #{b_str} #{pot} #{nxt_tree_name} refl
          #{pol_proof}
      """
      |> String.trim_trailing()

    {[def_str | defs], name, cnt + 1}
  end

  defp walk_phase_leaf_proofs(host, pol, cegar, phi, nxt_phi, {:split, _d, _c, l, r}, defs, cnt) do
    {defs1, pl, cnt1} = walk_phase_leaf_proofs(host, pol, cegar, phi, nxt_phi, l, defs, cnt)
    {defs2, pr, cnt2} = walk_phase_leaf_proofs(host, pol, cegar, phi, nxt_phi, r, defs1, cnt1)
    {defs2, "(#{pl}, #{pr})", cnt2}
  end

  defp build_policy_at_proof(
         %{action_spec: %{kind: :factored, ctor: ctor, axes: axes}} = host,
         {:factored, ctor, axis_progs, _p},
         phi,
         pot,
         boxes,
         nxt_tree_name
       ) do
    build_factored_proof(host, axes, axis_progs, 0, ctor, [], phi, pot, boxes, nxt_tree_name)
  end

  defp build_policy_at_proof(host, pol, phi, pot, boxes, nxt_tree_name) do
    inner =
      case pol do
        {:periodic, p, _} -> p
        other -> other
      end

    k_str =
      "(λ (+ a : Action) → λ (+ bs1 : BoxList) → step-bl-progress-bool bs1 a #{pot} #{nxt_tree_name})"

    build_poly_check_proof("Action", inner, phi, boxes, k_str, fn act, bs1 ->
      build_step_bl_progress_proof(host, act, pot, bs1, nxt_tree_name)
    end)
  end

  defp build_factored_proof(
         host,
         axes,
         axis_progs,
         idx,
         ctor,
         chosen_vals,
         phi,
         pot,
         boxes,
         nxt_tree_name
       ) do
    %{type: ty} = Enum.at(axes, idx)
    prog = Enum.at(axis_progs, idx)
    rest_axes = Enum.drop(axes, idx + 1)

    k_body =
      build_factored_k_body(
        rest_axes,
        idx + 1,
        ctor,
        ["a#{idx}" | Enum.reverse(chosen_vals)],
        phi,
        pot,
        nxt_tree_name
      )

    k_str = "(λ (+ a#{idx} : #{ty}) → λ (+ bs#{idx + 1} : BoxList) → #{k_body})"

    build_poly_check_proof(ty, prog, phi, boxes, k_str, fn val, bs1 ->
      if rest_axes == [] do
        act = "(#{ctor} #{Enum.join(chosen_vals ++ [val], " ")})"
        build_step_bl_progress_proof(host, act, pot, bs1, nxt_tree_name)
      else
        build_factored_proof(
          host,
          axes,
          axis_progs,
          idx + 1,
          ctor,
          chosen_vals ++ [val],
          phi,
          pot,
          bs1,
          nxt_tree_name
        )
      end
    end)
  end

  defp build_factored_k_body([], idx, ctor, rev_vars, _phi, pot, nxt_tree_name) do
    act = "(#{ctor} #{Enum.join(Enum.reverse(rev_vars), " ")})"
    "step-bl-progress-bool bs#{idx} #{act} #{pot} #{nxt_tree_name}"
  end

  defp build_factored_k_body([%{type: ty} | rest], idx, ctor, rev_vars, phi, pot, nxt_tree_name) do
    n = pp_names(ty)

    inner =
      build_factored_k_body(rest, idx + 1, ctor, ["a#{idx}" | rev_vars], phi, pot, nxt_tree_name)

    "#{n.bl_check} axis-prog-#{idx} #{phi} bs#{idx} (λ (+ a#{idx} : #{ty}) → λ (+ bs#{idx + 1} : BoxList) → #{inner})"
  end

  defp build_poly_check_proof(_ty, _prog, _phi, [], _k_str, _leaf_fn), do: "refl"

  defp build_poly_check_proof(_ty, {:action, val}, _phi, boxes, _k_str, leaf_fn) do
    leaf_fn.(val, boxes)
  end

  defp build_poly_check_proof(ty, {:branch, pred, tb, fb}, phi, [b0 | r0] = boxes, k_str, leaf_fn) do
    n = pp_names(ty)
    t_boxes = Enum.flat_map(boxes, &Cegar.tighten_pred_at(pred, phi, true, &1))
    f_boxes = Enum.flat_map(boxes, &Cegar.tighten_pred_at(pred, phi, false, &1))
    pt = build_poly_check_proof(ty, tb, phi, t_boxes, k_str, leaf_fn)
    pf = build_poly_check_proof(ty, fb, phi, f_boxes, k_str, leaf_fn)

    "(#{n.branch_wit} #{Book.render_pred(pred)} #{render_poly_policy_prog(tb, ty)} #{render_poly_policy_prog(fb, ty)} #{phi} #{Book.render_box(b0)} #{render_box_list(r0)} #{render_box_list(t_boxes)} #{render_box_list(f_boxes)} #{k_str} refl #{pt} refl #{pf})"
  end

  defp build_step_bl_progress_proof(_host, _act, _pot, [], _nxt_tree_name), do: "refl"

  defp build_step_bl_progress_proof(host, act, pot, [box | rest], nxt_tree_name) do
    nxt = host.step_box.(box, act)
    rlo = host.reward_box_lo.(box, act)
    rest_pf = build_step_bl_progress_proof(host, act, pot, rest, nxt_tree_name)

    if host.has_step_box_moves do
      "(c-step-bl-progress-cons #{Book.render_box(box)} #{render_box_list(rest)} #{Book.render_box(nxt)} #{rlo} #{act} #{pot} #{nxt_tree_name} refl refl refl #{rest_pf})"
    else
      "(c-step-bl-progress-cons #{Book.render_box(box)} #{render_box_list(rest)} #{Book.render_box(nxt)} #{rlo} #{act} #{pot} #{nxt_tree_name} refl refl refl refl #{rest_pf})"
    end
  end

  # ---------------------------------------------------------------------------
  # 5. Concrete Safety, Potential Progress, Period & Horizon Lower Bounds
  # ---------------------------------------------------------------------------

  defp concrete_section(host, cegar, period, stream_defs) do
    safe_body =
      render_nat_dispatch_dep(
        "phi",
        period,
        "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → InBox safe-box s",
        fn k ->
          "λ (h : InTree inv-tree-#{k} s) → c-tree-valid-safe #{k} inv-tree-#{k} inv-tree-#{rem(k + 1, period)} s h cegar-tree-valid-#{k}"
        end,
        "λ (h : Empty) → matchEmpty h motive (λ _ → InBox safe-box s)"
      )

    step_prog_body =
      render_nat_dispatch_dep_var(
        "phi",
        period,
        "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → InTree (inv-tree-at (next-phase k)) (fst (step s (policy-at k s))) × Le (plus cert-rate-num (tree-pot (inv-tree-at k) s)) (plus (times cert-rate-den (snd (step s (policy-at k s)))) (tree-pot (inv-tree-at (next-phase k)) (fst (step s (policy-at k s)))))",
        fn k ->
          nk = rem(k + 1, period)

          "λ (h : InTree inv-tree-#{k} s) → c-tree-valid-step-progress #{k} inv-tree-#{k} inv-tree-#{nk} s h cegar-tree-valid-#{k}"
        end,
        fn k_expr ->
          "λ (h : Empty) → matchEmpty h motive (λ _ → InTree (inv-tree-at (next-phase #{k_expr})) (fst (step s (policy-at #{k_expr} s))) × Le (plus cert-rate-num 0) (plus (times cert-rate-den (snd (step s (policy-at #{k_expr} s)))) (tree-pot (inv-tree-at (next-phase #{k_expr})) (fst (step s (policy-at #{k_expr} s))))))"
        end
      )

    pot_max_body =
      render_nat_dispatch_dep(
        "phi",
        period,
        "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → Le (tree-pot (inv-tree-at k) s) cert-phi-max",
        fn k ->
          "λ (h : InTree inv-tree-#{k} s) → c-tree-pot-le-sound inv-tree-#{k} cert-phi-max s h cegar-pot-le-max-#{k}"
        end,
        "λ (h : Empty) → matchEmpty h motive (λ _ → Le 0 cert-phi-max)"
      )

    offset_term = if host.mode == :graded, do: "reward-offset", else: "0"
    target_num_term = if host.mode == :graded, do: "target-rate-num", else: "reward-max"
    target_den_term = if host.mode == :graded, do: "target-rate-den", else: "1"

    net_pos_per_step = cegar.cert_rate_num - host.reward_offset * cegar.cert_rate_den

    positive_net_def =
      if net_pos_per_step > 0 do
        """
        def concrete-cert-rate-positive-net : evidence
            Le (suc (times #{offset_term} cert-rate-den)) cert-rate-num := tt
        """
        |> String.trim_trailing()
      else
        ""
      end

    horizon_strict_def =
      if cegar.cert_rate_num * host.horizon >
           host.reward_offset * cegar.cert_rate_den * host.horizon + cegar.phi_max do
        """
        def concrete-init-horizon-strictly-positive : evidence
            Π (+ s : State) → Π (_ : InBox init-box s) →
            Le (suc (times (times #{offset_term} cert-rate-den) horizon))
               (times cert-rate-den (rollout-return horizon 0 s)) :=
          λ (+ s : State) → λ (hi : InBox init-box s) →
            le-trans (suc (times (times #{offset_term} cert-rate-den) horizon))
              (minus (times cert-rate-num horizon) cert-phi-max)
              (times cert-rate-den (rollout-return horizon 0 s))
              tt
              (concrete-init-horizon-net-progress s hi)
        """
        |> String.trim_trailing()
      else
        ""
      end

    min_pos_periods_defs =
      if net_pos_per_step > 0 do
        min_k = div(cegar.phi_max, net_pos_per_step * period) + 1

        """
        def cert-min-positive-periods : run Nat := #{min_k}

        def concrete-init-min-periods-positive : evidence
            Π (+ s : State) → Π (_ : InBox init-box s) →
            Le (suc (times (times #{offset_term} cert-rate-den) (times policy-period cert-min-positive-periods)))
               (times cert-rate-den (rollout-return (times policy-period cert-min-positive-periods) 0 s)) :=
          λ (+ s : State) → λ (hi : InBox init-box s) →
            le-trans
              (suc (times (times #{offset_term} cert-rate-den) (times policy-period cert-min-positive-periods)))
              (minus (times cert-rate-num (times policy-period cert-min-positive-periods)) cert-phi-max)
              (times cert-rate-den (rollout-return (times policy-period cert-min-positive-periods) 0 s))
              tt
              (rewrite (sym Nat
                          (minus (plus (times cert-rate-den (rollout-return (times policy-period cert-min-positive-periods) 0 s)) cert-phi-max) cert-phi-max)
                          (times cert-rate-den (rollout-return (times policy-period cert-min-positive-periods) 0 s))
                          (c-minus-add-right (times cert-rate-den (rollout-return (times policy-period cert-min-positive-periods) 0 s)) cert-phi-max))
                 motive (λ z → Le (minus (times cert-rate-num (times policy-period cert-min-positive-periods)) cert-phi-max) z) in
               c-minus-mono-left cert-phi-max
                 (times cert-rate-num (times policy-period cert-min-positive-periods))
                 (plus (times cert-rate-den (rollout-return (times policy-period cert-min-positive-periods) 0 s)) cert-phi-max)
                 (concrete-init-period-progress cert-min-positive-periods s hi))
        """
        |> String.trim_trailing()
      else
        ""
      end

    survival_dominance_defs =
      if host.mode == :survival do
        """

        def concreteReturnsAt : evidence Π (+ phi : Nat) → Π (+ s : State) → Stream Nat :=
          λ (+ phi : Nat) → λ (+ s : State) →
            unfold (phi, s) (λ (+ st : Nat × State) →
              (snd (step (snd st) (policy-at (fst st) (snd st))),
               (next-phase (fst st), fst (step (snd st) (policy-at (fst st) (snd st))))))

        def concreteReturns : evidence Π (+ pi : Π (+ s : State) → Action) → Π (+ s : State) → Stream Nat :=
          λ (+ pi : Π (+ s : State) → Action) → λ (+ s : State) →
            unfold s (λ (+ x : State) → (snd (step x (pi x)), fst (step x (pi x))))

        def concrete-inv-return : evidence
            Π (n : Nat) → Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
            {rollout-return n phi s ≡ times reward-max n : Nat} :=
          λ (n : Nat) →
            match n motive (λ (k : Nat) → Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
              {rollout-return k phi s ≡ times reward-max k : Nat})
              | 0 => λ (+ phi : Nat) → λ (+ s : State) → λ (_ : InTree (inv-tree-at phi) s) → refl
              | suc m => λ (+ phi : Nat) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
                  let (h1, h2) = c-in-tree-copy (inv-tree-at phi) s h in
                  rewrite (safe-reward s (policy-at phi s) (concrete-inv-safe phi s h1))
                    motive (λ z → {plus z (rollout-return m (next-phase phi) (fst (step s (policy-at phi s))))
                                   ≡ plus reward-max (times reward-max m) : Nat}) in
                  cong Nat Nat (λ (z : Nat) → plus reward-max z)
                    (rollout-return m (next-phase phi) (fst (step s (policy-at phi s))))
                    (times reward-max m)
                    (concrete-inv-return m (next-phase phi) (fst (step s (policy-at phi s)))
                      (concrete-inv-step phi s h2))

        def concrete-init-return : evidence
            Π (n : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
            {rollout-return n 0 s ≡ times reward-max n : Nat} :=
          λ (n : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
            concrete-inv-return n 0 s (concrete-init-in-inv s hi)

        def concrete-init-horizon-return : evidence
            Π (+ s : State) → Π (_ : InBox init-box s) →
            {rollout-return horizon 0 s ≡ times reward-max horizon : Nat} :=
          λ (+ s : State) → λ (hi : InBox init-box s) →
            concrete-init-return horizon s hi

        def concrete-inv-dominates-from : evidence
            Π (+ other : Π (+ s : State) → Action) → Π (+ s1 : State) →
            Π (+ phi : Nat) → Π (+ s2 : State) → Π (h2 : InTree (inv-tree-at phi) s2) →
            Dom Nat Le (concreteReturns other s1) (concreteReturnsAt phi s2) :=
          λ (+ other : Π (+ s : State) → Action) → λ (+ s1 : State) →
          λ (+ phi : Nat) → λ (+ s2 : State) → λ (h2 : InTree (inv-tree-at phi) s2) →
            unfold tt
              (rewrite (safe-reward s2 (policy-at phi s2) (concrete-inv-safe phi s2 h2))
                 motive (λ z → Le (snd (step s1 (other s1))) z) in
               reward-le-max s1 (other s1),
               concrete-inv-dominates-from other (fst (step s1 (other s1)))
                 (next-phase phi) (fst (step s2 (policy-at phi s2)))
                 (concrete-inv-step phi s2 h2))

        def concrete-init-dominates-all : evidence
            Π (+ other : Π (+ s : State) → Action) → Π (+ s : State) → Π (_ : InBox init-box s) →
            Dom Nat Le (concreteReturns other s) (concreteReturnsAt 0 s) :=
          λ (+ other : Π (+ s : State) → Action) → λ (+ s : State) → λ (hi : InBox init-box s) →
            concrete-inv-dominates-from other s 0 s (concrete-init-in-inv s hi)

        def concrete-init-dominates-sum : evidence
            Π (+ other : Π (+ s : State) → Action) → Π (+ s : State) → Π (N : Nat) → Π (_ : InBox init-box s) →
            Le (partialSumNat N (concreteReturns other s)) (partialSumNat N (concreteReturnsAt 0 s)) :=
          λ (+ other : Π (+ s : State) → Action) → λ (+ s : State) → λ (N : Nat) → λ (hi : InBox init-box s) →
            partialSumNat-dom-mono N (concreteReturns other s) (concreteReturnsAt 0 s)
              (concrete-init-dominates-all other s hi)
        """
        |> String.trim_trailing()
      else
        ""
      end

    """
    -- ---------------------------------------------------------------------------
    -- 5. Concrete Safety, Potential Progress, Period & Horizon Lower Bounds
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

    def rollout-state : evidence Π (n : Nat) → Π (+ phi : Nat) → Π (+ s : State) → State :=
      λ (n : Nat) →
        match n motive (λ _ → Π (+ phi : Nat) → Π (+ s : State) → State)
          | 0 => λ (+ _ : Nat) → λ (+ s : State) → s
          | suc m => λ (+ phi : Nat) → λ (+ s : State) →
              rollout-state m (next-phase phi) (fst (step s (policy-at phi s)))

    def rollout-phase : evidence Π (n : Nat) → Π (+ phi : Nat) → Nat :=
      λ (n : Nat) →
        match n motive (λ _ → Π (+ phi : Nat) → Nat)
          | 0 => λ (+ phi : Nat) → phi
          | suc m => λ (+ phi : Nat) → rollout-phase m (next-phase phi)

    def rollout-return : evidence Π (n : Nat) → Π (+ phi : Nat) → Π (+ s : State) → Nat :=
      λ (n : Nat) →
        match n motive (λ _ → Π (+ phi : Nat) → Π (+ s : State) → Nat)
          | 0 => λ (+ _ : Nat) → λ (+ _ : State) → 0
          | suc m => λ (+ phi : Nat) → λ (+ s : State) →
              plus (snd (step s (policy-at phi s)))
                   (rollout-return m (next-phase phi) (fst (step s (policy-at phi s))))

    def concrete-inv-safe : evidence
        Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) → InBox safe-box s :=
      λ (+ phi : Nat) → λ (+ s : State) →
    #{indent_lines(safe_body, 4)}

    def concrete-inv-step-both : evidence
        Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
        InTree (inv-tree-at (next-phase phi)) (fst (step s (policy-at phi s))) ×
        Le (plus cert-rate-num (tree-pot (inv-tree-at phi) s))
           (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                 (tree-pot (inv-tree-at (next-phase phi)) (fst (step s (policy-at phi s))))) :=
      λ (+ phi : Nat) → λ (+ s : State) →
    #{indent_lines(step_prog_body, 4)}

    def concrete-inv-step : evidence
        Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
        InTree (inv-tree-at (next-phase phi)) (fst (step s (policy-at phi s))) :=
      λ (+ phi : Nat) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
        let (hstep, _) = concrete-inv-step-both phi s h in hstep

    def concrete-inv-step-progress : evidence
        Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
        Le (plus cert-rate-num (tree-pot (inv-tree-at phi) s))
           (plus (times cert-rate-den (snd (step s (policy-at phi s))))
                 (tree-pot (inv-tree-at (next-phase phi)) (fst (step s (policy-at phi s))))) :=
      λ (+ phi : Nat) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
        let (_, hprog) = concrete-inv-step-both phi s h in hprog

    def concrete-inv-pot-le-max : evidence
        Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
        Le (tree-pot (inv-tree-at phi) s) cert-phi-max :=
      λ (+ phi : Nat) → λ (+ s : State) →
    #{indent_lines(pot_max_body, 4)}

    def concrete-inv-forever : evidence
        Π (n : Nat) → Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
        InTree (inv-tree-at (rollout-phase n phi)) (rollout-state n phi s) :=
      λ (n : Nat) →
        match n motive (λ (k : Nat) → Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
          InTree (inv-tree-at (rollout-phase k phi)) (rollout-state k phi s))
          | 0 => λ (+ phi : Nat) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) → h
          | suc m => λ (+ phi : Nat) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
              concrete-inv-forever m (next-phase phi) (fst (step s (policy-at phi s)))
                (concrete-inv-step phi s h)

    def concrete-init-in-inv : evidence
        Π (+ s : State) → Π (_ : InBox init-box s) → InTree (inv-tree-at 0) s :=
      λ (+ s : State) → λ (hi : InBox init-box s) →
        let (ht, _) = c-box-phi-ge-sound inv-tree-0 init-box 0 s hi cegar-init-covered in ht

    def concrete-init-survives : evidence
        Π (n : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
        InBox safe-box (rollout-state n 0 s) :=
      λ (n : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
        concrete-inv-safe (rollout-phase n 0) (rollout-state n 0 s)
          (concrete-inv-forever n 0 s (concrete-init-in-inv s hi))

    def concrete-inv-progress-bound : evidence
        Π (n : Nat) → Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
        Le (plus (times cert-rate-num n) (tree-pot (inv-tree-at phi) s))
           (plus (times cert-rate-den (rollout-return n phi s))
                 (tree-pot (inv-tree-at (rollout-phase n phi)) (rollout-state n phi s))) :=
      λ (n : Nat) →
        match n motive (λ (k : Nat) → Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
          Le (plus (times cert-rate-num k) (tree-pot (inv-tree-at phi) s))
             (plus (times cert-rate-den (rollout-return k phi s))
                   (tree-pot (inv-tree-at (rollout-phase k phi)) (rollout-state k phi s))))
          | 0 => λ (+ phi : Nat) → λ (+ s : State) → λ (_ : InTree (inv-tree-at phi) s) →
              le-refl (tree-pot (inv-tree-at phi) s)
          | suc m => λ (+ phi : Nat) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
              let (hstep, hprog) = concrete-inv-step-both phi s h in
              c-potential-combine cert-rate-num cert-rate-den m
                (tree-pot (inv-tree-at phi) s)
                (tree-pot (inv-tree-at (next-phase phi)) (fst (step s (policy-at phi s))))
                (tree-pot (inv-tree-at (rollout-phase m (next-phase phi))) (rollout-state m (next-phase phi) (fst (step s (policy-at phi s)))))
                (snd (step s (policy-at phi s)))
                (rollout-return m (next-phase phi) (fst (step s (policy-at phi s))))
                hprog
                (concrete-inv-progress-bound m (next-phase phi) (fst (step s (policy-at phi s))) hstep)

    def concrete-init-return-bound : evidence
        Π (n : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
        Le (times cert-rate-num n)
           (plus (times cert-rate-den (rollout-return n 0 s)) cert-phi-max) :=
      λ (n : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
        let (h0, h1) = c-in-tree-copy (inv-tree-at 0) s (concrete-init-in-inv s hi) in
        le-trans (times cert-rate-num n)
          (plus (times cert-rate-num n) (tree-pot (inv-tree-at 0) s))
          (plus (times cert-rate-den (rollout-return n 0 s)) cert-phi-max)
          (le-plus-left (times cert-rate-num n) (tree-pot (inv-tree-at 0) s))
          (le-trans
            (plus (times cert-rate-num n) (tree-pot (inv-tree-at 0) s))
            (plus (times cert-rate-den (rollout-return n 0 s))
                  (tree-pot (inv-tree-at (rollout-phase n 0)) (rollout-state n 0 s)))
            (plus (times cert-rate-den (rollout-return n 0 s)) cert-phi-max)
            (concrete-inv-progress-bound n 0 s h0)
            (plus-mono-right
              (tree-pot (inv-tree-at (rollout-phase n 0)) (rollout-state n 0 s))
              cert-phi-max
              (times cert-rate-den (rollout-return n 0 s))
              (concrete-inv-pot-le-max (rollout-phase n 0) (rollout-state n 0 s)
                (concrete-inv-forever n 0 s h1))))

    def concrete-init-period-progress : evidence
        Π (k : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
        Le (times cert-rate-num (times policy-period k))
           (plus (times cert-rate-den (rollout-return (times policy-period k) 0 s)) cert-phi-max) :=
      λ (k : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
        concrete-init-return-bound (times policy-period k) s hi

    def concrete-cert-rate-exceeds-target : evidence
        Le (times #{target_num_term} cert-rate-den) (times cert-rate-num #{target_den_term}) := tt

    #{positive_net_def}

    def concrete-init-horizon-net-progress : evidence
        Π (+ s : State) → Π (_ : InBox init-box s) →
        Le (minus (times cert-rate-num horizon) cert-phi-max)
           (times cert-rate-den (rollout-return horizon 0 s)) :=
      λ (+ s : State) → λ (hi : InBox init-box s) →
        rewrite (sym Nat
                   (minus (plus (times cert-rate-den (rollout-return horizon 0 s)) cert-phi-max) cert-phi-max)
                   (times cert-rate-den (rollout-return horizon 0 s))
                   (c-minus-add-right (times cert-rate-den (rollout-return horizon 0 s)) cert-phi-max))
          motive (λ z → Le (minus (times cert-rate-num horizon) cert-phi-max) z) in
        c-minus-mono-left cert-phi-max
          (times cert-rate-num horizon)
          (plus (times cert-rate-den (rollout-return horizon 0 s)) cert-phi-max)
          (concrete-init-return-bound horizon s hi)

    #{horizon_strict_def}

    #{min_pos_periods_defs}#{survival_dominance_defs}
    """
    |> String.trim_trailing()
  end

  # ---------------------------------------------------------------------------
  # 6. CSH-RL (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
  #    Finite Abstraction, Quotient Homomorphism, Optimality & Transfer
  # ---------------------------------------------------------------------------

  defp build_cshrl_section(host, policy_prog, cegar) do
    period = cegar.period

    cond do
      is_nil(cegar.out_witness) ->
        {:error,
         "cannot certify CSH-RL abstraction (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1): no concrete witness state found outside inv-tree"}

      map_size(cegar.witnesses) == 0 ->
        {:error,
         "cannot certify CSH-RL abstraction (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1): no concrete witness state found inside inv-tree"}

      true ->
        build_cshrl_checked(host, policy_prog, cegar, period)
    end
  end

  defp build_cshrl_checked(host, policy_prog, cegar, period) do
    # Check if every phase 0..P-1 has at least one witnessed action, and whether
    # the policy is phase-pure (1 action per phase) or state-dependent.
    phase_entries =
      Enum.flat_map(0..(period - 1), fn phi ->
        cegar.witnesses
        |> Enum.filter(fn {{ph, _act}, _coords} -> ph == phi end)
        |> Enum.sort_by(fn {{_ph, act}, _coords} -> act end)
        |> Enum.map(fn {{^phi, act}, coords} -> {phi, act, coords} end)
      end)

    by_phase = Enum.group_by(phase_entries, &elem(&1, 0))
    all_phases_covered? = Enum.all?(0..(period - 1), &Map.has_key?(by_phase, &1))
    phase_pure? = Cegar.policy_used_dims(policy_prog) == []

    if not all_phases_covered? do
      {:error,
       "cannot certify CSH-RL abstraction (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1): some phase has no witnessed state in inv-tree"}
    else
      if phase_pure? do
        build_cshrl_phase_pure(host, policy_prog, cegar, period, by_phase)
      else
        build_cshrl_general(host, policy_prog, cegar, period, phase_entries, by_phase)
      end
    end
  end

  defp build_cshrl_phase_pure(host, policy_prog, cegar, period, by_phase) do
    # One safe AbsState constructor per phase: absPhase-0 .. absPhase-(P-1) + absOut.
    entries =
      Enum.map(0..(period - 1), fn phi ->
        [{^phi, act, coords}] = Map.fetch!(by_phase, phi)
        {phi, "absPhase-#{phi}", act, coords}
      end)

    default_act = elem(hd(entries), 2)
    out_state = "(mk-state #{Features.muro_nlist(cegar.out_witness)})"

    abs_ctors =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} -> "  #{cname} : AbsState" end)

    project_body =
      render_nat_dispatch(
        "phi",
        period,
        "AbsState",
        fn k ->
          cname = "absPhase-#{k}"

          "(match (in-tree-bool inv-tree-#{k} s) motive (λ _ → AbsState) | true => #{cname} | false => absOut)"
        end,
        "absOut"
      )

    embed_arms =
      Enum.map_join(entries, "\n", fn {phi, cname, _act, coords} ->
        "      | #{cname} => (#{phi}, mk-state #{Features.muro_nlist(coords)})"
      end)

    abs_policy_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, act, _coords} ->
        "      | #{cname} => #{act}"
      end)

    abs_reward_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => cert-rate-num"
      end)

    abs_section_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => refl"
      end)

    policy_factor_body =
      render_nat_dispatch_dep_var(
        "phi",
        period,
        "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → {absPolicy (project k s) ≡ policy-at k s : Action}",
        fn k ->
          cname = "absPhase-#{k}"

          "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absPolicy (match fl motive (λ _ → AbsState) | true => #{cname} | false => absOut) ≡ policy-at #{k} s : Action}) in refl"
        end,
        fn k_expr ->
          "λ (h : Empty) → matchEmpty h motive (λ _ → {absPolicy absOut ≡ policy-at #{k_expr} s : Action})"
        end
      )

    abs_to_q_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => qSafe"
      end)

    abs_move_arms =
      Enum.map_join(entries, "\n", fn {phi, cname, act, _coords} ->
        nxt_cname = "absPhase-#{rem(phi + 1, period)}"

        """
              | #{cname} =>
                  (match (c-action-eq a #{act}) motive (λ _ → AbsState)
                    | true => #{nxt_cname}
                    | false => absOut)
        """
        |> String.trim_trailing()
      end)

    abs_homo_trans_arms =
      Enum.map_join(entries, "\n", fn {phi, cname, act, _coords} ->
        nxt_cname = "absPhase-#{rem(phi + 1, period)}"

        """
              | #{cname} =>
                  (match (c-action-eq a #{act}) motive (λ (fl : Bool) →
                     {absToQ (match fl motive (λ _ → AbsState) | true => #{nxt_cname} | false => absOut)
                      ≡ qMove qSafe (match fl motive (λ _ → QAction) | true => qFollow | false => qDeviate) : QState})
                    | true => refl
                    | false => refl)
        """
        |> String.trim_trailing()
      end)

    abs_homo_reward_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => refl"
      end)

    proj_safe_helper_body =
      render_nat_dispatch_dep(
        "phi",
        period,
        "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → {absToQ (project k s) ≡ qSafe : QState}",
        fn k ->
          cname = "absPhase-#{k}"

          "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absToQ (match fl motive (λ _ → AbsState) | true => #{cname} | false => absOut) ≡ qSafe : QState}) in refl"
        end,
        "λ (h : Empty) → matchEmpty h motive (λ _ → {qFail ≡ qSafe : QState})"
      )

    render_cshrl_template(
      host,
      policy_prog,
      abs_ctors,
      project_body,
      embed_arms,
      out_state,
      abs_policy_arms,
      default_act,
      abs_reward_arms,
      abs_section_arms,
      policy_factor_body,
      abs_to_q_arms,
      abs_move_arms,
      abs_homo_trans_arms,
      abs_homo_reward_arms,
      proj_safe_helper_body
    )
  end

  defp build_cshrl_general(host, policy_prog, cegar, period, phase_entries, by_phase) do
    # For state-dependent graded policies (e.g., linear + oscillator), create one
    # AbsState constructor per witnessed (phi, act) pair.
    indexed =
      phase_entries
      |> Enum.with_index()
      |> Enum.map(fn {{phi, act, coords}, idx} -> {phi, "absSafe-#{idx}", act, coords} end)

    by_phi_act = Map.new(indexed, fn {phi, cname, act, _} -> {{phi, act}, cname} end)

    first_of_phi =
      Map.new(0..(period - 1), fn phi ->
        {^phi, act, _} = hd(Map.fetch!(by_phase, phi))
        {phi, Map.fetch!(by_phi_act, {phi, act})}
      end)

    default_act = elem(hd(indexed), 2)
    out_state = "(mk-state #{Features.muro_nlist(cegar.out_witness)})"

    abs_ctors =
      Enum.map_join(indexed, "\n", fn {_phi, cname, _act, _coords} -> "  #{cname} : AbsState" end)

    # Verify every syntactic action combination of policy_prog at each phase is witnessed.
    syntactic_acts = syntactic_actions_of(policy_prog)

    unwitnessed? =
      Enum.any?(0..(period - 1), fn phi ->
        Enum.any?(syntactic_acts, &(not Map.has_key?(by_phi_act, {phi, &1})))
      end)

    if unwitnessed? do
      {:error,
       "cannot certify CSH-RL abstraction (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1): some (phase, action) branch lacks a concrete witness"}
    else
      extra_abs_defs =
        Enum.map_join(0..(period - 1), "\n\n", fn k ->
          act_match =
            render_action_match(host.action_spec, "a", fn _ -> "AbsState" end, fn act_key ->
              Map.get(by_phi_act, {k, act_key}, "absOut")
            end)

          """
          def abs-of-action-#{k} : evidence Π (a : Action) → AbsState :=
            λ (a : Action) → #{act_match}
          """
          |> String.trim_trailing()
        end)

      # Project dispatches on phi and policy-at phi s.
      project_body =
        render_nat_dispatch(
          "phi",
          period,
          "AbsState",
          fn k ->
            "(match (in-tree-bool inv-tree-#{k} s) motive (λ _ → AbsState) | true => abs-of-action-#{k} (policy-at #{k} s) | false => absOut)"
          end,
          "absOut"
        )

      embed_arms =
        Enum.map_join(indexed, "\n", fn {phi, cname, _act, coords} ->
          "      | #{cname} => (#{phi}, mk-state #{Features.muro_nlist(coords)})"
        end)

      abs_policy_arms =
        Enum.map_join(indexed, "\n", fn {_phi, cname, act, _coords} ->
          "      | #{cname} => #{act}"
        end)

      abs_reward_arms =
        Enum.map_join(indexed, "\n", fn {_phi, cname, _act, _coords} ->
          "      | #{cname} => cert-rate-num"
        end)

      abs_section_arms =
        Enum.map_join(indexed, "\n", fn {_phi, cname, _act, _coords} ->
          "      | #{cname} => refl"
        end)

      # When all syntactic actions of policy_prog at phase k are witnessed,
      # policy-factors-through-abs and proj-safe follow directly by matching policy-at k s!
      all_actions_witnessed_at_all_phases? =
        Enum.all?(0..(period - 1), fn phi ->
          Enum.all?(host.actions, &Map.has_key?(by_phi_act, {phi, &1}))
        end)

      if not all_actions_witnessed_at_all_phases? do
        # Check syntactic actions per phase via direct branch elimination on the policy AST.
        {:ok, {pf_arms, ps_arms}} =
          build_state_dep_factor_proofs(host, policy_prog, period, by_phi_act)

        policy_factor_body =
          render_nat_dispatch_dep_var(
            "phi",
            period,
            "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → {absPolicy (project k s) ≡ policy-at k s : Action}",
            fn k -> Map.fetch!(pf_arms, k) end,
            fn k_expr ->
              "λ (h : Empty) → matchEmpty h motive (λ _ → {absPolicy absOut ≡ policy-at #{k_expr} s : Action})"
            end
          )

        proj_safe_helper_body =
          render_nat_dispatch_dep(
            "phi",
            period,
            "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → {absToQ (project k s) ≡ qSafe : QState}",
            fn k -> Map.fetch!(ps_arms, k) end,
            "λ (h : Empty) → matchEmpty h motive (λ _ → {qFail ≡ qSafe : QState})"
          )

        abs_to_q_arms =
          Enum.map_join(indexed, "\n", fn {_phi, cname, _act, _coords} ->
            "      | #{cname} => qSafe"
          end)

        abs_move_arms =
          Enum.map_join(indexed, "\n", fn {phi, cname, act, _coords} ->
            nxt_cname = Map.fetch!(first_of_phi, rem(phi + 1, period))

            """
                  | #{cname} =>
                      (match (c-action-eq a #{act}) motive (λ _ → AbsState)
                        | true => #{nxt_cname}
                        | false => absOut)
            """
            |> String.trim_trailing()
          end)

        abs_homo_trans_arms =
          Enum.map_join(indexed, "\n", fn {phi, cname, act, _coords} ->
            nxt_cname = Map.fetch!(first_of_phi, rem(phi + 1, period))

            """
                  | #{cname} =>
                      (match (c-action-eq a #{act}) motive (λ (fl : Bool) →
                         {absToQ (match fl motive (λ _ → AbsState) | true => #{nxt_cname} | false => absOut)
                          ≡ qMove qSafe (match fl motive (λ _ → QAction) | true => qFollow | false => qDeviate) : QState})
                        | true => refl
                        | false => refl)
            """
            |> String.trim_trailing()
          end)

        abs_homo_reward_arms =
          Enum.map_join(indexed, "\n", fn {_phi, cname, _act, _coords} ->
            "      | #{cname} => refl"
          end)

        render_cshrl_template(
          host,
          policy_prog,
          abs_ctors,
          project_body,
          embed_arms,
          out_state,
          abs_policy_arms,
          default_act,
          abs_reward_arms,
          abs_section_arms,
          policy_factor_body,
          abs_to_q_arms,
          abs_move_arms,
          abs_homo_trans_arms,
          abs_homo_reward_arms,
          proj_safe_helper_body,
          extra_abs_defs
        )
      else
        policy_factor_body =
          render_nat_dispatch_dep_var(
            "phi",
            period,
            "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → {absPolicy (project k s) ≡ policy-at k s : Action}",
            fn k ->
              pf_match =
                render_action_match(
                  host.action_spec,
                  "(policy-at #{k} s)",
                  fn a_var ->
                    "{absPolicy (abs-of-action-#{k} #{a_var}) ≡ #{a_var} : Action}"
                  end,
                  fn _act_key -> "refl" end
                )

              "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absPolicy (match fl motive (λ _ → AbsState) | true => abs-of-action-#{k} (policy-at #{k} s) | false => absOut) ≡ policy-at #{k} s : Action}) in #{pf_match}"
            end,
            fn k_expr ->
              "λ (h : Empty) → matchEmpty h motive (λ _ → {absPolicy absOut ≡ policy-at #{k_expr} s : Action})"
            end
          )

        proj_safe_helper_body =
          render_nat_dispatch_dep(
            "phi",
            period,
            "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → {absToQ (project k s) ≡ qSafe : QState}",
            fn k ->
              ps_match =
                render_action_match(
                  host.action_spec,
                  "(policy-at #{k} s)",
                  fn a_var ->
                    "{absToQ (abs-of-action-#{k} #{a_var}) ≡ qSafe : QState}"
                  end,
                  fn _act_key -> "refl" end
                )

              "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absToQ (match fl motive (λ _ → AbsState) | true => abs-of-action-#{k} (policy-at #{k} s) | false => absOut) ≡ qSafe : QState}) in #{ps_match}"
            end,
            "λ (h : Empty) → matchEmpty h motive (λ _ → {qFail ≡ qSafe : QState})"
          )

        abs_to_q_arms =
          Enum.map_join(indexed, "\n", fn {_phi, cname, _act, _coords} ->
            "      | #{cname} => qSafe"
          end)

        abs_move_arms =
          Enum.map_join(indexed, "\n", fn {phi, cname, act, _coords} ->
            nxt_cname = Map.fetch!(first_of_phi, rem(phi + 1, period))

            """
                  | #{cname} =>
                      (match (c-action-eq a #{act}) motive (λ _ → AbsState)
                        | true => #{nxt_cname}
                        | false => absOut)
            """
            |> String.trim_trailing()
          end)

        abs_homo_trans_arms =
          Enum.map_join(indexed, "\n", fn {phi, cname, act, _coords} ->
            nxt_cname = Map.fetch!(first_of_phi, rem(phi + 1, period))

            """
                  | #{cname} =>
                      (match (c-action-eq a #{act}) motive (λ (fl : Bool) →
                         {absToQ (match fl motive (λ _ → AbsState) | true => #{nxt_cname} | false => absOut)
                          ≡ qMove qSafe (match fl motive (λ _ → QAction) | true => qFollow | false => qDeviate) : QState})
                        | true => refl
                        | false => refl)
            """
            |> String.trim_trailing()
          end)

        abs_homo_reward_arms =
          Enum.map_join(indexed, "\n", fn {_phi, cname, _act, _coords} ->
            "      | #{cname} => refl"
          end)

        render_cshrl_template(
          host,
          policy_prog,
          abs_ctors,
          project_body,
          embed_arms,
          out_state,
          abs_policy_arms,
          default_act,
          abs_reward_arms,
          abs_section_arms,
          policy_factor_body,
          abs_to_q_arms,
          abs_move_arms,
          abs_homo_trans_arms,
          abs_homo_reward_arms,
          proj_safe_helper_body,
          extra_abs_defs
        )
      end
    end
  end

  defp syntactic_actions_of({:periodic, inner, _p}), do: syntactic_actions_of(inner)

  defp syntactic_actions_of({:factored, ctor, axis_progs, _p}) do
    axis_vals = Enum.map(axis_progs, &syntactic_leaf_vals/1)

    axis_vals
    |> Enum.reduce([[]], fn vals, acc ->
      for prefix <- acc, v <- vals, do: prefix ++ [v]
    end)
    |> Enum.map(fn combo -> "(#{ctor} #{Enum.join(combo, " ")})" end)
    |> Enum.uniq()
  end

  defp syntactic_actions_of(prog), do: syntactic_leaf_vals(prog) |> Enum.uniq()

  defp syntactic_leaf_vals({:action, a}), do: [a]

  defp syntactic_leaf_vals({:branch, _p, tb, fb}),
    do: syntactic_leaf_vals(tb) ++ syntactic_leaf_vals(fb)

  defp build_state_dep_factor_proofs(host, policy_prog, period, _by_phi_act) do
    pf_arms =
      Map.new(0..(period - 1), fn k ->
        pf_body =
          build_policy_branch_refl_proof(host.action_spec, policy_prog, k, fn a_expr ->
            "{absPolicy (abs-of-action-#{k} #{a_expr}) ≡ #{a_expr} : Action}"
          end)

        {k,
         "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absPolicy (match fl motive (λ _ → AbsState) | true => abs-of-action-#{k} (policy-at #{k} s) | false => absOut) ≡ policy-at #{k} s : Action}) in #{pf_body}"}
      end)

    ps_arms =
      Map.new(0..(period - 1), fn k ->
        ps_body =
          build_policy_branch_refl_proof(host.action_spec, policy_prog, k, fn a_expr ->
            "{absToQ (abs-of-action-#{k} #{a_expr}) ≡ qSafe : QState}"
          end)

        {k,
         "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absToQ (match fl motive (λ _ → AbsState) | true => abs-of-action-#{k} (policy-at #{k} s) | false => absOut) ≡ qSafe : QState}) in #{ps_body}"}
      end)

    {:ok, {pf_arms, ps_arms}}
  end

  defp build_policy_branch_refl_proof(
         %{kind: :factored, ctor: ctor, axes: axes},
         {:factored, ctor, axis_progs, _p},
         phi,
         goal_fn
       ) do
    build_factored_refl_walk(axes, axis_progs, 0, ctor, [], phi, goal_fn)
  end

  defp build_policy_branch_refl_proof(_spec, pol, phi, goal_fn) do
    inner =
      case pol do
        {:periodic, p, _} -> p
        other -> other
      end

    build_single_refl_walk("Action", inner, phi, goal_fn)
  end

  defp build_factored_refl_walk(axes, axis_progs, idx, ctor, chosen, phi, goal_fn) do
    %{type: ty} = Enum.at(axes, idx)
    prog = Enum.at(axis_progs, idx)
    rest = Enum.drop(axes, idx + 1)

    rem_calls =
      axes
      |> Enum.with_index()
      |> Enum.drop(idx + 1)
      |> Enum.map(fn {%{type: rty}, ridx} ->
        rn = pp_names(rty)
        "(#{rn.eval} axis-prog-#{ridx} #{phi} s)"
      end)

    wrap_goal = fn val_expr ->
      act_expr = "(#{ctor} #{Enum.join(chosen ++ [val_expr] ++ rem_calls, " ")})"
      goal_fn.(act_expr)
    end

    walk_axis_refl(ty, prog, phi, wrap_goal, fn val ->
      if rest == [] do
        "refl"
      else
        build_factored_refl_walk(axes, axis_progs, idx + 1, ctor, chosen ++ [val], phi, goal_fn)
      end
    end)
  end

  defp walk_axis_refl(_ty, {:action, val}, _phi, _wrap_goal, cont), do: cont.(val)

  defp walk_axis_refl(ty, {:branch, pred, tb, fb}, phi, wrap_goal, cont) do
    n = pp_names(ty)
    p_str = Book.render_pred(pred)
    tb_str = render_poly_policy_prog(tb, ty)
    fb_str = render_poly_policy_prog(fb, ty)
    pt = walk_axis_refl(ty, tb, phi, wrap_goal, cont)
    pf = walk_axis_refl(ty, fb, phi, wrap_goal, cont)

    expr =
      "(match b motive (λ _ → #{ty}) | true => #{n.eval} #{tb_str} #{phi} s | false => #{n.eval} #{fb_str} #{phi} s)"

    "(match (eval #{p_str} #{phi} s) motive (λ (b : Bool) → #{wrap_goal.(expr)}) | true => #{pt} | false => #{pf})"
  end

  defp build_single_refl_walk(_ty, {:action, _val}, _phi, _goal_fn), do: "refl"

  defp build_single_refl_walk(ty, {:branch, pred, tb, fb}, phi, goal_fn) do
    n = pp_names(ty)
    p_str = Book.render_pred(pred)
    tb_str = render_poly_policy_prog(tb, ty)
    fb_str = render_poly_policy_prog(fb, ty)
    pt = build_single_refl_walk(ty, tb, phi, goal_fn)
    pf = build_single_refl_walk(ty, fb, phi, goal_fn)

    expr =
      "(match b motive (λ _ → #{ty}) | true => #{n.eval} #{tb_str} #{phi} s | false => #{n.eval} #{fb_str} #{phi} s)"

    "(match (eval #{p_str} #{phi} s) motive (λ (b : Bool) → #{goal_fn.(expr)}) | true => #{pt} | false => #{pf})"
  end

  defp render_cshrl_template(
         host,
         _policy_prog,
         abs_ctors,
         project_body,
         embed_arms,
         out_state,
         abs_policy_arms,
         default_act,
         abs_reward_arms,
         abs_section_arms,
         policy_factor_body,
         abs_to_q_arms,
         abs_move_arms,
         abs_homo_trans_arms,
         abs_homo_reward_arms,
         proj_safe_helper_body,
         extra_abs_defs \\ ""
       ) do
    actions = host.actions
    action_eq_defs = build_action_eq_defs(host.action_spec)

    policy_correct_body =
      render_action_match(
        host.action_spec,
        "(absPolicy s)",
        fn a_var ->
          "{(match (c-action-eq #{a_var} #{a_var}) motive (λ _ → QAction) | true => qFollow | false => qDeviate) ≡ qFollow : QAction}"
        end,
        fn _act_key -> "refl" end
      )

    abs_solve_suc =
      fold_max_expr(Enum.map(actions, fn a -> "(absSolve m (absMove s #{a}))" end))

    abs_homo_solve_eq = build_abs_homo_solve_eq(host.action_spec, actions)

    section =
      """
      -- ---------------------------------------------------------------------------
      -- 6. CSH-RL Finite Abstraction, Quotient Homomorphism, Optimality & Transfer
      --    (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
      --
      -- Proof boundary note: AbsState is the rate-certified finite abstraction
      -- induced by the CEGAR per-phase invariant inv-tree-at (reward cert-rate-num
      -- on certified safe phase states, 0 on absOut). Optimality and dominance
      -- theorems below are formally proved on this finite abstraction AbsState,
      -- and concrete-init-tracks-abs-return formally links concrete rollout
      -- returns from init-box to the abstract return stream (modulo cert-phi-max).
      -- Global optimality over all arbitrary concrete policies on continuous
      -- dynamics is NOT claimed.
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
            | cleaf b _ => c-in-box-at-bool 0 b s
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
          Π (t : CellTree) → Π (+ s : State) → Π (_ : InTree t s) → {in-tree-bool t s ≡ true : Bool} :=
        λ (t : CellTree) →
          match t motive (λ (tr : CellTree) → Π (+ s : State) →
            Π (_ : InTree tr s) → {in-tree-bool tr s ≡ true : Bool})
            | cleaf b _ => λ (+ s : State) → λ (hb : InBox b s) → c-in-box-at-bool-of-in b 0 s hb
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

      data AbsState : Type where
      #{abs_ctors}
        absOut : AbsState
      #{if extra_abs_defs == "", do: "", else: "\n" <> extra_abs_defs <> "\n"}
      def project : evidence Π (+ phi : Nat) → Π (+ s : State) → AbsState :=
        λ (+ phi : Nat) → λ (+ s : State) →
      #{indent_lines(project_body, 4)}

      def embed : evidence Π (+ q : AbsState) → Nat × State :=
        λ (+ q : AbsState) →
          match q motive (λ _ → Nat × State)
      #{embed_arms}
            | absOut => (0, #{out_state})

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

      def abs-section : evidence Π (q : AbsState) → {project (fst (embed q)) (snd (embed q)) ≡ q : AbsState} :=
        λ (q : AbsState) →
          match q motive (λ (x : AbsState) → {project (fst (embed x)) (snd (embed x)) ≡ x : AbsState})
      #{abs_section_arms}
            | absOut => refl

      def policy-factors-through-abs : evidence
          Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
          {absPolicy (project phi s) ≡ policy-at phi s : Action} :=
        λ (+ phi : Nat) → λ (+ s : State) →
      #{indent_lines(policy_factor_body, 4)}

      data QState : Type where
        qSafe : QState
        qFail : QState

      data QAction : Type where
        qFollow  : QAction
        qDeviate : QAction

      def qReward : evidence Π (q : QState) → Nat :=
        λ (q : QState) → match q motive (λ _ → Nat) | qSafe => cert-rate-num | qFail => 0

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

      def qActionAt : evidence Π (+ q : QState) → Π (+ a : QAction) → Π (n : Nat) → Nat :=
        λ (+ q : QState) → λ (+ a : QAction) → λ (n : Nat) →
          match n motive (λ _ → Nat)
            | 0 => qReward q
            | suc m => qSolve m (qMove q a)

      def qActionValue : evidence Π (+ q : QState) → Π (+ a : QAction) → Stream Nat :=
        λ (+ q : QState) → λ (+ a : QAction) → tabulate Nat (λ (n : Nat) → qActionAt q a n) 0

      def qStateRank : evidence Π (q : QState) → Nat :=
        λ (q : QState) → match q motive (λ _ → Nat) | qSafe => 1 | qFail => 0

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
                (match q2 motive (λ (s2 : QState) → Π (_ : Le 1 (qStateRank s2)) → Le cert-rate-num (qReward s2))
                  | qSafe => λ (_ : Unit) → le-refl cert-rate-num
                  | qFail => λ (h : Empty) → matchEmpty h motive (λ _ → Le cert-rate-num 0))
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

      def absToQ : evidence Π (+ s : AbsState) → QState :=
        λ (+ s : AbsState) →
          match s motive (λ _ → QState)
      #{abs_to_q_arms}
            | absOut => qFail

      #{action_eq_defs}

      def absActToQ : evidence Π (+ s : AbsState) → Π (+ a : Action) → QAction :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          match (c-action-eq a (absPolicy s)) motive (λ _ → QAction)
            | true => qFollow
            | false => qDeviate

      def absMove : evidence Π (+ s : AbsState) → Π (+ a : Action) → AbsState :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          match s motive (λ _ → AbsState)
      #{abs_move_arms}
            | absOut => absOut

      def abs-homo-trans : evidence
          Π (+ s : AbsState) → Π (+ a : Action) →
          {absToQ (absMove s a) ≡ qMove (absToQ s) (absActToQ s a) : QState} :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          match s motive (λ (st : AbsState) →
            {absToQ (absMove st a) ≡ qMove (absToQ st) (absActToQ st a) : QState})
      #{abs_homo_trans_arms}
            | absOut => refl

      def abs-homo-reward : evidence Π (+ s : AbsState) → {absReward s ≡ qReward (absToQ s) : Nat} :=
        λ (+ s : AbsState) →
          match s motive (λ (st : AbsState) → {absReward st ≡ qReward (absToQ st) : Nat})
      #{abs_homo_reward_arms}
            | absOut => refl

      def abs-homo-policy-correct : evidence Π (+ s : AbsState) → {absActToQ s (absPolicy s) ≡ qFollow : QAction} :=
        λ (+ s : AbsState) →
          #{policy_correct_body}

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

      def c-inv-proj-safe : evidence
          Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
          {absToQ (project phi s) ≡ qSafe : QState} :=
        λ (+ phi : Nat) → λ (+ s : State) →
      #{indent_lines(proj_safe_helper_body, 4)}

      def concrete-init-proj-safe : evidence
          Π (t : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
          {absToQ (project (rollout-phase t 0) (rollout-state t 0 s)) ≡ qSafe : QState} :=
        λ (t : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
          c-inv-proj-safe (rollout-phase t 0) (rollout-state t 0 s)
            (concrete-inv-forever t 0 s (concrete-init-in-inv s hi))

      def c-abs-qsafe-partial-sum : evidence
          Π (n : Nat) → Π (+ q : AbsState) → Π (_ : {absToQ q ≡ qSafe : QState}) →
          {partialSumNat n (absReturns absPolicy q) ≡ times cert-rate-num n : Nat} :=
        λ (n : Nat) →
          match n motive (λ (k : Nat) → Π (+ q : AbsState) → Π (_ : {absToQ q ≡ qSafe : QState}) →
            {partialSumNat k (absReturns absPolicy q) ≡ times cert-rate-num k : Nat})
            | 0 => λ (+ q : AbsState) → λ (_ : {absToQ q ≡ qSafe : QState}) → refl
            | suc m => λ (+ q : AbsState) → λ (hq : {absToQ q ≡ qSafe : QState}) →
                let (hq1, hq2) = c-eq-copy QState (absToQ q) qSafe hq in
                rewrite (c-eq-trans Nat (absReward q) (qReward (absToQ q)) cert-rate-num
                           (abs-homo-reward q)
                           (rewrite hq1 motive (λ qs → {qReward qs ≡ cert-rate-num : Nat}) in refl))
                  motive (λ z → {plus z (partialSumNat m (absReturns absPolicy (absMove q (absPolicy q))))
                                 ≡ plus cert-rate-num (times cert-rate-num m) : Nat}) in
                cong Nat Nat (λ (z : Nat) → plus cert-rate-num z)
                  (partialSumNat m (absReturns absPolicy (absMove q (absPolicy q))))
                  (times cert-rate-num m)
                  (c-abs-qsafe-partial-sum m (absMove q (absPolicy q))
                    (c-eq-trans QState (absToQ (absMove q (absPolicy q)))
                      (qMove (absToQ q) (absActToQ q (absPolicy q))) qSafe
                      (abs-homo-trans q (absPolicy q))
                      (rewrite hq2 motive (λ qs → {qMove qs (absActToQ q (absPolicy q)) ≡ qSafe : QState}) in
                       rewrite (abs-homo-policy-correct q) motive (λ qa → {qMove qSafe qa ≡ qSafe : QState}) in refl)))

      def concrete-init-tracks-abs-return : evidence
          Π (n : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
          Le (partialSumNat n (absReturns absPolicy (project 0 s)))
             (plus (times cert-rate-den (rollout-return n 0 s)) cert-phi-max) :=
        λ (n : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
          let (hi1, hi2) = c-in-box-at-copy init-box 0 s hi in
          rewrite (c-abs-qsafe-partial-sum n (project 0 s) (concrete-init-proj-safe 0 s hi1))
            motive (λ z → Le z (plus (times cert-rate-den (rollout-return n 0 s)) cert-phi-max)) in
          concrete-init-return-bound n s hi2
      """
      |> String.trim_trailing()

    {:ok, section}
  end

  defp build_action_eq_defs(%{kind: :factored, ctor: ctor, axes: axes}) do
    axis_eq_defs =
      axes
      |> Enum.with_index()
      |> Enum.map_join("\n\n", fn {%{type: ty, ctors: ctors}, idx} ->
        arms =
          Enum.map_join(ctors, "\n", fn a ->
            inner =
              Enum.map_join(ctors, " ", fn b ->
                "| #{b} => #{if a == b, do: "true", else: "false"}"
              end)

            "      | #{a} => (match b motive (λ _ → Bool) #{inner})"
          end)

        """
        def c-eq-axis-#{idx} : evidence Π (a : #{ty}) → Π (b : #{ty}) → Bool :=
          λ (a : #{ty}) → λ (b : #{ty}) →
            match a motive (λ _ → Bool)
        #{arms}
        """
        |> String.trim_trailing()
      end)

    a_vars = Enum.map(0..(length(axes) - 1), &"a#{&1}")
    b_vars = Enum.map(0..(length(axes) - 1), &"b#{&1}")

    conj =
      0..(length(axes) - 1)
      |> Enum.map(fn i -> "(c-eq-axis-#{i} a#{i} b#{i})" end)
      |> fold_and_expr()

    """
    #{axis_eq_defs}

    def c-action-eq : evidence Π (a : Action) → Π (b : Action) → Bool :=
      λ (a : Action) → λ (b : Action) →
        match a motive (λ _ → Bool)
          | #{ctor} #{Enum.join(a_vars, " ")} =>
              (match b motive (λ _ → Bool)
                | #{ctor} #{Enum.join(b_vars, " ")} => #{conj})
    """
    |> String.trim_trailing()
  end

  defp build_action_eq_defs(%{kind: :flat, actions: actions}) do
    arms =
      Enum.map_join(actions, "\n", fn a ->
        inner =
          Enum.map_join(actions, " ", fn b ->
            "| #{b} => #{if a == b, do: "true", else: "false"}"
          end)

        "      | #{a} => (match b motive (λ _ → Bool) #{inner})"
      end)

    """
    def c-action-eq : evidence Π (a : Action) → Π (b : Action) → Bool :=
      λ (a : Action) → λ (b : Action) →
        match a motive (λ _ → Bool)
    #{arms}
    """
    |> String.trim_trailing()
  end

  defp fold_and_expr([single]), do: single
  defp fold_and_expr([head | rest]), do: "(and #{head} #{fold_and_expr(rest)})"

  defp fold_max_expr([single]), do: single
  defp fold_max_expr([head | rest]), do: "(max #{head} #{fold_max_expr(rest)})"

  defp build_abs_homo_solve_eq(action_spec, actions) do
    k = length(actions)
    indexed = Enum.with_index(actions)
    idx_map = Map.new(indexed)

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

    f_expr = "(qSolve m (qMove (absToQ s) qFollow))"
    d_expr = "(qSolve m (qMove (absToQ s) qDeviate))"

    match_body =
      render_action_match(
        action_spec,
        "(absPolicy s)",
        fn p_var ->
          match_terms =
            Enum.map(actions, fn a ->
              "(qSolve m (qMove (absToQ s) (match (c-action-eq #{a} #{p_var}) motive (λ _ → QAction) | true => qFollow | false => qDeviate)))"
            end)

          "{#{fold_max_expr(match_terms)} ≡ max #{f_expr} #{d_expr} : Nat}"
        end,
        fn act_key ->
          i = Map.fetch!(idx_map, act_key)
          prove_max_fold_eq(i, k, f_expr, d_expr)
        end
      )

    """
    def abs-homo-solve-eq : evidence Π (n : Nat) → Π (+ s : AbsState) → {absSolve n s ≡ qSolve n (absToQ s) : Nat} :=
      λ (n : Nat) →
        match n motive (λ (k : Nat) → Π (+ s : AbsState) → {absSolve k s ≡ qSolve k (absToQ s) : Nat})
          | 0 => λ (+ s : AbsState) → abs-homo-reward s
          | suc m => λ (+ s : AbsState) →
    #{rewrites_solve}
    #{rewrites_trans}
              #{match_body}
    """
    |> String.trim_trailing()
  end

  defp prove_max_fold_eq(0, 2, _f, _d), do: "refl"
  defp prove_max_fold_eq(1, 2, f, d), do: "(c-max-comm #{d} #{f})"

  defp prove_max_fold_eq(0, k, f, d) when k >= 3 do
    {tail_expr, tail_proof} = prove_all_d(k - 1, d)
    "(cong Nat Nat (λ (z : Nat) → max #{f} z) #{tail_expr} #{d} #{tail_proof})"
  end

  defp prove_max_fold_eq(i, k, f, d) when i >= 1 and k >= 3 do
    tail_items = for j <- 1..(k - 1), do: if(j == i, do: f, else: d)
    tail_expr = fold_max_expr(tail_items)
    tail_proof = prove_max_fold_eq(i - 1, k - 1, f, d)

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

  # ---------------------------------------------------------------------------
  # 7. Batched GPU WGSL Policy & Phase Kernels with Formal Agreement Proofs
  # ---------------------------------------------------------------------------

  defp build_gpu_section(%{gpu: %{enabled: false}}, _policy_prog, _cegar), do: ""

  defp build_gpu_section(host, policy_prog, cegar) do
    period = cegar.period
    dims = Cegar.policy_used_dims(policy_prog)
    uses_phase? = period > 1 or Cegar.policy_uses_phase?(policy_prog)

    total_inputs = if(uses_phase?, do: 1, else: 0) + length(dims)

    cond do
      total_inputs == 0 or total_inputs > 2 ->
        ""

      not policy_fits_u32?(policy_prog, host.safe_box) ->
        ""

      true ->
        act_u32_map = host.gpu.action_u32

        {act_u32_fn, act_u32_helper} =
          if host.gpu.has_act_to_u32 do
            {"actToU32", ""}
          else
            body =
              render_action_match(host.action_spec, "a", fn _ -> "U32" end, fn act_key ->
                "toU32 #{Map.fetch!(act_u32_map, act_key)}"
              end)

            helper =
              """
              def synthActToU32 : run Π (a : Action) → U32 :=
                λ (a : Action) →
                  #{body}
              """
              |> String.trim_trailing()

            {"synthActToU32", helper}
          end

        var_map = dims |> Enum.with_index() |> Map.new(fn {d, pos} -> {d, "u#{pos}"} end)
        u32_body = render_u32_policy_at(host.action_spec, policy_prog, act_u32_map, var_map)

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

        gmap_lane_def =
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
          """
          |> String.trim_trailing()

        gzip_lane_def =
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
          """
          |> String.trim_trailing()

        osc_u32_helper =
          if uses_phase? do
            """
            def c-osc-u32 : run Π (+ phi : U32) → Π (+ off : U32) → Π (+ wid : U32) → Π (+ per : U32) → WBool :=
              λ (+ phi : U32) → λ (+ off : U32) → λ (+ wid : U32) → λ (+ per : U32) →
                match (lti (addi phi off) per) motive (λ _ → WBool)
                  | wtrue => lti (addi phi off) wid
                  | wfalse => lti (subi (addi phi off) per) wid

            def nextPhaseU32 : run Π (+ phi : U32) → U32 :=
              λ (+ phi : U32) →
                match (lti (addi phi (toU32 1)) (toU32 #{period})) motive (λ _ → U32)
                  | wtrue => addi phi (toU32 1)
                  | wfalse => toU32 0

            def batchNextPhase : run Π (- n : Nat) → Π (phis : Vec U32 n) → Vec U32 n :=
              λ (- n : Nat) → λ (phis : Vec U32 n) →
                gmap U32 U32 n (λ (phi : U32) → nextPhaseU32 phi) phis
            """
            |> String.trim_trailing()
          else
            ""
          end

        phase_agrees =
          if uses_phase? do
            tys =
              Enum.map(0..(period - 1), fn k ->
                "{nextPhaseU32 (toU32 #{k}) ≡ toU32 (next-phase #{k}) : U32}"
              end)

            """
            def next-phase-u32-agrees-all-phases : evidence
                #{fold_prod_type(tys)} :=
              #{fold_pair_expr(List.duplicate("refl", period))}

            def batch-next-phase-lane : evidence
                Π (n : Nat) → Π (phis : Vec U32 n) → Π (i : Fin n) →
                {vlookup U32 n i (batchNextPhase n phis) ≡ nextPhaseU32 (vlookup U32 n i phis) : U32} :=
              λ (n : Nat) → λ (phis : Vec U32 n) → λ (i : Fin n) →
                c-gmap-lane U32 U32 n i (λ (phi : U32) → nextPhaseU32 phi) phis
            """
            |> String.trim_trailing()
          else
            ""
          end

        {policy_run_defs, policy_agrees_defs, extra_lane_helpers} =
          cond do
            uses_phase? and dims == [] ->
              # Pure periodic policy: 1D WGSL kernel over phase `phi : U32`!
              # Symbolic agreement over ALL s : State and ALL phases 0..P-1 holds by refl!
              sym_tys =
                Enum.map(0..(period - 1), fn k ->
                  "{synthPolicyU32 (toU32 #{k}) ≡ #{act_u32_fn} (policy-at #{k} s) : U32}"
                end)

              phase_vec = render_u32_vec(Enum.map(0..(period - 1), fn k -> "(toU32 #{k})" end))

              {_k, witness_coords} =
                cegar.witnesses
                |> Enum.sort_by(fn {{phi, act}, _coords} -> {phi, act} end)
                |> hd()

              witness_s = "(mk-state #{Features.muro_nlist(witness_coords)})"

              exp_vec =
                render_u32_vec(
                  Enum.map(0..(period - 1), fn k ->
                    "(#{act_u32_fn} (policy-at #{k} #{witness_s}))"
                  end)
                )

              {
                """
                def synthPolicyU32 : run Π (+ phi : U32) → U32 :=
                  λ (+ phi : U32) →
                    #{u32_body}

                def batchSynthPolicy : run Π (- n : Nat) → Π (phis : Vec U32 n) → Vec U32 n :=
                  λ (- n : Nat) → λ (phis : Vec U32 n) →
                    gmap U32 U32 n (λ (phi : U32) → synthPolicyU32 phi) phis
                """
                |> String.trim_trailing(),
                """
                def synth-policy-u32-agrees-all-phases : evidence
                    Π (+ s : State) →
                    #{fold_prod_type(sym_tys)} :=
                  λ (+ s : State) →
                    #{fold_pair_expr(List.duplicate("refl", period))}

                def batch-synth-policy-witness-agrees : evidence
                    {batchSynthPolicy #{period} #{phase_vec} ≡ #{exp_vec} : Vec U32 #{period}} :=
                  refl

                def batch-synth-policy-lane : evidence
                    Π (n : Nat) → Π (phis : Vec U32 n) → Π (i : Fin n) →
                    {vlookup U32 n i (batchSynthPolicy n phis) ≡ synthPolicyU32 (vlookup U32 n i phis) : U32} :=
                  λ (n : Nat) → λ (phis : Vec U32 n) → λ (i : Fin n) →
                    c-gmap-lane U32 U32 n i (λ (phi : U32) → synthPolicyU32 phi) phis
                """
                |> String.trim_trailing(),
                [gmap_lane_def]
              }

            uses_phase? and length(dims) == 1 ->
              [d0] = dims
              pts = collect_gpu_witness_points(host, cegar)

              wit_defs =
                if pts == [] do
                  ""
                else
                  k = length(pts)

                  single_tys =
                    Enum.map(pts, fn {phi, coords} ->
                      "{synthPolicyU32 (toU32 #{phi}) (toU32 #{Enum.at(coords, d0)}) ≡ #{act_u32_fn} (policy-at #{phi} (mk-state #{Features.muro_nlist(coords)})) : U32}"
                    end)

                  p_vec = render_u32_vec(Enum.map(pts, fn {phi, _} -> "(toU32 #{phi})" end))

                  u_vec =
                    render_u32_vec(Enum.map(pts, fn {_, c} -> "(toU32 #{Enum.at(c, d0)})" end))

                  exp_vec =
                    render_u32_vec(
                      Enum.map(pts, fn {phi, c} ->
                        "(#{act_u32_fn} (policy-at #{phi} (mk-state #{Features.muro_nlist(c)})))"
                      end)
                    )

                  """
                  def synth-policy-u32-witness-agrees : evidence
                      #{fold_prod_type(single_tys)} :=
                    #{fold_pair_expr(List.duplicate("refl", k))}

                  def batch-synth-policy-witness-agrees : evidence
                      {batchSynthPolicy #{k} #{p_vec} #{u_vec} ≡ #{exp_vec} : Vec U32 #{k}} :=
                    refl
                  """
                  |> String.trim_trailing()
                end

              {
                """
                def synthPolicyU32 : run Π (+ phi : U32) → Π (+ u0 : U32) → U32 :=
                  λ (+ phi : U32) → λ (+ u0 : U32) →
                    #{u32_body}

                def batchSynthPolicy : run Π (- n : Nat) → Π (phis : Vec U32 n) → Π (v0 : Vec U32 n) → Vec U32 n :=
                  λ (- n : Nat) → λ (phis : Vec U32 n) → λ (v0 : Vec U32 n) →
                    gzip U32 U32 U32 n phis (λ (phi : U32) → λ (u0 : U32) → synthPolicyU32 phi u0) v0
                """
                |> String.trim_trailing(),
                """
                #{wit_defs}

                def batch-synth-policy-lane : evidence
                    Π (n : Nat) → Π (phis : Vec U32 n) → Π (v0 : Vec U32 n) → Π (i : Fin n) →
                    {vlookup U32 n i (batchSynthPolicy n phis v0) ≡ synthPolicyU32 (vlookup U32 n i phis) (vlookup U32 n i v0) : U32} :=
                  λ (n : Nat) → λ (phis : Vec U32 n) → λ (v0 : Vec U32 n) → λ (i : Fin n) →
                    c-gzip-lane U32 U32 U32 n i (λ (phi : U32) → λ (u0 : U32) → synthPolicyU32 phi u0) phis v0
                """
                |> String.trim_trailing(),
                [gmap_lane_def, gzip_lane_def]
              }

            not uses_phase? and length(dims) == 1 ->
              [d0] = dims
              pts = collect_gpu_witness_points(host, cegar)

              wit_defs =
                if pts == [] do
                  ""
                else
                  k = length(pts)

                  single_tys =
                    Enum.map(pts, fn {_phi, coords} ->
                      "{synthPolicyU32 (toU32 #{Enum.at(coords, d0)}) ≡ #{act_u32_fn} (policy (mk-state #{Features.muro_nlist(coords)})) : U32}"
                    end)

                  u_vec =
                    render_u32_vec(Enum.map(pts, fn {_, c} -> "(toU32 #{Enum.at(c, d0)})" end))

                  exp_vec =
                    render_u32_vec(
                      Enum.map(pts, fn {_, c} ->
                        "(#{act_u32_fn} (policy (mk-state #{Features.muro_nlist(c)})))"
                      end)
                    )

                  """
                  def synth-policy-u32-witness-agrees : evidence
                      #{fold_prod_type(single_tys)} :=
                    #{fold_pair_expr(List.duplicate("refl", k))}

                  def batch-synth-policy-witness-agrees : evidence
                      {batchSynthPolicy #{k} #{u_vec} ≡ #{exp_vec} : Vec U32 #{k}} :=
                    refl
                  """
                  |> String.trim_trailing()
                end

              {
                """
                def synthPolicyU32 : run Π (+ u0 : U32) → U32 :=
                  λ (+ u0 : U32) →
                    #{u32_body}

                def batchSynthPolicy : run Π (- n : Nat) → Π (v0 : Vec U32 n) → Vec U32 n :=
                  λ (- n : Nat) → λ (v0 : Vec U32 n) →
                    gmap U32 U32 n (λ (u0 : U32) → synthPolicyU32 u0) v0
                """
                |> String.trim_trailing(),
                """
                #{wit_defs}

                def batch-synth-policy-lane : evidence
                    Π (n : Nat) → Π (v0 : Vec U32 n) → Π (i : Fin n) →
                    {vlookup U32 n i (batchSynthPolicy n v0) ≡ synthPolicyU32 (vlookup U32 n i v0) : U32} :=
                  λ (n : Nat) → λ (v0 : Vec U32 n) → λ (i : Fin n) →
                    c-gmap-lane U32 U32 n i (λ (u0 : U32) → synthPolicyU32 u0) v0
                """
                |> String.trim_trailing(),
                [gmap_lane_def]
              }

            true ->
              [d0, d1] = dims
              pts = collect_gpu_witness_points(host, cegar)

              wit_defs =
                if pts == [] do
                  ""
                else
                  k = length(pts)

                  single_tys =
                    Enum.map(pts, fn {_phi, coords} ->
                      "{synthPolicyU32 (toU32 #{Enum.at(coords, d0)}) (toU32 #{Enum.at(coords, d1)}) ≡ #{act_u32_fn} (policy (mk-state #{Features.muro_nlist(coords)})) : U32}"
                    end)

                  u0_vec =
                    render_u32_vec(Enum.map(pts, fn {_, c} -> "(toU32 #{Enum.at(c, d0)})" end))

                  u1_vec =
                    render_u32_vec(Enum.map(pts, fn {_, c} -> "(toU32 #{Enum.at(c, d1)})" end))

                  exp_vec =
                    render_u32_vec(
                      Enum.map(pts, fn {_, c} ->
                        "(#{act_u32_fn} (policy (mk-state #{Features.muro_nlist(c)})))"
                      end)
                    )

                  """
                  def synth-policy-u32-witness-agrees : evidence
                      #{fold_prod_type(single_tys)} :=
                    #{fold_pair_expr(List.duplicate("refl", k))}

                  def batch-synth-policy-witness-agrees : evidence
                      {batchSynthPolicy #{k} #{u0_vec} #{u1_vec} ≡ #{exp_vec} : Vec U32 #{k}} :=
                    refl
                  """
                  |> String.trim_trailing()
                end

              {
                """
                def synthPolicyU32 : run Π (+ u0 : U32) → Π (+ u1 : U32) → U32 :=
                  λ (+ u0 : U32) → λ (+ u1 : U32) →
                    #{u32_body}

                def batchSynthPolicy : run Π (- n : Nat) → Π (v0 : Vec U32 n) → Π (v1 : Vec U32 n) → Vec U32 n :=
                  λ (- n : Nat) → λ (v0 : Vec U32 n) → λ (v1 : Vec U32 n) →
                    gzip U32 U32 U32 n v0 (λ (u0 : U32) → λ (u1 : U32) → synthPolicyU32 u0 u1) v1
                """
                |> String.trim_trailing(),
                """
                #{wit_defs}

                def batch-synth-policy-lane : evidence
                    Π (n : Nat) → Π (v0 : Vec U32 n) → Π (v1 : Vec U32 n) → Π (i : Fin n) →
                    {vlookup U32 n i (batchSynthPolicy n v0 v1) ≡ synthPolicyU32 (vlookup U32 n i v0) (vlookup U32 n i v1) : U32} :=
                  λ (n : Nat) → λ (v0 : Vec U32 n) → λ (v1 : Vec U32 n) → λ (i : Fin n) →
                    c-gzip-lane U32 U32 U32 n i (λ (u0 : U32) → λ (u1 : U32) → synthPolicyU32 u0 u1) v0 v1
                """
                |> String.trim_trailing(),
                [gzip_lane_def]
              }
          end

        header =
          """
          -- ---------------------------------------------------------------------------
          -- 7. Batched GPU WGSL Policy & Phase Kernels with Formal Agreement Proofs
          -- ---------------------------------------------------------------------------
          """
          |> String.trim_trailing()

        ([header, act_u32_helper, osc_u32_helper, policy_run_defs, vec_eta_def] ++
           extra_lane_helpers ++ [phase_agrees, policy_agrees_defs])
        |> Enum.reject(&(&1 == ""))
        |> Enum.join("\n\n")
    end
  end

  defp collect_gpu_witness_points(host, cegar) do
    wit_pts =
      cegar.witnesses
      |> Enum.sort_by(fn {{phi, act}, _} -> {phi, act} end)
      |> Enum.map(fn {{phi, _act}, coords} -> {phi, coords} end)

    init_pts =
      Cegar.sample_box_points(host.init_box, 3)
      |> Enum.filter(fn c -> host.get_coords.(host.mk_state.(c)) == c end)
      |> Enum.map(fn c -> {0, c} end)

    (wit_pts ++ init_pts) |> Enum.uniq() |> Enum.take(16)
  end

  defp render_u32_policy_at(
         %{kind: :factored, ctor: ctor},
         {:factored, ctor, axis_progs, _p},
         act_u32_map,
         var_map
       ) do
    render_u32_factored(axis_progs, ctor, [], act_u32_map, var_map)
  end

  defp render_u32_policy_at(_spec, {:periodic, prog, _p}, act_u32_map, var_map) do
    render_u32_policy(prog, act_u32_map, var_map)
  end

  defp render_u32_policy_at(_spec, prog, act_u32_map, var_map) do
    render_u32_policy(prog, act_u32_map, var_map)
  end

  defp render_u32_factored([], ctor, chosen_rev, act_u32_map, _var_map) do
    act_key = "(#{ctor} #{Enum.join(Enum.reverse(chosen_rev), " ")})"
    "toU32 #{Map.fetch!(act_u32_map, act_key)}"
  end

  defp render_u32_factored([prog | rest], ctor, chosen_rev, act_u32_map, var_map) do
    render_u32_axis_branch(prog, var_map, fn val ->
      render_u32_factored(rest, ctor, [val | chosen_rev], act_u32_map, var_map)
    end)
  end

  defp render_u32_axis_branch({:action, val}, _var_map, cont), do: cont.(val)

  defp render_u32_axis_branch({:branch, pred, tb, fb}, var_map, cont) do
    "(match #{render_u32_pred(pred, var_map)} motive (λ _ → U32) | wtrue => #{render_u32_axis_branch(tb, var_map, cont)} | wfalse => #{render_u32_axis_branch(fb, var_map, cont)})"
  end

  defp render_u32_policy({:action, act}, act_u32_map, _var_map) do
    "toU32 #{Map.fetch!(act_u32_map, act)}"
  end

  defp render_u32_policy({:branch, pred, tb, fb}, act_u32_map, var_map) do
    "(match #{render_u32_pred(pred, var_map)} motive (λ _ → U32) | wtrue => #{render_u32_policy(tb, act_u32_map, var_map)} | wfalse => #{render_u32_policy(fb, act_u32_map, var_map)})"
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

  defp render_u32_pred({:feat, %{kind: :osc, offset: off, width: wid, period: per}}, _var_map) do
    "(c-osc-u32 phi (toU32 #{off}) (toU32 #{wid}) (toU32 #{per}))"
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

  defp policy_fits_u32?({:action, _}, _sb), do: true
  defp policy_fits_u32?({:periodic, p, _}, sb), do: policy_fits_u32?(p, sb)

  defp policy_fits_u32?({:factored, _, axes, _}, sb),
    do: Enum.all?(axes, &policy_fits_u32?(&1, sb))

  defp policy_fits_u32?({:branch, pred, tb, fb}, sb) do
    pred_fits_u32?(pred, sb) and policy_fits_u32?(tb, sb) and policy_fits_u32?(fb, sb)
  end

  defp pred_fits_u32?(true, _), do: true
  defp pred_fits_u32?(false, _), do: true
  defp pred_fits_u32?({:feat, %{kind: :osc}}, _), do: true
  defp pred_fits_u32?({:not, q}, sb), do: pred_fits_u32?(q, sb)
  defp pred_fits_u32?({:and, q, r}, sb), do: pred_fits_u32?(q, sb) and pred_fits_u32?(r, sb)
  defp pred_fits_u32?({:or, q, r}, sb), do: pred_fits_u32?(q, sb) and pred_fits_u32?(r, sb)

  defp pred_fits_u32?({:feat, %{ps: ps, ns: ns, cl: cl, cr: cr}}, sb) do
    max_lhs = Enum.zip(ps, sb) |> Enum.reduce(cl, fn {w, {_, hi}}, acc -> acc + w * hi end)
    max_rhs = Enum.zip(ns, sb) |> Enum.reduce(cr, fn {w, {_, hi}}, acc -> acc + w * hi end)
    max_lhs <= @u32_max and max_rhs <= @u32_max
  end

  # ---------------------------------------------------------------------------
  # Rendering Helpers
  # ---------------------------------------------------------------------------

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

  defp render_pot_tree(:fail), do: "cfail"
  defp render_pot_tree({:leaf, box, pot}), do: "(cleaf #{Book.render_box(box)} #{pot})"

  defp render_pot_tree({:split, dim, cut, l, r}) do
    "(csplit #{dim} #{cut} #{render_pot_tree(l)} #{render_pot_tree(r)})"
  end

  defp render_box_list([]), do: "blnil"
  defp render_box_list([b | rest]), do: "(blcons #{Book.render_box(b)} #{render_box_list(rest)})"

  defp render_u32_vec([]), do: "vnil"

  defp render_u32_vec([head | rest]) do
    "(vcons #{length(rest)} #{head} #{render_u32_vec(rest)})"
  end

  defp fold_pair_expr([single]), do: single
  defp fold_pair_expr([head | rest]), do: "(#{head}, #{fold_pair_expr(rest)})"

  defp fold_prod_type([single]), do: single
  defp fold_prod_type([head | rest]), do: "#{head} ×\n    (#{fold_prod_type(rest)})"

  # Generates nested Nat pattern match for 0, 1, ..., n-1, default.
  defp render_nat_dispatch(var, n, ret_ty, arm_fn, default_expr) do
    do_nat_dispatch(var, 0, n, ret_ty, arm_fn, default_expr)
  end

  defp do_nat_dispatch(var, k, n, ret_ty, arm_fn, default_expr) when k == n - 1 do
    "(match #{var} motive (λ _ → #{ret_ty}) | 0 => #{arm_fn.(k)} | suc _ => #{default_expr})"
  end

  defp do_nat_dispatch(var, k, n, ret_ty, arm_fn, default_expr) do
    nxt_var = "p#{k + 1}"
    rest = do_nat_dispatch(nxt_var, k + 1, n, ret_ty, arm_fn, default_expr)
    "(match #{var} motive (λ _ → #{ret_ty}) | 0 => #{arm_fn.(k)} | suc #{nxt_var} => #{rest})"
  end

  defp render_nat_dispatch_dep(var, n, motive_lam, arm_fn, default_expr) do
    render_nat_dispatch_dep_var(var, n, motive_lam, arm_fn, fn _ -> default_expr end)
  end

  defp render_nat_dispatch_dep_var(var, n, motive_lam, arm_fn, default_fn) do
    do_nat_dispatch_dep(var, 0, n, motive_lam, arm_fn, default_fn)
  end

  defp do_nat_dispatch_dep(var, k, n, motive_lam, arm_fn, default_fn) when k == n - 1 do
    motive_here = wrap_motive_suc(motive_lam, k)
    k_expr = wrap_suc("p#{k + 1}", k + 1)

    "(match #{var} motive (#{motive_here}) | 0 => #{arm_fn.(k)} | suc p#{k + 1} => #{default_fn.(k_expr)})"
  end

  defp do_nat_dispatch_dep(var, k, n, motive_lam, arm_fn, default_fn) do
    motive_here = wrap_motive_suc(motive_lam, k)
    nxt_var = "p#{k + 1}"
    rest = do_nat_dispatch_dep(nxt_var, k + 1, n, motive_lam, arm_fn, default_fn)
    "(match #{var} motive (#{motive_here}) | 0 => #{arm_fn.(k)} | suc #{nxt_var} => #{rest})"
  end

  defp wrap_motive_suc(motive_lam, 0), do: motive_lam

  defp wrap_motive_suc(motive_lam, k) do
    "λ (q#{k} : Nat) → (#{motive_lam}) #{wrap_suc("q#{k}", k)}"
  end

  defp wrap_suc(expr, 0), do: expr
  defp wrap_suc(expr, k), do: "(suc #{wrap_suc(expr, k - 1)})"

  # Renders a 1-level (flat) or multi-level (factored product) match on an
  # `Action` expression, supporting dependent motives `motive_fn.(action_expr)`.
  defp render_action_match(%{kind: :flat, actions: actions}, expr, motive_fn, arm_fn) do
    arms =
      Enum.map_join(actions, " ", fn a ->
        "| #{a} => #{arm_fn.(a)}"
      end)

    "(match #{expr} motive (λ (act0 : Action) → #{motive_fn.("act0")}) #{arms})"
  end

  defp render_action_match(%{kind: :factored, ctor: ctor, axes: axes}, expr, motive_fn, arm_fn) do
    vars = Enum.map(0..(length(axes) - 1), &"ax#{&1}")
    inner = render_factored_axes_match(axes, 0, ctor, vars, [], motive_fn, arm_fn)

    "(match #{expr} motive (λ (act0 : Action) → #{motive_fn.("act0")}) | #{ctor} #{Enum.join(vars, " ")} => #{inner})"
  end

  defp render_factored_axes_match([], _idx, ctor, _vars, chosen_rev, _motive_fn, arm_fn) do
    act_key = "(#{ctor} #{Enum.join(Enum.reverse(chosen_rev), " ")})"
    arm_fn.(act_key)
  end

  defp render_factored_axes_match(
         [%{type: ty, ctors: ctors} | rest],
         idx,
         ctor,
         vars,
         chosen_rev,
         motive_fn,
         arm_fn
       ) do
    cur_var = Enum.at(vars, idx)
    rem_vars = Enum.drop(vars, idx + 1)
    mvar = "mv#{idx}"

    act_with_mvar =
      "(#{ctor} #{Enum.join(Enum.reverse(chosen_rev) ++ [mvar] ++ rem_vars, " ")})"

    arms =
      Enum.map_join(ctors, " ", fn c ->
        body =
          render_factored_axes_match(
            rest,
            idx + 1,
            ctor,
            vars,
            [c | chosen_rev],
            motive_fn,
            arm_fn
          )

        "| #{c} => #{body}"
      end)

    "(match #{cur_var} motive (λ (#{mvar} : #{ty}) → #{motive_fn.(act_with_mvar)}) #{arms})"
  end

  defp indent_lines(str, spaces) do
    pad = String.duplicate(" ", spaces)

    str
    |> String.split("\n")
    |> Enum.map_join("\n", fn line -> pad <> line end)
  end

  defp rel(anchor, target) do
    Path.relative_to(Path.expand(target), Path.expand(anchor))
  end
end
