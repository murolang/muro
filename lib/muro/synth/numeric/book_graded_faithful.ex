defmodule Muro.Synth.Numeric.BookGradedFaithful do
  @moduledoc false

  # Builds a faithful 3-tier walled-quotient CSH-RL
  # (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
  # abstraction and concrete dominance certificate for eligible phase-pure
  # graded numeric books (such as Swimmer).
  #
  # Compared to the 2-state fallback abstraction in `BookGraded`:
  #   * All actions keep real concrete `step` / `step-box` transitions and
  #     real concrete reward lower and upper bounds (`reward-box-lo` /
  #     `reward-box-hi`) instead of sending non-policy actions to failure
  #     with reward 0 by fiat.
  #   * The abstract-to-quotient map is built with Muro's walled
  #     set-quotients (`Quot`, `qcls`, `qeq`, `qrec`, `qind` from
  #     `std:path.muro`): `QState := Quot AbsState AbsEquiv` and
  #     `QNat := Quot Nat NatEq`.
  #   * `absPolicy` delegates directly to deployed `policy-at` on tube
  #     states; `absMove` calls concrete `step` on tube witnesses and
  #     `step-box` on `safe-box`; `absActToQ` is derived from `absMove`
  #     with no reference to `absPolicy`.
  #   * `abs-move-sound` proves concrete transition soundness for every
  #     `(AbsState, Action)` pair; `safe-corner-exit-witness` witnesses
  #     genuine concrete exits from `safe-box` for non-safe-keeping actions.
  #   * When the environment provides `reward-box-hi` / `reward-box-hi-sound`
  #     and every constant action contracts into an invariant box whose
  #     horizon upper bound is strictly below the certified gait lower bound,
  #     `concrete-init-beats-all-const-actions` proves strict concrete
  #     horizon return dominance over every constant action from `init-box`.

  alias Muro.Synth.Numeric.{Book, Cegar, Features}

  @doc false
  def plan(host, policy_prog, cegar) do
    period = cegar.period

    with true <- host.mode == :graded,
         true <- host.has_step_box_moves,
         true <- cegar.cert_rate_den == 1,
         true <- Cegar.policy_used_dims(policy_prog) == [],
         {:ok, entries} <- extract_phase_entries(cegar, period),
         {:ok, phase_hulls} <- compute_phase_hulls(host, cegar, period),
         true <- all_phase_actions_stay_in_safe_box?(host, phase_hulls, period),
         true <- all_phase_witnesses_separate_actions?(host, cegar, entries, period),
         {:ok, safe_keep_actions, safe_exit_actions} <- partition_safe_box_actions(host),
         {:ok, safe_keep_act, safe_reward} <-
           pick_safe_keep_action(host, safe_keep_actions, cegar),
         {:ok, safe_witness} <- find_safe_witness(host, Map.fetch!(cegar.trees, 0)),
         {:ok, out_witness} <- find_out_witness(host) do
      safe_corner_exits = find_safe_corner_exits(host, safe_exit_actions)
      const_chains = find_const_action_chains(host, cegar)

      {:ok,
       %{
         period: period,
         entries: entries,
         phase_hulls: phase_hulls,
         safe_keep_act: safe_keep_act,
         safe_keep_actions: safe_keep_actions,
         safe_exit_actions: safe_exit_actions,
         safe_reward: safe_reward,
         safe_witness: safe_witness,
         out_witness: out_witness,
         safe_corner_exits: safe_corner_exits,
         const_chains: const_chains
       }}
    else
      _ -> :fallback
    end
  end

  @doc false
  def render(host, _policy_prog, cegar, plan) do
    period = plan.period
    entries = plan.entries
    actions = host.actions
    safe_keep_act = plan.safe_keep_act
    safe_state = "(mk-state #{Features.muro_nlist(plan.safe_witness)})"
    out_state = "(mk-state #{Features.muro_nlist(plan.out_witness)})"

    abs_ctors =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} -> "  #{cname} : AbsState" end)

    project_body =
      render_nat_dispatch(
        "phi",
        period,
        "AbsState",
        fn k ->
          cname = "absPhase-#{k}"

          "(match (in-tree-bool inv-tree-#{k} s) motive (λ _ → AbsState) | true => #{cname} | false => (match (c-in-box-at-bool 0 safe-box s) motive (λ _ → AbsState) | true => absSafe | false => absOut))"
        end,
        "(match (c-in-box-at-bool 0 safe-box s) motive (λ _ → AbsState) | true => absSafe | false => absOut)"
      )

    embed_arms =
      Enum.map_join(entries, "\n", fn {phi, cname, _act, coords} ->
        "      | #{cname} => (#{phi}, mk-state #{Features.muro_nlist(coords)})"
      end)

    abs_tier_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => qtTube"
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

          "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absPolicy (match fl motive (λ _ → AbsState) | true => #{cname} | false => (match (c-in-box-at-bool 0 safe-box s) motive (λ _ → AbsState) | true => absSafe | false => absOut)) ≡ policy-at #{k} s : Action}) in refl"
        end,
        fn k_expr ->
          "λ (h : Empty) → matchEmpty h motive (λ _ → {absPolicy (project #{k_expr} s) ≡ policy-at #{k_expr} s : Action})"
        end
      )

    with_action_body =
      render_action_match(host.action_spec, "a", fn _ -> "A" end, fn act_key ->
        "(f #{act_key})"
      end)

    abs_move_arms =
      Enum.map_join(entries, "\n", fn {phi, cname, _act, _coords} ->
        nxt_phi = rem(phi + 1, period)

        "      | #{cname} => c-with-action AbsState a (λ (+ ax : Action) → project #{nxt_phi} (fst (step (snd (embed #{cname})) ax)))"
      end)

    abs_reward_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => cert-rate-num"
      end)

    qmove_fixed_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "              | #{cname} => refl"
      end)

    tier_move_best_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => reflP QState (qcls absPhase-0)"
      end)

    abs_homo_trans_phase_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => c-abs-homo-trans-tube (absMove #{cname} a)"
      end)

    abs_homo_reward_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => reflP QNat (qcls cert-rate-num)"
      end)

    abs_reward_of_tier_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => refl"
      end)

    abs_homo_policy_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, _act, _coords} ->
        "      | #{cname} => refl"
      end)

    abs_solve_suc =
      fold_max_expr(Enum.map(actions, fn a -> "(absSolve m (absMove s #{a}))" end))

    abs_bellman_lhs =
      fold_max_expr(Enum.map(actions, fn a -> "(absReward (absMove s #{a}))" end))

    abs_bellman_tier_lhs =
      fold_tier_max_expr(Enum.map(actions, fn a -> "(absTier (absMove s #{a}))" end))

    abs_bellman_to_tier_body = build_bellman_to_tier(actions, 0)

    abs_bellman_tier_arms =
      Enum.map_join(entries, "\n", fn {_phi, cname, pol_act, _coords} ->
        pf = build_bellman_phase_tier(cname, actions, pol_act)
        "      | #{cname} => #{pf}"
      end)

    safe_bellman_tier_pf = build_bellman_safe_tier(actions, safe_keep_act)

    abs_solve_rewrites =
      actions
      |> Enum.with_index()
      |> Enum.map_join("\n", fn {a, i} ->
        terms =
          actions
          |> Enum.with_index()
          |> Enum.map(fn {aj, j} ->
            cond do
              j < i -> "(absReward (absMove s #{aj}))"
              j == i -> "z#{i}"
              true -> "(absSolve m (absMove s #{aj}))"
            end
          end)

        "          rewrite (c-absSolve-eq-reward m (absMove s #{a}))\n" <>
          "            motive (λ z#{i} → {#{fold_max_expr(terms)} ≡ absReward s : Nat}) in"
      end)

    proj_tier_body =
      render_nat_dispatch_dep_var(
        "phi",
        period,
        "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → {absTier (project k s) ≡ qtTube : QTier}",
        fn k ->
          cname = "absPhase-#{k}"

          "λ (h : InTree inv-tree-#{k} s) → rewrite (c-in-tree-bool-of-in inv-tree-#{k} s h) motive (λ fl → {absTier (match fl motive (λ _ → AbsState) | true => #{cname} | false => (match (c-in-box-at-bool 0 safe-box s) motive (λ _ → AbsState) | true => absSafe | false => absOut)) ≡ qtTube : QTier}) in refl"
        end,
        fn k_expr ->
          "λ (h : Empty) → matchEmpty h motive (λ _ → {absTier (project #{k_expr} s) ≡ qtTube : QTier})"
        end
      )

    # Phase hulls + concrete soundness for all actions
    hull_defs = build_phase_hull_defs(host, plan)
    move_sound_defs = build_abs_move_sound_defs(host, plan)
    reward_bound_defs = build_action_reward_bound_defs(host, plan)
    corner_exit_defs = build_safe_corner_exit_defs(plan)
    const_dom_defs = build_const_dominance_defs(host, cegar, plan)

    section =
      """
      -- ---------------------------------------------------------------------------
      -- 6. Faithful 3-Tier Walled-Quotient CSH-RL Abstraction, Homomorphism,
      --    Optimality, Action Bounds & Concrete Dominance
      --    (https://link.springer.com/chapter/10.1007/978-3-032-44179-9_1)
      --
      -- Faithful abstraction scope:
      --   * AbsState has three tiers: the certified gait tube absPhase-0..#{period - 1}
      --     (rate cert-rate-num), the safe-box coasting tier absSafe (concrete
      --     reward lower bound absSafeReward := reward-box-lo safe-box #{safe_keep_act}),
      --     and absOut (reward 0).
      --   * Every declared action keeps its real concrete step / step-box
      --     transition and real concrete reward-box-lo / reward-box-hi bounds
      --     (abs-move-sound, abs-phase-action-reward-lo, abs-safe-action-reward-lo).
      --   * The quotient QState := Quot AbsState AbsEquiv and value carrier
      --     QNat := Quot Nat NatEq are built with Muro's walled set-quotients
      --     (Quot, qcls, qeq, qrec, qind).
      --   * absPolicy calls deployed policy-at directly on tube states, absMove
      --     calls concrete step directly on tube witnesses and step-box on
      --     absSafe, and absActToQ is defined solely from absMove.
      --   * Optimality (abs-policy-cshrl-optimal, abs-policy-dominates-all-policies)
      --     is proved on this 3-tier quotient abstraction, and when constant
      --     actions contract into invariant boxes, concrete-init-beats-all-const-actions
      --     proves strict concrete horizon return dominance over every constant
      --     action from init-box. Global optimality over arbitrary longer-period
      --     or state-dependent concrete policies is NOT claimed.
      -- ---------------------------------------------------------------------------

      ν BisimP (A : Type) (x : Stream A) (y : Stream A) : Type where
        uncons : BisimP A x y → {head x ≡ head y : (_ : I) → A} × BisimP A (tail x) (tail y)

      def c-nat-elim : evidence Π (- P : Nat → Type) → Π (n : Nat) → Π (+ f : Π (+ v : Nat) → P v) → P n :=
        λ (- P : Nat → Type) → λ (n : Nat) → λ (+ f : Π (+ v : Nat) → P v) →
          match n motive (λ (k : Nat) → P k)
            | 0 => f 0
            | suc m => f (suc m)

      def c-minus-zero-l : evidence Π (d : Nat) → {minus 0 d ≡ 0 : Nat} :=
        λ (d : Nat) →
          match d motive (λ (k : Nat) → {minus 0 k ≡ 0 : Nat}) | 0 => refl | suc _ => refl

      def c-minus-zero-r : evidence Π (a : Nat) → {minus a 0 ≡ a : Nat} :=
        λ (a : Nat) →
          match a motive (λ (k : Nat) → {minus k 0 ≡ k : Nat}) | 0 => refl | suc _ => refl

      def c-minus-eq-zero-of-le : evidence Π (a : Nat) → Π (b : Nat) → Π (_ : Le a b) → {minus a b ≡ 0 : Nat} :=
        λ (a : Nat) →
          match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → {minus x b ≡ 0 : Nat})
            | 0 => λ (b : Nat) → λ (_ : Unit) → c-minus-zero-l b
            | suc a1 => λ (b : Nat) →
                (match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → {minus (suc a1) y ≡ 0 : Nat})
                  | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → {suc a1 ≡ 0 : Nat})
                  | suc b1 => λ (h : Le a1 b1) → c-minus-eq-zero-of-le a1 b1 h)

      def c-le-plus-minus : evidence Π (a : Nat) → Π (b : Nat) → Le a (plus b (minus a b)) :=
        λ (a : Nat) →
          match a motive (λ (x : Nat) → Π (b : Nat) → Le x (plus b (minus x b)))
            | 0 => λ (b : Nat) → tt
            | suc a1 => λ (b : Nat) →
                match b motive (λ (y : Nat) → Le (suc a1) (plus y (minus (suc a1) y)))
                  | 0 => le-refl a1
                  | suc b1 => c-le-plus-minus a1 b1

      def c-minus-le-of-le-plus : evidence Π (b : Nat) → Π (+ a : Nat) → Π (+ c : Nat) →
                                           Π (_ : Le a (plus b c)) → Le (minus a b) c :=
        λ (b : Nat) →
          match b motive (λ (k : Nat) → Π (+ a : Nat) → Π (+ c : Nat) →
            Π (_ : Le a (plus k c)) → Le (minus a k) c)
            | 0 => λ (+ a : Nat) → λ (+ c : Nat) → λ (h : Le a c) → h
            | suc b1 => λ (+ a : Nat) → λ (+ c : Nat) →
                (match a motive (λ (x : Nat) → Π (_ : Le x (suc (plus b1 c))) → Le (minus x (suc b1)) c)
                  | 0 => λ (_ : Unit) → tt
                  | suc a1 => λ (h : Le a1 (plus b1 c)) → c-minus-le-of-le-plus b1 a1 c h)

      def c-minus-tri : evidence Π (+ a : Nat) → Π (+ b : Nat) → Π (+ c : Nat) →
                                 {minus (minus a c) (plus (minus a b) (minus b c)) ≡ 0 : Nat} :=
        λ (+ a : Nat) → λ (+ b : Nat) → λ (+ c : Nat) →
          c-minus-eq-zero-of-le (minus a c) (plus (minus a b) (minus b c))
            (c-minus-le-of-le-plus c a (plus (minus a b) (minus b c))
              (le-trans a (plus b (minus a b)) (plus c (plus (minus a b) (minus b c)))
                (c-le-plus-minus a b)
                (le-trans (plus b (minus a b))
                  (plus (plus c (minus b c)) (minus a b))
                  (plus c (plus (minus a b) (minus b c)))
                  (plus-mono-left b (plus c (minus b c)) (minus a b) (c-le-plus-minus b c))
                  (rewrite (c-plus-assoc c (minus b c) (minus a b))
                     motive (λ z → Le z (plus c (plus (minus a b) (minus b c)))) in
                   rewrite (c-plus-comm (minus b c) (minus a b))
                     motive (λ z → Le (plus c z) (plus c (plus (minus a b) (minus b c)))) in
                   le-refl (plus c (plus (minus a b) (minus b c)))))))

      def c-minus-plus-tri : evidence
          Π (+ a : Nat) → Π (+ a2 : Nat) → Π (+ b : Nat) → Π (+ b2 : Nat) →
          {minus (minus (plus a b) (plus a2 b2)) (plus (minus a a2) (minus b b2)) ≡ 0 : Nat} :=
        λ (+ a : Nat) → λ (+ a2 : Nat) → λ (+ b : Nat) → λ (+ b2 : Nat) →
          c-minus-eq-zero-of-le (minus (plus a b) (plus a2 b2)) (plus (minus a a2) (minus b b2))
            (c-minus-le-of-le-plus (plus a2 b2) (plus a b) (plus (minus a a2) (minus b b2))
              (le-trans (plus a b)
                (plus (plus a2 (minus a a2)) (plus b2 (minus b b2)))
                (plus (plus a2 b2) (plus (minus a a2) (minus b b2)))
                (c-plus-mono a (plus a2 (minus a a2)) b (plus b2 (minus b b2))
                  (c-le-plus-minus a a2) (c-le-plus-minus b b2))
                (rewrite (c-plus-assoc a2 (minus a a2) (plus b2 (minus b b2)))
                   motive (λ z → Le z (plus (plus a2 b2) (plus (minus a a2) (minus b b2)))) in
                 rewrite (sym Nat (plus (plus (minus a a2) b2) (minus b b2))
                                  (plus (minus a a2) (plus b2 (minus b b2)))
                                  (c-plus-assoc (minus a a2) b2 (minus b b2)))
                   motive (λ z → Le (plus a2 z) (plus (plus a2 b2) (plus (minus a a2) (minus b b2)))) in
                 rewrite (c-plus-comm (minus a a2) b2)
                   motive (λ z → Le (plus a2 (plus z (minus b b2))) (plus (plus a2 b2) (plus (minus a a2) (minus b b2)))) in
                 rewrite (c-plus-assoc b2 (minus a a2) (minus b b2))
                   motive (λ z → Le (plus a2 z) (plus (plus a2 b2) (plus (minus a a2) (minus b b2)))) in
                 rewrite (sym Nat (plus (plus a2 b2) (plus (minus a a2) (minus b b2)))
                                  (plus a2 (plus b2 (plus (minus a a2) (minus b b2))))
                                  (c-plus-assoc a2 b2 (plus (minus a a2) (minus b b2))))
                   motive (λ z → Le z (plus (plus a2 b2) (plus (minus a a2) (minus b b2)))) in
                 le-refl (plus (plus a2 b2) (plus (minus a a2) (minus b b2))))))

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

      def c-max-le-right : evidence Π (a : Nat) → Π (b : Nat) → Π (_ : Le a b) → {max a b ≡ b : Nat} :=
        λ (a : Nat) →
          match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → {max x b ≡ b : Nat})
            | 0 => λ (b : Nat) → λ (_ : Unit) → refl
            | suc a1 => λ (b : Nat) →
                (match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → {max (suc a1) y ≡ y : Nat})
                  | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → {suc a1 ≡ 0 : Nat})
                  | suc b1 => λ (h : Le a1 b1) → cong Nat Nat (λ (w : Nat) → suc w) (max a1 b1) b1 (c-max-le-right a1 b1 h))

      def NatEq : spec Π (a : Nat) → Π (b : Nat) → Type :=
        λ (a : Nat) → λ (b : Nat) → {a ≡ b : Nat}

      def QNat : spec Type := Quot Nat NatEq

      def qPlus : evidence Π (x : QNat) → Π (y : QNat) → QNat :=
        λ (x : QNat) → λ (y : QNat) →
          quotMap2 Nat NatEq Nat NatEq Nat NatEq plus
            (λ (a1 : Nat) → λ (a2 : Nat) → λ (b : Nat) → λ (p : {a1 ≡ a2 : Nat}) →
              cong Nat Nat (λ (z : Nat) → plus z b) a1 a2 p)
            (λ (a : Nat) → λ (b1 : Nat) → λ (b2 : Nat) → λ (p : {b1 ≡ b2 : Nat}) →
              cong Nat Nat (λ (z : Nat) → plus a z) b1 b2 p)
            x y

      def qSub : evidence Π (x : QNat) → Π (y : QNat) → QNat :=
        λ (x : QNat) → λ (y : QNat) →
          quotMap2 Nat NatEq Nat NatEq Nat NatEq minus
            (λ (a1 : Nat) → λ (a2 : Nat) → λ (b : Nat) → λ (p : {a1 ≡ a2 : Nat}) →
              cong Nat Nat (λ (z : Nat) → minus z b) a1 a2 p)
            (λ (a : Nat) → λ (b1 : Nat) → λ (b2 : Nat) → λ (p : {b1 ≡ b2 : Nat}) →
              cong Nat Nat (λ (z : Nat) → minus a z) b1 b2 p)
            x y

      def QLe : spec Π (x : QNat) → Π (y : QNat) → Type :=
        λ (x : QNat) → λ (y : QNat) → {qSub x y ≡ qcls 0 : (_ : I) → QNat}

      def qSub-zero-r : evidence Π (x : QNat) → {qSub x (qcls 0) ≡ x : (_ : I) → QNat} :=
        λ (x : QNat) →
          quotIndPath Nat NatEq QNat (quotPathIsProp Nat NatEq)
            (λ (u : QNat) → qSub u (qcls 0))
            (λ (u : QNat) → u)
            (λ (a : Nat) → quotEqPath Nat NatEq (minus a 0) a (c-minus-zero-r a))
            x

      def qLe-refl : evidence Π (x : QNat) → QLe x x :=
        λ (x : QNat) →
          quotIndPath Nat NatEq QNat (quotPathIsProp Nat NatEq)
            (λ (u : QNat) → qSub u u)
            (λ (_ : QNat) → qcls 0)
            (λ (a : Nat) →
              c-nat-elim (λ (v : Nat) → {qcls (minus v v) ≡ qcls 0 : (_ : I) → QNat}) a
                (λ (+ v : Nat) → quotEqPath Nat NatEq (minus v v) 0 (c-minus-self v)))
            x

      def qSub-tri : evidence Π (x : QNat) → Π (y : QNat) → Π (z : QNat) →
                              {qSub (qSub x z) (qPlus (qSub x y) (qSub y z)) ≡ qcls 0 : (_ : I) → QNat} :=
        λ (x : QNat) → λ (y : QNat) → λ (z : QNat) →
          quotIndPath Nat NatEq QNat (quotPathIsProp Nat NatEq)
            (λ (u : QNat) → qSub (qSub u z) (qPlus (qSub u y) (qSub y z)))
            (λ (_ : QNat) → qcls 0)
            (λ (a : Nat) →
              c-nat-elim
                (λ (va : Nat) → {qSub (qSub (qcls va) z) (qPlus (qSub (qcls va) y) (qSub y z)) ≡ qcls 0 : (_ : I) → QNat}) a
                (λ (+ va : Nat) →
                  quotIndPath2 Nat NatEq Nat NatEq QNat (quotPathIsProp Nat NatEq)
                    (λ (v : QNat) → λ (w : QNat) → qSub (qSub (qcls va) w) (qPlus (qSub (qcls va) v) (qSub v w)))
                    (λ (_ : QNat) → λ (_ : QNat) → qcls 0)
                    (λ (b : Nat) → λ (c : Nat) →
                      c-nat-elim
                        (λ (vb : Nat) → {qcls (minus (minus va c) (plus (minus va vb) (minus vb c))) ≡ qcls 0 : (_ : I) → QNat}) b
                        (λ (+ vb : Nat) →
                          c-nat-elim
                            (λ (vc : Nat) → {qcls (minus (minus va vc) (plus (minus va vb) (minus vb vc))) ≡ qcls 0 : (_ : I) → QNat}) c
                            (λ (+ vc : Nat) →
                              quotEqPath Nat NatEq (minus (minus va vc) (plus (minus va vb) (minus vb vc))) 0 (c-minus-tri va vb vc))))
                    y z))
            x

      def qLe-trans : evidence Π (x : QNat) → Π (y : QNat) → Π (z : QNat) →
                               Π (_ : QLe x y) → Π (_ : QLe y z) → QLe x z :=
        λ (x : QNat) → λ (y : QNat) → λ (z : QNat) →
        λ (hxy : QLe x y) → λ (hyz : QLe y z) →
          transP QNat (qSub x z) (qSub (qSub x z) (qcls 0)) (qcls 0)
            (symP QNat (qSub (qSub x z) (qcls 0)) (qSub x z) (qSub-zero-r (qSub x z)))
            (transP QNat (qSub (qSub x z) (qcls 0)) (qSub (qSub x z) (qPlus (qSub x y) (qSub y z))) (qcls 0)
              (congP QNat QNat (λ (w : QNat) → qSub (qSub x z) w) (qcls 0) (qPlus (qSub x y) (qSub y z))
                (symP QNat (qPlus (qSub x y) (qSub y z)) (qcls 0)
                  (transP QNat (qPlus (qSub x y) (qSub y z)) (qPlus (qcls 0) (qSub y z)) (qcls 0)
                    (congP QNat QNat (λ (u : QNat) → qPlus u (qSub y z)) (qSub x y) (qcls 0) hxy)
                    (congP QNat QNat (λ (v : QNat) → qPlus (qcls 0) v) (qSub y z) (qcls 0) hyz))))
              (qSub-tri x y z))

      def qLe-of-path : evidence Π (x : QNat) → Π (y : QNat) →
                                 Π (_ : {x ≡ y : (_ : I) → QNat}) → QLe x y :=
        λ (x : QNat) → λ (y : QNat) → λ (p : {x ≡ y : (_ : I) → QNat}) →
          transP QNat (qSub x y) (qSub y y) (qcls 0)
            (congP QNat QNat (λ (u : QNat) → qSub u y) x y p)
            (qLe-refl y)

      def qLe-of-le : evidence Π (+ a : Nat) → Π (+ b : Nat) → Π (_ : Le a b) → QLe (qcls a) (qcls b) :=
        λ (+ a : Nat) → λ (+ b : Nat) → λ (hab : Le a b) →
          quotEqPath Nat NatEq (minus a b) 0 (c-minus-eq-zero-of-le a b hab)

      def qSub-plus-tri : evidence
          Π (x : QNat) → Π (x2 : QNat) → Π (y : QNat) → Π (y2 : QNat) →
          {qSub (qSub (qPlus x y) (qPlus x2 y2)) (qPlus (qSub x x2) (qSub y y2)) ≡ qcls 0 : (_ : I) → QNat} :=
        λ (x : QNat) → λ (x2 : QNat) → λ (y : QNat) → λ (y2 : QNat) →
          quotIndPath2 Nat NatEq Nat NatEq QNat (quotPathIsProp Nat NatEq)
            (λ (u : QNat) → λ (u2 : QNat) → qSub (qSub (qPlus u y) (qPlus u2 y2)) (qPlus (qSub u u2) (qSub y y2)))
            (λ (_ : QNat) → λ (_ : QNat) → qcls 0)
            (λ (a : Nat) → λ (a2 : Nat) →
              c-nat-elim
                (λ (va : Nat) → {qSub (qSub (qPlus (qcls va) y) (qPlus (qcls a2) y2)) (qPlus (qSub (qcls va) (qcls a2)) (qSub y y2)) ≡ qcls 0 : (_ : I) → QNat}) a
                (λ (+ va : Nat) →
                  c-nat-elim
                    (λ (va2 : Nat) → {qSub (qSub (qPlus (qcls va) y) (qPlus (qcls va2) y2)) (qPlus (qSub (qcls va) (qcls va2)) (qSub y y2)) ≡ qcls 0 : (_ : I) → QNat}) a2
                    (λ (+ va2 : Nat) →
                      quotIndPath2 Nat NatEq Nat NatEq QNat (quotPathIsProp Nat NatEq)
                        (λ (v : QNat) → λ (v2 : QNat) →
                          qSub (qSub (qPlus (qcls va) v) (qPlus (qcls va2) v2)) (qPlus (qSub (qcls va) (qcls va2)) (qSub v v2)))
                        (λ (_ : QNat) → λ (_ : QNat) → qcls 0)
                        (λ (b : Nat) → λ (b2 : Nat) →
                          c-nat-elim
                            (λ (vb : Nat) → {qcls (minus (minus (plus va vb) (plus va2 b2)) (plus (minus va va2) (minus vb b2))) ≡ qcls 0 : (_ : I) → QNat}) b
                            (λ (+ vb : Nat) →
                              c-nat-elim
                                (λ (vb2 : Nat) → {qcls (minus (minus (plus va vb) (plus va2 vb2)) (plus (minus va va2) (minus vb vb2))) ≡ qcls 0 : (_ : I) → QNat}) b2
                                (λ (+ vb2 : Nat) →
                                  quotEqPath Nat NatEq
                                    (minus (minus (plus va vb) (plus va2 vb2)) (plus (minus va va2) (minus vb vb2)))
                                    0
                                    (c-minus-plus-tri va va2 vb vb2))))
                        y y2)))
            x x2

      def qLe-plus-mono : evidence
          Π (x : QNat) → Π (x2 : QNat) → Π (y : QNat) → Π (y2 : QNat) →
          Π (_ : QLe x x2) → Π (_ : QLe y y2) → QLe (qPlus x y) (qPlus x2 y2) :=
        λ (x : QNat) → λ (x2 : QNat) → λ (y : QNat) → λ (y2 : QNat) →
        λ (hx : QLe x x2) → λ (hy : QLe y y2) →
          transP QNat (qSub (qPlus x y) (qPlus x2 y2)) (qSub (qSub (qPlus x y) (qPlus x2 y2)) (qcls 0)) (qcls 0)
            (symP QNat (qSub (qSub (qPlus x y) (qPlus x2 y2)) (qcls 0)) (qSub (qPlus x y) (qPlus x2 y2))
              (qSub-zero-r (qSub (qPlus x y) (qPlus x2 y2))))
            (transP QNat
              (qSub (qSub (qPlus x y) (qPlus x2 y2)) (qcls 0))
              (qSub (qSub (qPlus x y) (qPlus x2 y2)) (qPlus (qSub x x2) (qSub y y2)))
              (qcls 0)
              (congP QNat QNat (λ (w : QNat) → qSub (qSub (qPlus x y) (qPlus x2 y2)) w)
                (qcls 0) (qPlus (qSub x x2) (qSub y y2))
                (symP QNat (qPlus (qSub x x2) (qSub y y2)) (qcls 0)
                  (transP QNat (qPlus (qSub x x2) (qSub y y2)) (qPlus (qcls 0) (qSub y y2)) (qcls 0)
                    (congP QNat QNat (λ (u : QNat) → qPlus u (qSub y y2)) (qSub x x2) (qcls 0) hx)
                    (congP QNat QNat (λ (v : QNat) → qPlus (qcls 0) v) (qSub y y2) (qcls 0) hy))))
              (qSub-plus-tri x x2 y y2))

      def qPartialSum : evidence Π (n : Nat) → Π (xs : Stream QNat) → QNat :=
        λ (n : Nat) →
          match n motive (λ _ → Stream QNat → QNat)
            | 0 => λ (_ : Stream QNat) → qcls 0
            | suc m => λ (xs : Stream QNat) → qPlus (head xs) (qPartialSum m (tail xs))

      def qPartialSum-dom-mono : evidence
          Π (n : Nat) → Π (x : Stream QNat) → Π (y : Stream QNat) →
          Π (_ : Dom QNat QLe x y) → QLe (qPartialSum n x) (qPartialSum n y) :=
        λ (n : Nat) →
          match n motive (λ (k : Nat) → Π (x : Stream QNat) → Π (y : Stream QNat) →
            Π (_ : Dom QNat QLe x y) → QLe (qPartialSum k x) (qPartialSum k y))
            | 0 => λ (x : Stream QNat) → λ (y : Stream QNat) → λ (_ : Dom QNat QLe x y) → qLe-refl (qcls 0)
            | suc m => λ (x : Stream QNat) → λ (y : Stream QNat) → λ (d : Dom QNat QLe x y) →
                let (hd, tl) = uncons d in
                qLe-plus-mono (head x) (head y) (qPartialSum m (tail x)) (qPartialSum m (tail y))
                  hd (qPartialSum-dom-mono m (tail x) (tail y) tl)

      def c-tabulate-bisimP : evidence
          Π (- A : Type) → Π (- f : Nat → A) → Π (- g : Nat → A) →
          Π (+ pw : Π (n : Nat) → {f n ≡ g n : (_ : I) → A}) → Π (k : Nat) →
          BisimP A (tabulate A f k) (tabulate A g k) :=
        λ (- A : Type) → λ (- f : Nat → A) → λ (- g : Nat → A) →
        λ (+ pw : Π (n : Nat) → {f n ≡ g n : (_ : I) → A}) → λ (k : Nat) →
          unfold tt (pw k, c-tabulate-bisimP A f g pw (suc k))

      def c-bisimP-dom-left : evidence
          Π (x : Stream QNat) → Π (y : Stream QNat) → Π (z : Stream QNat) →
          Π (_ : BisimP QNat x y) → Π (_ : Dom QNat QLe y z) → Dom QNat QLe x z :=
        λ (x : Stream QNat) → λ (y : Stream QNat) → λ (z : Stream QNat) →
        λ (b : BisimP QNat x y) → λ (d : Dom QNat QLe y z) →
          unfold tt
            (qLe-trans (head x) (head y) (head z) (qLe-of-path (head x) (head y) (head b)) (head d),
             c-bisimP-dom-left (tail x) (tail y) (tail z) (tail b) (tail d))

      def c-bisimP-dom-right : evidence
          Π (x : Stream QNat) → Π (y : Stream QNat) → Π (z : Stream QNat) →
          Π (_ : BisimP QNat y z) → Π (_ : Dom QNat QLe x y) → Dom QNat QLe x z :=
        λ (x : Stream QNat) → λ (y : Stream QNat) → λ (z : Stream QNat) →
        λ (b : BisimP QNat y z) → λ (d : Dom QNat QLe x y) →
          unfold tt
            (qLe-trans (head x) (head y) (head z) (head d) (qLe-of-path (head y) (head z) (head b)),
             c-bisimP-dom-right (tail x) (tail y) (tail z) (tail b) (tail d))

      def c-dom-shift : evidence
          Π (- R : Type) → Π (- le : R → R → Type) →
          Π (- f : Nat → R) → Π (- g : Nat → R) → Π (- k : Nat) →
          Π (d : Dom R le (tabulate R f (suc k)) (tabulate R g (suc k))) →
          Dom R le (tabulate R (λ (j : Nat) → f (suc j)) k) (tabulate R (λ (j : Nat) → g (suc j)) k) :=
        λ (- R : Type) → λ (- le : R → R → Type) →
        λ (- f : Nat → R) → λ (- g : Nat → R) → λ (- k : Nat) →
        λ (d : Dom R le (tabulate R f (suc k)) (tabulate R g (suc k))) →
          unfold tt (head d, c-dom-shift R le f g (suc k) (tail d))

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
                (match (compare (get-dim s dim) cut) motive (λ _ → Bool)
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
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   {(match o motive (λ _ → Bool) | lt => in-tree-bool left s | eq => in-tree-bool right s | gt => in-tree-bool right s) ≡ true : Bool})
                  | lt => λ (hl : InTree left s) → c-in-tree-bool-of-in left s hl
                  | eq => λ (hr : InTree right s) → c-in-tree-bool-of-in right s hr
                  | gt => λ (hr : InTree right s) → c-in-tree-bool-of-in right s hr) ht
            | cfail => λ (+ s : State) → λ (h : Empty) → matchEmpty h motive (λ _ → {false ≡ true : Bool})

      data AbsState : Type where
      #{abs_ctors}
        absSafe : AbsState
        absOut : AbsState

      data QTier : Type where
        qtTube : QTier
        qtSafe : QTier
        qtOut  : QTier

      data QAction : Type where
        qToTube : QAction
        qToSafe : QAction
        qToOut  : QAction

      def absTier : evidence Π (s : AbsState) → QTier :=
        λ (s : AbsState) →
          match s motive (λ _ → QTier)
      #{abs_tier_arms}
            | absSafe => qtSafe
            | absOut => qtOut

      def project : evidence Π (+ phi : Nat) → Π (+ s : State) → AbsState :=
        λ (+ phi : Nat) → λ (+ s : State) →
      #{indent_lines(project_body, 4)}

      def embed : evidence Π (+ q : AbsState) → Nat × State :=
        λ (+ q : AbsState) →
          match q motive (λ _ → Nat × State)
      #{embed_arms}
            | absSafe => (0, #{safe_state})
            | absOut => (0, #{out_state})

      def absPolicy : evidence Π (+ s : AbsState) → Action :=
        λ (+ s : AbsState) →
          match (absTier s) motive (λ _ → Action)
            | qtTube => policy-at (fst (embed s)) (snd (embed s))
            | qtSafe => #{safe_keep_act}
            | qtOut => #{safe_keep_act}

      def absSafeReward : evidence Nat :=
        reward-box-lo safe-box #{safe_keep_act}

      def absReward : evidence Π (+ s : AbsState) → Nat :=
        λ (+ s : AbsState) →
          match s motive (λ _ → Nat)
      #{abs_reward_arms}
            | absSafe => absSafeReward
            | absOut => 0

      def c-with-action : evidence Π (- A : Type) → Π (+ a : Action) → Π (+ f : Π (+ x : Action) → A) → A :=
        λ (- A : Type) → λ (+ a : Action) → λ (+ f : Π (+ x : Action) → A) →
          #{with_action_body}

      def absMove : evidence Π (+ s : AbsState) → Π (+ a : Action) → AbsState :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          match s motive (λ _ → AbsState)
      #{abs_move_arms}
            | absSafe =>
                (match (box-sub-bool (step-box safe-box a) safe-box) motive (λ _ → AbsState)
                  | true => absSafe
                  | false => absOut)
            | absOut => absOut

      def abs-section : evidence Π (q : AbsState) → {project (fst (embed q)) (snd (embed q)) ≡ q : AbsState} :=
        λ (q : AbsState) →
          match q motive (λ (x : AbsState) → {project (fst (embed x)) (snd (embed x)) ≡ x : AbsState})
      #{abs_section_arms}
            | absSafe => refl
            | absOut => refl

      def policy-factors-through-abs : evidence
          Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
          {absPolicy (project phi s) ≡ policy-at phi s : Action} :=
        λ (+ phi : Nat) → λ (+ s : State) →
      #{indent_lines(policy_factor_body, 4)}

      #{hull_defs}

      #{move_sound_defs}

      #{reward_bound_defs}

      #{corner_exit_defs}

      -- Walled set-quotient QState := Quot AbsState AbsEquiv
      def AbsEquiv : spec Π (s1 : AbsState) → Π (s2 : AbsState) → Type :=
        λ (s1 : AbsState) → λ (s2 : AbsState) → {absTier s1 ≡ absTier s2 : QTier}

      def QState : spec Type := Quot AbsState AbsEquiv

      def absToQ : evidence Π (s : AbsState) → QState :=
        λ (s : AbsState) → qcls s

      def qTube : evidence QState := qcls absPhase-0
      def qSafe : evidence QState := qcls absSafe
      def qOut  : evidence QState := qcls absOut

      def tierReward : evidence Π (t : QTier) → Nat :=
        λ (t : QTier) →
          match t motive (λ _ → Nat)
            | qtTube => cert-rate-num
            | qtSafe => absSafeReward
            | qtOut => 0

      def tierRep : evidence Π (t : QTier) → AbsState :=
        λ (t : QTier) →
          match t motive (λ _ → AbsState)
            | qtTube => absPhase-0
            | qtSafe => absSafe
            | qtOut => absOut

      def tierMove : evidence Π (t : QTier) → Π (qa : QAction) → QTier :=
        λ (t : QTier) → λ (qa : QAction) →
          match t motive (λ _ → QTier)
            | qtTube =>
                (match qa motive (λ _ → QTier)
                  | qToTube => qtTube
                  | qToSafe => qtSafe
                  | qToOut => qtOut)
            | qtSafe =>
                (match qa motive (λ _ → QTier)
                  | qToTube => qtSafe
                  | qToSafe => qtSafe
                  | qToOut => qtOut)
            | qtOut => qtOut

      def tierToQAct : evidence Π (t : QTier) → QAction :=
        λ (t : QTier) →
          match t motive (λ _ → QAction)
            | qtTube => qToTube
            | qtSafe => qToSafe
            | qtOut => qToOut

      def qActToTier : evidence Π (qa : QAction) → QTier :=
        λ (qa : QAction) →
          match qa motive (λ _ → QTier)
            | qToTube => qtTube
            | qToSafe => qtSafe
            | qToOut => qtOut

      def tierBestAct : evidence Π (t : QTier) → QAction :=
        λ (t : QTier) →
          match t motive (λ _ → QAction)
            | qtTube => qToTube
            | qtSafe => qToSafe
            | qtOut => qToOut

      def qReward : evidence Π (q : QState) → QNat :=
        λ (q : QState) →
          qrec AbsState AbsEquiv QNat (quotIsSet Nat NatEq)
            (λ (s : AbsState) → qcls (tierReward (absTier s)))
            (λ (s1 : AbsState) → λ (s2 : AbsState) → λ (rel : AbsEquiv s1 s2) →
              quotEqPath Nat NatEq (tierReward (absTier s1)) (tierReward (absTier s2))
                (cong QTier Nat tierReward (absTier s1) (absTier s2) rel))
            q

      def qMove : evidence Π (q : QState) → Π (+ qa : QAction) → QState :=
        λ (q : QState) → λ (+ qa : QAction) →
          quotMap AbsState AbsEquiv AbsState AbsEquiv
            (λ (s : AbsState) → tierRep (tierMove (absTier s) qa))
            (λ (s1 : AbsState) → λ (s2 : AbsState) → λ (rel : AbsEquiv s1 s2) →
              cong QTier QTier (λ (t : QTier) → absTier (tierRep (tierMove t qa))) (absTier s1) (absTier s2) rel)
            q

      def c-tier-safe-le-tube : evidence Le absSafeReward cert-rate-num := tt

      def c-qMove-le-self : evidence Π (q : QState) → Π (+ qa : QAction) →
                                     QLe (qReward (qMove q qa)) (qReward q) :=
        λ (q : QState) → λ (+ qa : QAction) →
          quotIndPath AbsState AbsEquiv QNat (quotPathIsProp Nat NatEq)
            (λ (x : QState) → qSub (qReward (qMove x qa)) (qReward x))
            (λ (_ : QState) → qcls 0)
            (λ (s : AbsState) →
              qLe-of-le (tierReward (absTier (tierRep (tierMove (absTier s) qa)))) (tierReward (absTier s))
                (match (absTier s) motive (λ (tx : QTier) →
                   Le (tierReward (absTier (tierRep (tierMove tx qa)))) (tierReward tx))
                  | qtTube =>
                      (match qa motive (λ (ax : QAction) → Le (tierReward (absTier (tierRep (tierMove qtTube ax)))) cert-rate-num)
                        | qToTube => le-refl cert-rate-num
                        | qToSafe => c-tier-safe-le-tube
                        | qToOut => tt)
                  | qtSafe =>
                      (match qa motive (λ (ax : QAction) → Le (tierReward (absTier (tierRep (tierMove qtSafe ax)))) absSafeReward)
                        | qToTube => le-refl absSafeReward
                        | qToSafe => le-refl absSafeReward
                        | qToOut => tt)
                  | qtOut => tt))
            q

      def c-qMove-best-fixed : evidence Π (q : QState) →
          {qMove q qToTube ≡ q : (_ : I) → QState} :=
        λ (q : QState) →
          qind AbsState AbsEquiv (λ (x : QState) → {qMove x qToTube ≡ x : (_ : I) → QState})
            (λ (x : QState) → propPathsPathIsSet QState (quotPathIsProp AbsState AbsEquiv) (qMove x qToTube) x)
            (λ (s : AbsState) →
              wrapHcomP QState (qMove (qcls s) qToTube) (qcls s)
                (quotEqPath AbsState AbsEquiv (tierRep (tierMove (absTier s) qToTube)) s
                  (match s motive (λ (st : AbsState) → AbsEquiv (tierRep (tierMove (absTier st) qToTube)) st)
      #{qmove_fixed_arms}
                    | absSafe => refl
                    | absOut => refl)))
            (λ (s1 : AbsState) → λ (s2 : AbsState) → λ (rel : AbsEquiv s1 s2) →
              quotRespSquare AbsState AbsEquiv QState (quotPathIsProp AbsState AbsEquiv)
                (λ (x : QState) → qMove x qToTube) (λ (x : QState) → x)
                s1 s2 rel
                (quotEqPath AbsState AbsEquiv (tierRep (tierMove (absTier s1) qToTube)) s1
                  (match s1 motive (λ (st : AbsState) → AbsEquiv (tierRep (tierMove (absTier st) qToTube)) st)
      #{qmove_fixed_arms}
                    | absSafe => refl
                    | absOut => refl))
                (quotEqPath AbsState AbsEquiv (tierRep (tierMove (absTier s2) qToTube)) s2
                  (match s2 motive (λ (st : AbsState) → AbsEquiv (tierRep (tierMove (absTier st) qToTube)) st)
      #{qmove_fixed_arms}
                    | absSafe => refl
                    | absOut => refl)))
            q

      def qTierSolve : evidence Π (+ n : Nat) → Π (t : QTier) → Nat :=
        λ (+ n : Nat) →
          match n motive (λ _ → Π (t : QTier) → Nat)
            | 0 => λ (t : QTier) → tierReward t
            | suc m => λ (t : QTier) →
                max (qTierSolve m (tierMove t qToTube))
                    (max (qTierSolve m (tierMove t qToSafe))
                         (qTierSolve m (tierMove t qToOut)))

      def qSolve : evidence Π (+ n : Nat) → Π (q : QState) → QNat :=
        λ (+ n : Nat) → λ (q : QState) →
          qrec AbsState AbsEquiv QNat (quotIsSet Nat NatEq)
            (λ (s : AbsState) → qcls (qTierSolve n (absTier s)))
            (λ (s1 : AbsState) → λ (s2 : AbsState) → λ (rel : AbsEquiv s1 s2) →
              quotEqPath Nat NatEq (qTierSolve n (absTier s1)) (qTierSolve n (absTier s2))
                (cong QTier Nat (qTierSolve n) (absTier s1) (absTier s2) rel))
            q

      def c-qTierSolve-eq-reward : evidence Π (+ n : Nat) → Π (t : QTier) → {qTierSolve n t ≡ tierReward t : Nat} :=
        λ (+ n : Nat) →
          match n motive (λ (k : Nat) → Π (t : QTier) → {qTierSolve k t ≡ tierReward t : Nat})
            | 0 => λ (t : QTier) → refl
            | suc m => λ (t : QTier) →
                match t motive (λ (tx : QTier) →
                  {max (qTierSolve m (tierMove tx qToTube))
                       (max (qTierSolve m (tierMove tx qToSafe))
                            (qTierSolve m (tierMove tx qToOut))) ≡ tierReward tx : Nat})
                  | qtTube =>
                      rewrite (c-qTierSolve-eq-reward m qtTube)
                        motive (λ z → {max z (max (qTierSolve m qtSafe) (qTierSolve m qtOut)) ≡ cert-rate-num : Nat}) in
                      rewrite (c-qTierSolve-eq-reward m qtSafe)
                        motive (λ z → {max cert-rate-num (max z (qTierSolve m qtOut)) ≡ cert-rate-num : Nat}) in
                      rewrite (c-qTierSolve-eq-reward m qtOut)
                        motive (λ z → {max cert-rate-num (max absSafeReward z) ≡ cert-rate-num : Nat}) in
                      rewrite (c-max-comm absSafeReward 0)
                        motive (λ z → {max cert-rate-num z ≡ cert-rate-num : Nat}) in
                      rewrite (c-max-comm cert-rate-num absSafeReward)
                        motive (λ z → {z ≡ cert-rate-num : Nat}) in
                      c-max-le-right absSafeReward cert-rate-num c-tier-safe-le-tube
                  | qtSafe =>
                      rewrite (c-qTierSolve-eq-reward m qtSafe)
                        motive (λ z → {max z (max z (qTierSolve m qtOut)) ≡ absSafeReward : Nat}) in
                      rewrite (c-qTierSolve-eq-reward m qtOut)
                        motive (λ z → {max absSafeReward (max absSafeReward z) ≡ absSafeReward : Nat}) in
                      rewrite (c-max-comm absSafeReward 0)
                        motive (λ z → {max absSafeReward z ≡ absSafeReward : Nat}) in
                      c-max-idem-eq absSafeReward
                  | qtOut =>
                      rewrite (c-qTierSolve-eq-reward m qtOut)
                        motive (λ z → {max z (max z z) ≡ 0 : Nat}) in
                      refl

      def qSolve-eq-qReward : evidence Π (+ n : Nat) → Π (q : QState) →
          {qSolve n q ≡ qReward q : (_ : I) → QNat} :=
        λ (+ n : Nat) → λ (q : QState) →
          quotIndPath AbsState AbsEquiv QNat (quotPathIsProp Nat NatEq)
            (λ (x : QState) → qSolve n x)
            (λ (x : QState) → qReward x)
            (λ (s : AbsState) →
              quotEqPath Nat NatEq (qTierSolve n (absTier s)) (tierReward (absTier s))
                (c-qTierSolve-eq-reward n (absTier s)))
            q

      def QStateLe : spec Π (q1 : QState) → Π (q2 : QState) → Type :=
        λ (q1 : QState) → λ (q2 : QState) → QLe (qReward q1) (qReward q2)

      def c-qSolve-mono : evidence Π (+ n : Nat) → Π (q1 : QState) → Π (q2 : QState) →
                                   Π (_ : QStateLe q1 q2) → QLe (qSolve n q1) (qSolve n q2) :=
        λ (+ n : Nat) → λ (q1 : QState) → λ (q2 : QState) → λ (hr : QStateLe q1 q2) →
          qLe-trans (qSolve n q1) (qReward q1) (qSolve n q2)
            (qLe-of-path (qSolve n q1) (qReward q1) (qSolve-eq-qReward n q1))
            (qLe-trans (qReward q1) (qReward q2) (qSolve n q2)
              hr
              (qLe-of-path (qReward q2) (qSolve n q2)
                (symP QNat (qSolve n q2) (qReward q2) (qSolve-eq-qReward n q2))))

      def qActionAt : evidence Π (q : QState) → Π (+ a : QAction) → Π (n : Nat) → QNat :=
        λ (q : QState) → λ (+ a : QAction) → λ (n : Nat) →
          match n motive (λ _ → QNat)
            | 0 => qReward q
            | suc m => qSolve m (qMove q a)

      def qActionValue : evidence Π (q : QState) → Π (+ a : QAction) → Stream QNat :=
        λ (q : QState) → λ (+ a : QAction) → tabulate QNat (λ (n : Nat) → qActionAt q a n) 0

      def qRank : spec Π (q : QState) → Π (a : QAction) → Π (b : QAction) → Type :=
        λ (q : QState) → λ (a : QAction) → λ (b : QAction) →
          QStateLe (qMove q a) (qMove q b)

      def QCoindHomo : spec Π (r : QState → QAction → QAction → Type) → Type :=
        λ (r : QState → QAction → QAction → Type) →
          Π (+ a : QAction) → Π (+ b : QAction) → Π (q : QState) →
          Π (_ : r q a b) → Dom QNat QLe (qActionValue q a) (qActionValue q b)

      def c-q-coindHomo-at : evidence
          Π (+ a : QAction) → Π (+ b : QAction) → Π (q : QState) →
          Π (hr : qRank q a b) → Π (k : Nat) →
          Dom QNat QLe (tabulate QNat (λ (n : Nat) → qActionAt q a n) k)
                       (tabulate QNat (λ (n : Nat) → qActionAt q b n) k) :=
        λ (+ a : QAction) → λ (+ b : QAction) → λ (q : QState) →
        λ (hr : qRank q a b) → λ (k : Nat) →
          unfold tt
            ((match k motive (λ (m : Nat) → QLe (qActionAt q a m) (qActionAt q b m))
               | 0 => qLe-refl (qReward q)
               | suc m => c-qSolve-mono m (qMove q a) (qMove q b) hr),
             c-q-coindHomo-at a b q hr (suc k))

      def q-coindHomo : evidence QCoindHomo qRank :=
        λ (+ a : QAction) → λ (+ b : QAction) → λ (q : QState) → λ (hr : qRank q a b) →
          c-q-coindHomo-at a b q hr 0

      def c-qMove-best-top : evidence Π (q : QState) → Π (+ qa : QAction) → qRank q qa qToTube :=
        λ (q : QState) → λ (+ qa : QAction) →
          qLe-trans (qReward (qMove q qa)) (qReward q) (qReward (qMove q qToTube))
            (c-qMove-le-self q qa)
            (qLe-of-path (qReward q) (qReward (qMove q qToTube))
              (congP QState QNat qReward q (qMove q qToTube)
                (symP QState (qMove q qToTube) q (c-qMove-best-fixed q))))

      def c-qMove-mono-top : evidence
          Π (q1 : QState) → Π (q2 : QState) → Π (+ qa : QAction) →
          Π (_ : QStateLe q1 q2) → QStateLe (qMove q1 qa) (qMove q2 qToTube) :=
        λ (q1 : QState) → λ (q2 : QState) → λ (+ qa : QAction) → λ (hr : QStateLe q1 q2) →
          qLe-trans (qReward (qMove q1 qa)) (qReward q1) (qReward (qMove q2 qToTube))
            (c-qMove-le-self q1 qa)
            (qLe-trans (qReward q1) (qReward q2) (qReward (qMove q2 qToTube))
              hr
              (qLe-of-path (qReward q2) (qReward (qMove q2 qToTube))
                (congP QState QNat qReward q2 (qMove q2 qToTube)
                  (symP QState (qMove q2 qToTube) q2 (c-qMove-best-fixed q2)))))

      def absActToQ : evidence Π (+ s : AbsState) → Π (+ a : Action) → QAction :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          tierToQAct (absTier (absMove s a))

      def c-abs-homo-trans-tube : evidence
          Π (+ m : AbsState) →
          {absToQ m ≡ qMove qTube (tierToQAct (absTier m)) : (_ : I) → QState} :=
        λ (+ m : AbsState) →
          quotEqPath AbsState AbsEquiv m
            (tierRep (tierMove qtTube (tierToQAct (absTier m))))
            (match (absTier m) motive (λ (tx : QTier) → {tx ≡ absTier (tierRep (tierMove qtTube (tierToQAct tx))) : QTier})
              | qtTube => refl
              | qtSafe => refl
              | qtOut => refl)

      def abs-homo-trans : evidence
          Π (+ s : AbsState) → Π (+ a : Action) →
          {absToQ (absMove s a) ≡ qMove (absToQ s) (absActToQ s a) : (_ : I) → QState} :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          match s motive (λ (st : AbsState) →
            {absToQ (absMove st a) ≡ qMove (absToQ st) (absActToQ st a) : (_ : I) → QState})
      #{abs_homo_trans_phase_arms}
            | absSafe =>
                (match (box-sub-bool (step-box safe-box a) safe-box) motive (λ (fl : Bool) →
                   {absToQ (match fl motive (λ _ → AbsState) | true => absSafe | false => absOut)
                    ≡ qMove qSafe (tierToQAct (absTier (match fl motive (λ _ → AbsState) | true => absSafe | false => absOut))) : (_ : I) → QState})
                  | true => reflP QState qSafe
                  | false => reflP QState qOut)
            | absOut => reflP QState qOut

      def abs-homo-reward : evidence Π (+ s : AbsState) → {qcls (absReward s) ≡ qReward (absToQ s) : (_ : I) → QNat} :=
        λ (+ s : AbsState) →
          match s motive (λ (st : AbsState) → {qcls (absReward st) ≡ qReward (absToQ st) : (_ : I) → QNat})
      #{abs_homo_reward_arms}
            | absSafe => reflP QNat (qcls absSafeReward)
            | absOut => reflP QNat (qcls 0)

      def c-absReward-of-tier : evidence Π (+ s : AbsState) → {absReward s ≡ tierReward (absTier s) : Nat} :=
        λ (+ s : AbsState) →
          match s motive (λ (st : AbsState) → {absReward st ≡ tierReward (absTier st) : Nat})
      #{abs_reward_of_tier_arms}
            | absSafe => refl
            | absOut => refl

      def c-qActToTier-tierToQAct : evidence Π (t : QTier) → {qActToTier (tierToQAct t) ≡ t : QTier} :=
        λ (t : QTier) →
          match t motive (λ (tx : QTier) → {qActToTier (tierToQAct tx) ≡ tx : QTier})
            | qtTube => refl
            | qtSafe => refl
            | qtOut => refl

      def abs-homo-policy-correct : evidence
          Π (+ s : AbsState) → {absActToQ s (absPolicy s) ≡ tierBestAct (absTier s) : QAction} :=
        λ (+ s : AbsState) →
          match s motive (λ (st : AbsState) → {absActToQ st (absPolicy st) ≡ tierBestAct (absTier st) : QAction})
      #{abs_homo_policy_arms}
            | absSafe => refl
            | absOut => refl

      def c-absMove-policy-tier : evidence
          Π (+ s : AbsState) →
          {absTier (absMove s (absPolicy s)) ≡ qActToTier (tierBestAct (absTier s)) : QTier} :=
        λ (+ s : AbsState) →
          c-eq-trans QTier
            (absTier (absMove s (absPolicy s)))
            (qActToTier (absActToQ s (absPolicy s)))
            (qActToTier (tierBestAct (absTier s)))
            (sym QTier (qActToTier (tierToQAct (absTier (absMove s (absPolicy s)))))
              (absTier (absMove s (absPolicy s)))
              (c-qActToTier-tierToQAct (absTier (absMove s (absPolicy s)))))
            (cong QAction QTier qActToTier
              (absActToQ s (absPolicy s)) (tierBestAct (absTier s))
              (abs-homo-policy-correct s))

      def c-tierMove-best-eq-tube : evidence
          Π (+ s : AbsState) →
          {qMove (absToQ s) (tierBestAct (absTier s)) ≡ qMove (absToQ s) qToTube : (_ : I) → QState} :=
        λ (+ s : AbsState) →
          match s motive (λ (st : AbsState) →
            {qMove (absToQ st) (tierBestAct (absTier st)) ≡ qMove (absToQ st) qToTube : (_ : I) → QState})
      #{tier_move_best_arms}
            | absSafe => reflP QState qSafe
            | absOut => reflP QState qOut

      def absSolve : evidence Π (+ n : Nat) → Π (+ s : AbsState) → Nat :=
        λ (+ n : Nat) →
          match n motive (λ _ → Π (+ s : AbsState) → Nat)
            | 0 => λ (+ s : AbsState) → absReward s
            | suc m => λ (+ s : AbsState) → #{abs_solve_suc}

      def absValue : evidence Π (+ s : AbsState) → Stream QNat :=
        λ (+ s : AbsState) → tabulate QNat (λ (n : Nat) → qcls (absSolve n s)) 0

      def absActionAt : evidence Π (+ s : AbsState) → Π (+ a : Action) → Π (n : Nat) → QNat :=
        λ (+ s : AbsState) → λ (+ a : Action) → λ (n : Nat) →
          match n motive (λ _ → QNat)
            | 0 => qcls (absReward s)
            | suc m => qcls (absSolve m (absMove s a))

      def absActionValue : evidence Π (+ s : AbsState) → Π (+ a : Action) → Stream QNat :=
        λ (+ s : AbsState) → λ (+ a : Action) → tabulate QNat (λ (n : Nat) → absActionAt s a n) 0

      def absSuccessorValue : evidence Π (+ s : AbsState) → Π (+ a : Action) → Stream QNat :=
        λ (+ s : AbsState) → λ (+ a : Action) → absValue (absMove s a)

      def tierMax : evidence Π (t1 : QTier) → Π (t2 : QTier) → QTier :=
        λ (t1 : QTier) → λ (t2 : QTier) →
          match t1 motive (λ _ → QTier)
            | qtTube => qtTube
            | qtSafe =>
                (match t2 motive (λ _ → QTier)
                  | qtTube => qtTube
                  | qtSafe => qtSafe
                  | qtOut => qtSafe)
            | qtOut => t2

      def c-tierReward-max : evidence
          Π (t1 : QTier) → Π (t2 : QTier) →
          {max (tierReward t1) (tierReward t2) ≡ tierReward (tierMax t1 t2) : Nat} :=
        λ (t1 : QTier) → λ (t2 : QTier) →
          match t1 motive (λ (a : QTier) → {max (tierReward a) (tierReward t2) ≡ tierReward (tierMax a t2) : Nat})
            | qtTube =>
                (match t2 motive (λ (b : QTier) → {max cert-rate-num (tierReward b) ≡ cert-rate-num : Nat})
                  | qtTube => c-max-idem-eq cert-rate-num
                  | qtSafe =>
                      c-eq-trans Nat (max cert-rate-num absSafeReward) (max absSafeReward cert-rate-num) cert-rate-num
                        (c-max-comm cert-rate-num absSafeReward)
                        (c-max-le-right absSafeReward cert-rate-num c-tier-safe-le-tube)
                  | qtOut =>
                      c-eq-trans Nat (max cert-rate-num 0) (max 0 cert-rate-num) cert-rate-num
                        (c-max-comm cert-rate-num 0) refl)
            | qtSafe =>
                (match t2 motive (λ (b : QTier) → {max absSafeReward (tierReward b) ≡ tierReward (tierMax qtSafe b) : Nat})
                  | qtTube => c-max-le-right absSafeReward cert-rate-num c-tier-safe-le-tube
                  | qtSafe => c-max-idem-eq absSafeReward
                  | qtOut =>
                      c-eq-trans Nat (max absSafeReward 0) (max 0 absSafeReward) absSafeReward
                        (c-max-comm absSafeReward 0) refl)
            | qtOut => refl

      def c-absReward-max-tier : evidence
          Π (+ s : AbsState) → Π (+ t : QTier) →
          {max (absReward s) (tierReward t) ≡ tierReward (tierMax (absTier s) t) : Nat} :=
        λ (+ s : AbsState) → λ (+ t : QTier) →
          rewrite (c-absReward-of-tier s)
            motive (λ z → {max z (tierReward t) ≡ tierReward (tierMax (absTier s) t) : Nat}) in
          c-tierReward-max (absTier s) t

      def c-tierMax-tube-r : evidence Π (t : QTier) → {tierMax t qtTube ≡ qtTube : QTier} :=
        λ (t : QTier) →
          match t motive (λ (tx : QTier) → {tierMax tx qtTube ≡ qtTube : QTier})
            | qtTube => refl
            | qtSafe => refl
            | qtOut => refl

      def c-absMove-safe-tier-le : evidence
          Π (+ a : Action) → {tierMax (absTier (absMove absSafe a)) qtSafe ≡ qtSafe : QTier} :=
        λ (+ a : Action) →
          match (box-sub-bool (step-box safe-box a) safe-box) motive (λ (fl : Bool) →
            {tierMax (absTier (match fl motive (λ _ → AbsState) | true => absSafe | false => absOut)) qtSafe ≡ qtSafe : QTier})
            | true => refl
            | false => refl

      def c-tierMax-le-safe-comm : evidence
          Π (t : QTier) → Π (_ : {tierMax t qtSafe ≡ qtSafe : QTier}) →
          {tierMax qtSafe t ≡ qtSafe : QTier} :=
        λ (t : QTier) →
          match t motive (λ (tx : QTier) → Π (_ : {tierMax tx qtSafe ≡ qtSafe : QTier}) → {tierMax qtSafe tx ≡ qtSafe : QTier})
            | qtTube => λ (h : {qtTube ≡ qtSafe : QTier}) → h
            | qtSafe => λ (_ : {qtSafe ≡ qtSafe : QTier}) → refl
            | qtOut => λ (_ : {qtSafe ≡ qtSafe : QTier}) → refl

      def c-tierMax-le-safe-comb : evidence
          Π (t1 : QTier) → Π (t2 : QTier) →
          Π (_ : {tierMax t1 qtSafe ≡ qtSafe : QTier}) →
          Π (_ : {tierMax t2 qtSafe ≡ qtSafe : QTier}) →
          {tierMax (tierMax t1 t2) qtSafe ≡ qtSafe : QTier} :=
        λ (t1 : QTier) →
          match t1 motive (λ (x : QTier) → Π (t2 : QTier) →
            Π (_ : {tierMax x qtSafe ≡ qtSafe : QTier}) →
            Π (_ : {tierMax t2 qtSafe ≡ qtSafe : QTier}) →
            {tierMax (tierMax x t2) qtSafe ≡ qtSafe : QTier})
            | qtTube => λ (t2 : QTier) → λ (h1 : {qtTube ≡ qtSafe : QTier}) → λ (_ : {tierMax t2 qtSafe ≡ qtSafe : QTier}) → h1
            | qtSafe => λ (t2 : QTier) →
                (match t2 motive (λ (y : QTier) → Π (_ : {qtSafe ≡ qtSafe : QTier}) →
                  Π (_ : {tierMax y qtSafe ≡ qtSafe : QTier}) →
                  {tierMax (tierMax qtSafe y) qtSafe ≡ qtSafe : QTier})
                  | qtTube => λ (_ : {qtSafe ≡ qtSafe : QTier}) → λ (h2 : {qtTube ≡ qtSafe : QTier}) → h2
                  | qtSafe => λ (_ : {qtSafe ≡ qtSafe : QTier}) → λ (_ : {qtSafe ≡ qtSafe : QTier}) → refl
                  | qtOut => λ (_ : {qtSafe ≡ qtSafe : QTier}) → λ (_ : {qtSafe ≡ qtSafe : QTier}) → refl)
            | qtOut => λ (t2 : QTier) → λ (_ : {qtSafe ≡ qtSafe : QTier}) → λ (h2 : {tierMax t2 qtSafe ≡ qtSafe : QTier}) → h2

      def c-abs-bellman-to-tier : evidence
          Π (+ s : AbsState) → {#{abs_bellman_lhs} ≡ tierReward #{abs_bellman_tier_lhs} : Nat} :=
        λ (+ s : AbsState) →
          #{abs_bellman_to_tier_body}

      def c-abs-bellman-tier : evidence
          Π (+ s : AbsState) → {#{abs_bellman_tier_lhs} ≡ absTier s : QTier} :=
        λ (+ s : AbsState) →
          match s motive (λ (st : AbsState) →
            {#{String.replace(abs_bellman_tier_lhs, "absMove s ", "absMove st ")} ≡ absTier st : QTier})
      #{abs_bellman_tier_arms}
            | absSafe => #{safe_bellman_tier_pf}
            | absOut => refl

      def c-abs-bellman-fixed : evidence
          Π (+ s : AbsState) → {#{abs_bellman_lhs} ≡ absReward s : Nat} :=
        λ (+ s : AbsState) →
          c-eq-trans Nat #{abs_bellman_lhs} (tierReward (absTier s)) (absReward s)
            (c-eq-trans Nat #{abs_bellman_lhs} (tierReward #{abs_bellman_tier_lhs}) (tierReward (absTier s))
              (c-abs-bellman-to-tier s)
              (cong QTier Nat tierReward #{abs_bellman_tier_lhs} (absTier s) (c-abs-bellman-tier s)))
            (sym Nat (absReward s) (tierReward (absTier s)) (c-absReward-of-tier s))

      def c-absSolve-eq-reward : evidence Π (+ n : Nat) → Π (+ s : AbsState) → {absSolve n s ≡ absReward s : Nat} :=
        λ (+ n : Nat) →
          match n motive (λ (k : Nat) → Π (+ s : AbsState) → {absSolve k s ≡ absReward s : Nat})
            | 0 => λ (+ s : AbsState) → refl
            | suc m => λ (+ s : AbsState) →
      #{abs_solve_rewrites}
                c-abs-bellman-fixed s

      def abs-homo-solve-eq : evidence
          Π (+ n : Nat) → Π (+ s : AbsState) →
          {qcls (absSolve n s) ≡ qSolve n (absToQ s) : (_ : I) → QNat} :=
        λ (+ n : Nat) → λ (+ s : AbsState) →
          transP QNat (qcls (absSolve n s)) (qcls (absReward s)) (qSolve n (absToQ s))
            (quotEqPath Nat NatEq (absSolve n s) (absReward s) (c-absSolve-eq-reward n s))
            (transP QNat (qcls (absReward s)) (qReward (absToQ s)) (qSolve n (absToQ s))
              (abs-homo-reward s)
              (symP QNat (qSolve n (absToQ s)) (qReward (absToQ s)) (qSolve-eq-qReward n (absToQ s))))

      def abs-homo-actionAt-eq : evidence
          Π (+ s : AbsState) → Π (+ a : Action) → Π (n : Nat) →
          {absActionAt s a n ≡ qActionAt (absToQ s) (absActToQ s a) n : (_ : I) → QNat} :=
        λ (+ s : AbsState) → λ (+ a : Action) → λ (n : Nat) →
          match n motive (λ (k : Nat) → {absActionAt s a k ≡ qActionAt (absToQ s) (absActToQ s a) k : (_ : I) → QNat})
            | 0 => abs-homo-reward s
            | suc m =>
                transP QNat (qcls (absSolve m (absMove s a))) (qSolve m (absToQ (absMove s a)))
                  (qSolve m (qMove (absToQ s) (absActToQ s a)))
                  (abs-homo-solve-eq m (absMove s a))
                  (congP QState QNat (qSolve m)
                    (absToQ (absMove s a)) (qMove (absToQ s) (absActToQ s a))
                    (abs-homo-trans s a))

      def abs-homo-actionValue-bisim : evidence
          Π (+ s : AbsState) → Π (+ a : Action) →
          BisimP QNat (absActionValue s a) (qActionValue (absToQ s) (absActToQ s a)) :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          c-tabulate-bisimP QNat
            (λ (n : Nat) → absActionAt s a n)
            (λ (n : Nat) → qActionAt (absToQ s) (absActToQ s a) n)
            (λ (n : Nat) → abs-homo-actionAt-eq s a n) 0

      def AbsCoindHomo : spec Π (r : AbsState → Action → Action → Type) → Type :=
        λ (r : AbsState → Action → Action → Type) →
          Π (+ a : Action) → Π (+ b : Action) → Π (+ s : AbsState) →
          Π (_ : r s a b) → Dom QNat QLe (absActionValue s a) (absActionValue s b)

      def AbsCoinductiveHomomorphism : spec Π (r : AbsState → Action → Action → Type) → Type :=
        λ (r : AbsState → Action → Action → Type) →
          Π (+ a : Action) → Π (+ b : Action) → Π (+ s : AbsState) →
          Π (_ : r s a b) → Dom QNat QLe (absSuccessorValue s a) (absSuccessorValue s b)

      def abs-coindHomo-to-successor : evidence
          Π (- r : AbsState → Action → Action → Type) →
          Π (h : AbsCoindHomo r) →
          AbsCoinductiveHomomorphism r :=
        λ (- r : AbsState → Action → Action → Type) → λ (h : AbsCoindHomo r) →
        λ (+ a : Action) → λ (+ b : Action) → λ (+ s : AbsState) → λ (hr : r s a b) →
          c-dom-shift QNat QLe (λ (n : Nat) → absActionAt s a n) (λ (n : Nat) → absActionAt s b n) 0
            (tail (h a b s hr))

      def lift-quotient-coindHomo : evidence
          Π (- qr : QState → QAction → QAction → Type) →
          Π (qh : QCoindHomo qr) →
          AbsCoindHomo (λ (s : AbsState) → λ (a : Action) → λ (b : Action) →
            qr (absToQ s) (absActToQ s a) (absActToQ s b)) :=
        λ (- qr : QState → QAction → QAction → Type) → λ (qh : QCoindHomo qr) →
        λ (+ a : Action) → λ (+ b : Action) → λ (+ s : AbsState) →
        λ (hr : qr (absToQ s) (absActToQ s a) (absActToQ s b)) →
          c-bisimP-dom-left
            (absActionValue s a) (qActionValue (absToQ s) (absActToQ s a)) (absActionValue s b)
            (abs-homo-actionValue-bisim s a)
            (c-bisimP-dom-right
              (qActionValue (absToQ s) (absActToQ s a))
              (qActionValue (absToQ s) (absActToQ s b))
              (absActionValue s b)
              (c-tabulate-bisimP QNat
                (λ (n : Nat) → qActionAt (absToQ s) (absActToQ s b) n)
                (λ (n : Nat) → absActionAt s b n)
                (λ (n : Nat) → symP QNat (absActionAt s b n) (qActionAt (absToQ s) (absActToQ s b) n)
                                 (abs-homo-actionAt-eq s b n)) 0)
              (qh (absActToQ s a) (absActToQ s b) (absToQ s) hr))

      def absRank : spec Π (s : AbsState) → Π (a : Action) → Π (b : Action) → Type :=
        λ (s : AbsState) → λ (a : Action) → λ (b : Action) →
          qRank (absToQ s) (absActToQ s a) (absActToQ s b)

      def abs-coindHomo : evidence AbsCoindHomo absRank :=
        lift-quotient-coindHomo qRank q-coindHomo

      def abs-coinductiveHomomorphism : evidence AbsCoinductiveHomomorphism absRank :=
        abs-coindHomo-to-successor absRank abs-coindHomo

      def abs-policy-is-top : evidence Π (+ s : AbsState) → Π (+ a : Action) → absRank s a (absPolicy s) :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          rewrite (abs-homo-policy-correct s)
            motive (λ qa → qRank (absToQ s) (absActToQ s a) qa) in
          qLe-trans
            (qReward (qMove (absToQ s) (absActToQ s a)))
            (qReward (qMove (absToQ s) qToTube))
            (qReward (qMove (absToQ s) (tierBestAct (absTier s))))
            (c-qMove-best-top (absToQ s) (absActToQ s a))
            (qLe-of-path
              (qReward (qMove (absToQ s) qToTube))
              (qReward (qMove (absToQ s) (tierBestAct (absTier s))))
              (congP QState QNat qReward
                (qMove (absToQ s) qToTube)
                (qMove (absToQ s) (tierBestAct (absTier s)))
                (symP QState
                  (qMove (absToQ s) (tierBestAct (absTier s)))
                  (qMove (absToQ s) qToTube)
                  (c-tierMove-best-eq-tube s))))

      def abs-policy-cshrl-optimal : evidence
          Π (+ s : AbsState) → Π (+ a : Action) →
          Dom QNat QLe (absActionValue s a) (absActionValue s (absPolicy s)) :=
        λ (+ s : AbsState) → λ (+ a : Action) →
          abs-coindHomo a (absPolicy s) s (abs-policy-is-top s a)

      def abs-policy-subsumes-partial-sum : evidence
          Π (+ s : AbsState) → Π (+ a : Action) → Π (N : Nat) →
          QLe (qPartialSum N (absActionValue s a)) (qPartialSum N (absActionValue s (absPolicy s))) :=
        λ (+ s : AbsState) → λ (+ a : Action) → λ (N : Nat) →
          qPartialSum-dom-mono N (absActionValue s a) (absActionValue s (absPolicy s))
            (abs-policy-cshrl-optimal s a)

      def absReturns : evidence Π (+ pol : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) → Stream Nat :=
        λ (+ pol : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) →
          unfold s (λ (+ x : AbsState) → (absReward x, absMove x (pol x)))

      def qAbsReturns : evidence Π (+ pol : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) → Stream QNat :=
        λ (+ pol : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) →
          unfold s (λ (+ x : AbsState) → (qcls (absReward x), absMove x (pol x)))

      def c-abs-dominates-from : evidence
          Π (+ other : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) → Π (+ t : AbsState) →
          Π (hr : QStateLe (absToQ s) (absToQ t)) →
          Dom QNat QLe (qAbsReturns other s) (qAbsReturns absPolicy t) :=
        λ (+ other : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) → λ (+ t : AbsState) →
        λ (hr : QStateLe (absToQ s) (absToQ t)) →
          unfold tt
            (qLe-trans (qcls (absReward s)) (qReward (absToQ s)) (qcls (absReward t))
               (qLe-of-path (qcls (absReward s)) (qReward (absToQ s)) (abs-homo-reward s))
               (qLe-trans (qReward (absToQ s)) (qReward (absToQ t)) (qcls (absReward t))
                 hr
                 (qLe-of-path (qReward (absToQ t)) (qcls (absReward t))
                   (symP QNat (qcls (absReward t)) (qReward (absToQ t)) (abs-homo-reward t)))),
             c-abs-dominates-from other (absMove s (other s)) (absMove t (absPolicy t))
               (qLe-trans
                 (qReward (absToQ (absMove s (other s))))
                 (qReward (qMove (absToQ s) (absActToQ s (other s))))
                 (qReward (absToQ (absMove t (absPolicy t))))
                 (qLe-of-path
                   (qReward (absToQ (absMove s (other s))))
                   (qReward (qMove (absToQ s) (absActToQ s (other s))))
                   (congP QState QNat qReward
                     (absToQ (absMove s (other s)))
                     (qMove (absToQ s) (absActToQ s (other s)))
                     (abs-homo-trans s (other s))))
                 (qLe-trans
                   (qReward (qMove (absToQ s) (absActToQ s (other s))))
                   (qReward (qMove (absToQ t) qToTube))
                   (qReward (absToQ (absMove t (absPolicy t))))
                   (c-qMove-mono-top (absToQ s) (absToQ t) (absActToQ s (other s)) hr)
                   (qLe-of-path
                     (qReward (qMove (absToQ t) qToTube))
                     (qReward (absToQ (absMove t (absPolicy t))))
                     (congP QState QNat qReward
                       (qMove (absToQ t) qToTube)
                       (absToQ (absMove t (absPolicy t)))
                       (transP QState
                         (qMove (absToQ t) qToTube)
                         (qMove (absToQ t) (absActToQ t (absPolicy t)))
                         (absToQ (absMove t (absPolicy t)))
                         (rewrite (abs-homo-policy-correct t)
                            motive (λ qa → {qMove (absToQ t) qToTube ≡ qMove (absToQ t) qa : (_ : I) → QState}) in
                          symP QState
                            (qMove (absToQ t) (tierBestAct (absTier t)))
                            (qMove (absToQ t) qToTube)
                            (c-tierMove-best-eq-tube t))
                         (symP QState
                           (absToQ (absMove t (absPolicy t)))
                           (qMove (absToQ t) (absActToQ t (absPolicy t)))
                           (abs-homo-trans t (absPolicy t)))))))))

      def abs-policy-dominates-all-policies : evidence
          Π (+ other : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) →
          Dom QNat QLe (qAbsReturns other s) (qAbsReturns absPolicy s) :=
        λ (+ other : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) →
          c-abs-dominates-from other s s (qLe-refl (qReward (absToQ s)))

      def abs-policy-dominates-returns-sum : evidence
          Π (+ other : Π (+ s : AbsState) → Action) → Π (+ s : AbsState) → Π (N : Nat) →
          QLe (qPartialSum N (qAbsReturns other s)) (qPartialSum N (qAbsReturns absPolicy s)) :=
        λ (+ other : Π (+ s : AbsState) → Action) → λ (+ s : AbsState) → λ (N : Nat) →
          qPartialSum-dom-mono N (qAbsReturns other s) (qAbsReturns absPolicy s)
            (abs-policy-dominates-all-policies other s)

      def c-inv-proj-tier : evidence
          Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
          {absTier (project phi s) ≡ qtTube : QTier} :=
        λ (+ phi : Nat) → λ (+ s : State) →
      #{indent_lines(proj_tier_body, 4)}

      def c-inv-proj-safe : evidence
          Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
          {absToQ (project phi s) ≡ qTube : (_ : I) → QState} :=
        λ (+ phi : Nat) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
          quotEqPath AbsState AbsEquiv (project phi s) absPhase-0 (c-inv-proj-tier phi s h)

      def concrete-init-proj-safe : evidence
          Π (t : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
          {absToQ (project (rollout-phase t 0) (rollout-state t 0 s)) ≡ qTube : (_ : I) → QState} :=
        λ (t : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
          c-inv-proj-safe (rollout-phase t 0) (rollout-state t 0 s)
            (concrete-inv-forever t 0 s (concrete-init-in-inv s hi))

      def c-abs-tube-partial-sum : evidence
          Π (n : Nat) → Π (+ q : AbsState) → Π (_ : {absTier q ≡ qtTube : QTier}) →
          {partialSumNat n (absReturns absPolicy q) ≡ times cert-rate-num n : Nat} :=
        λ (n : Nat) →
          match n motive (λ (k : Nat) → Π (+ q : AbsState) → Π (_ : {absTier q ≡ qtTube : QTier}) →
            {partialSumNat k (absReturns absPolicy q) ≡ times cert-rate-num k : Nat})
            | 0 => λ (+ q : AbsState) → λ (_ : {absTier q ≡ qtTube : QTier}) → refl
            | suc m => λ (+ q : AbsState) → λ (hq : {absTier q ≡ qtTube : QTier}) →
                let (hq1, hq2) = c-eq-copy QTier (absTier q) qtTube hq in
                rewrite (c-eq-trans Nat (absReward q) (tierReward (absTier q)) cert-rate-num
                           (c-absReward-of-tier q)
                           (rewrite hq1 motive (λ tx → {tierReward tx ≡ cert-rate-num : Nat}) in refl))
                  motive (λ z → {plus z (partialSumNat m (absReturns absPolicy (absMove q (absPolicy q))))
                                 ≡ plus cert-rate-num (times cert-rate-num m) : Nat}) in
                cong Nat Nat (λ (z : Nat) → plus cert-rate-num z)
                  (partialSumNat m (absReturns absPolicy (absMove q (absPolicy q))))
                  (times cert-rate-num m)
                  (c-abs-tube-partial-sum m (absMove q (absPolicy q))
                    (c-eq-trans QTier
                      (absTier (absMove q (absPolicy q)))
                      (qActToTier (tierBestAct (absTier q)))
                      qtTube
                      (c-absMove-policy-tier q)
                      (rewrite hq2 motive (λ tx → {qActToTier (tierBestAct tx) ≡ qtTube : QTier}) in refl)))

      def concrete-init-tracks-abs-return : evidence
          Π (n : Nat) → Π (+ s : State) → Π (_ : InBox init-box s) →
          Le (partialSumNat n (absReturns absPolicy (project 0 s)))
             (plus (times cert-rate-den (rollout-return n 0 s)) cert-phi-max) :=
        λ (n : Nat) → λ (+ s : State) → λ (hi : InBox init-box s) →
          let (hi1, hi2) = c-in-box-at-copy init-box 0 s hi in
          rewrite (c-abs-tube-partial-sum n (project 0 s) (c-inv-proj-tier 0 s (concrete-init-in-inv s hi1)))
            motive (λ z → Le z (plus (times cert-rate-den (rollout-return n 0 s)) cert-phi-max)) in
          concrete-init-return-bound n s hi2#{const_dom_defs}
      """
      |> String.trim_trailing()

    {:ok, section}
  end

  # ---------------------------------------------------------------------------
  # Phase hulls, concrete transition soundness, reward bounds, exit witnesses
  # ---------------------------------------------------------------------------

  defp build_phase_hull_defs(_host, plan) do
    period = plan.period

    hull_box_defs =
      Enum.map_join(0..(period - 1), "\n", fn phi ->
        box = Map.fetch!(plan.phase_hulls, phi)
        "def phase-hull-#{phi} : evidence Box := #{Book.render_box(box)}"
      end)

    hull_at_body =
      render_nat_dispatch("phi", period, "Box", fn k -> "phase-hull-#{k}" end, "safe-box")

    hull_wit_defs =
      Enum.map_join(0..(period - 1), "\n", fn phi ->
        "def cegar-hull-contains-#{phi} : evidence {tree-in-box-bool inv-tree-#{phi} phase-hull-#{phi} ≡ true : Bool} := refl"
      end)

    in_hull_body =
      render_nat_dispatch_dep(
        "phi",
        period,
        "λ (k : Nat) → Π (_ : InTree (inv-tree-at k) s) → InBox (phase-hull-at k) s",
        fn k ->
          "λ (h : InTree inv-tree-#{k} s) → c-tree-in-box-sound inv-tree-#{k} phase-hull-#{k} s h cegar-hull-contains-#{k}"
        end,
        "λ (h : Empty) → matchEmpty h motive (λ _ → InBox safe-box s)"
      )

    """
    def tree-in-box-bool : evidence Π (t : CellTree) → Π (+ b : Box) → Bool :=
      λ (t : CellTree) → λ (+ b : Box) →
        match t motive (λ _ → Bool)
          | cleaf c _ => box-sub-bool c b
          | csplit _ _ left right => and (tree-in-box-bool left b) (tree-in-box-bool right b)
          | cfail => true

    def c-tree-in-box-sound : evidence
        Π (t : CellTree) → Π (+ b : Box) → Π (+ s : State) →
        Π (_ : InTree t s) → Π (_ : {tree-in-box-bool t b ≡ true : Bool}) →
        InBox b s :=
      λ (t : CellTree) →
        match t motive (λ (tr : CellTree) → Π (+ b : Box) → Π (+ s : State) →
          Π (_ : InTree tr s) → Π (_ : {tree-in-box-bool tr b ≡ true : Bool}) → InBox b s)
          | cleaf c _ => λ (+ b : Box) → λ (+ s : State) → λ (hc : InBox c s) →
                         λ (hs : {box-sub-bool c b ≡ true : Bool}) → c-box-sub-at-sound b c 0 s hc hs
          | csplit dim cut left right => λ (+ b : Box) → λ (+ s : State) →
              λ (ht : InTree (csplit dim cut left right) s) →
              λ (hb : {and (tree-in-box-bool left b) (tree-in-box-bool right b) ≡ true : Bool}) →
                let (hL, hR) = c-andb-split (tree-in-box-bool left b) (tree-in-box-bool right b) hb in
                (match (compare (get-dim s dim) cut) motive (λ (o : Ordering) →
                   Π (_ : match o motive (λ _ → Type) | lt => InTree left s | eq => InTree right s | gt => InTree right s) →
                   InBox b s)
                  | lt => λ (hl : InTree left s) → c-tree-in-box-sound left b s hl hL
                  | eq => λ (hr : InTree right s) → c-tree-in-box-sound right b s hr hR
                  | gt => λ (hr : InTree right s) → c-tree-in-box-sound right b s hr hR) ht
          | cfail => λ (+ b : Box) → λ (+ s : State) → λ (h : Empty) → λ (_ : {true ≡ true : Bool}) →
              matchEmpty h motive (λ _ → InBox b s)

    #{hull_box_defs}

    def phase-hull-at : evidence Π (+ phi : Nat) → Box :=
      λ (+ phi : Nat) →
    #{indent_lines(hull_at_body, 4)}

    #{hull_wit_defs}

    def c-in-tree-in-hull : evidence
        Π (+ phi : Nat) → Π (+ s : State) → Π (_ : InTree (inv-tree-at phi) s) →
        InBox (phase-hull-at phi) s :=
      λ (+ phi : Nat) → λ (+ s : State) →
    #{indent_lines(in_hull_body, 4)}
    """
    |> String.trim_trailing()
  end

  defp build_abs_move_sound_defs(host, plan) do
    entries = plan.entries
    safe_keep_set = MapSet.new(plan.safe_keep_actions)

    in_abs_arms =
      Enum.map_join(entries, "\n", fn {phi, cname, _act, _coords} ->
        "      | #{cname} => InTree inv-tree-#{phi} s"
      end)

    phase_helper_defs =
      Enum.map_join(entries, "\n\n", fn {phi, cname, pol_act, _coords} ->
        act_match =
          render_action_match(
            host.action_spec,
            "a",
            fn a_var -> "InAbsState (absMove #{cname} #{a_var}) (fst (step s #{a_var}))" end,
            fn act_key ->
              if act_key == pol_act do
                "(concrete-inv-step #{phi} s hq)"
              else
                "(c-abs-move-phase-safe #{phi} #{act_key} s hq refl)"
              end
            end
          )

        """
        def c-abs-move-sound-#{phi} : evidence
            Π (+ a : Action) → Π (+ s : State) → Π (_ : InTree (inv-tree-at #{phi}) s) →
            InAbsState (absMove #{cname} a) (fst (step s a)) :=
          λ (+ a : Action) → λ (+ s : State) → λ (hq : InTree (inv-tree-at #{phi}) s) →
            #{act_match}
        """
        |> String.trim_trailing()
      end)

    phase_arms =
      Enum.map_join(entries, "\n", fn {phi, cname, _pol_act, _coords} ->
        "      | #{cname} => c-abs-move-sound-#{phi} a s"
      end)

    safe_act_match =
      render_action_match(
        host.action_spec,
        "a",
        fn a_var -> "InAbsState (absMove absSafe #{a_var}) (fst (step s #{a_var}))" end,
        fn act_key ->
          if MapSet.member?(safe_keep_set, act_key) do
            "(let (h1, h2) = c-in-box-at-copy safe-box 0 s hq in c-box-sub-at-sound safe-box (step-box safe-box #{act_key}) 0 (fst (step s #{act_key})) (step-box-moves safe-box s #{act_key} h1 h2) refl)"
          else
            "tt"
          end
        end
      )

    """
    def InAbsState : spec Π (q : AbsState) → Π (+ s : State) → Type :=
      λ (q : AbsState) → λ (+ s : State) →
        match q motive (λ _ → Type)
    #{in_abs_arms}
          | absSafe => InBox safe-box s
          | absOut => Unit

    def c-abs-move-phase-safe : evidence
        Π (+ phi : Nat) → Π (+ a : Action) → Π (+ s : State) →
        Π (_ : InTree (inv-tree-at phi) s) →
        Π (_ : {box-sub-bool (step-box (phase-hull-at phi) a) safe-box ≡ true : Bool}) →
        InBox safe-box (fst (step s a)) :=
      λ (+ phi : Nat) → λ (+ a : Action) → λ (+ s : State) →
      λ (hq : InTree (inv-tree-at phi) s) →
      λ (hsub : {box-sub-bool (step-box (phase-hull-at phi) a) safe-box ≡ true : Bool}) →
        let (h1, h2) = c-in-tree-copy (inv-tree-at phi) s hq in
        c-box-sub-at-sound safe-box (step-box (phase-hull-at phi) a) 0 (fst (step s a))
          (step-box-moves (phase-hull-at phi) s a (c-in-tree-in-hull phi s h1) (concrete-inv-safe phi s h2))
          hsub

    #{phase_helper_defs}

    def abs-move-sound : evidence
        Π (+ q : AbsState) → Π (+ a : Action) → Π (+ s : State) →
        Π (_ : InAbsState q s) → InAbsState (absMove q a) (fst (step s a)) :=
      λ (+ q : AbsState) → λ (+ a : Action) → λ (+ s : State) →
        match q motive (λ (qx : AbsState) → Π (_ : InAbsState qx s) → InAbsState (absMove qx a) (fst (step s a)))
    #{phase_arms}
          | absSafe => λ (hq : InBox safe-box s) → #{safe_act_match}
          | absOut => λ (_ : Unit) → tt
    """
    |> String.trim_trailing()
  end

  defp build_action_reward_bound_defs(host, plan) do
    safe_keep_act = plan.safe_keep_act

    hi_defs =
      if host.has_reward_box_hi do
        "\n\n" <>
          ("""
           def abs-phase-action-reward-hi : evidence
               Π (+ phi : Nat) → Π (+ a : Action) → Π (+ s : State) →
               Π (_ : InTree (inv-tree-at phi) s) →
               Le (snd (step s a)) (reward-box-hi (phase-hull-at phi) a) :=
             λ (+ phi : Nat) → λ (+ a : Action) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
               let (h1, h2) = c-in-tree-copy (inv-tree-at phi) s h in
               reward-box-hi-sound (phase-hull-at phi) s a (c-in-tree-in-hull phi s h1) (concrete-inv-safe phi s h2)

           def abs-safe-action-reward-hi : evidence
               Π (+ a : Action) → Π (+ s : State) → Π (_ : InBox safe-box s) →
               Le (snd (step s a)) (reward-box-hi safe-box a) :=
             λ (+ a : Action) → λ (+ s : State) → λ (hs : InBox safe-box s) →
               let (h1, h2) = c-in-box-at-copy safe-box 0 s hs in
               reward-box-hi-sound safe-box s a h1 h2
           """
           |> String.trim_trailing())
      else
        ""
      end

    """
    def abs-safe-reward-sound : evidence
        Π (+ s : State) → Π (_ : InBox safe-box s) →
        Le absSafeReward (snd (step s (absPolicy absSafe))) :=
      λ (+ s : State) → λ (hs : InBox safe-box s) →
        let (h1, h2) = c-in-box-at-copy safe-box 0 s hs in
        reward-box-lo-sound safe-box s #{safe_keep_act} h1 h2

    def abs-phase-action-reward-lo : evidence
        Π (+ phi : Nat) → Π (+ a : Action) → Π (+ s : State) →
        Π (_ : InTree (inv-tree-at phi) s) →
        Le (reward-box-lo (phase-hull-at phi) a) (snd (step s a)) :=
      λ (+ phi : Nat) → λ (+ a : Action) → λ (+ s : State) → λ (h : InTree (inv-tree-at phi) s) →
        let (h1, h2) = c-in-tree-copy (inv-tree-at phi) s h in
        reward-box-lo-sound (phase-hull-at phi) s a (c-in-tree-in-hull phi s h1) (concrete-inv-safe phi s h2)

    def abs-safe-action-reward-lo : evidence
        Π (+ a : Action) → Π (+ s : State) → Π (_ : InBox safe-box s) →
        Le (reward-box-lo safe-box a) (snd (step s a)) :=
      λ (+ a : Action) → λ (+ s : State) → λ (hs : InBox safe-box s) →
        let (h1, h2) = c-in-box-at-copy safe-box 0 s hs in
        reward-box-lo-sound safe-box s a h1 h2#{hi_defs}
    """
    |> String.trim_trailing()
  end

  defp build_safe_corner_exit_defs(%{safe_corner_exits: nil}), do: ""
  defp build_safe_corner_exit_defs(%{safe_corner_exits: []}), do: ""

  defp build_safe_corner_exit_defs(%{safe_corner_exits: exits}) do
    tys =
      Enum.map(exits, fn {act, coords} ->
        st = "(mk-state #{Features.muro_nlist(coords)})"

        "{and (c-in-box-at-bool 0 safe-box #{st}) (not (c-in-box-at-bool 0 safe-box (fst (step #{st} #{act})))) ≡ true : Bool}"
      end)

    """
    def safe-corner-exit-witness : evidence
        #{fold_prod_type(tys)} :=
      #{fold_pair_expr(List.duplicate("refl", length(exits)))}
    """
    |> String.trim_trailing()
  end

  # ---------------------------------------------------------------------------
  # Concrete constant-action upper-bound dominance over all actions
  # ---------------------------------------------------------------------------

  defp build_const_dominance_defs(_host, _cegar, %{const_chains: nil}), do: ""

  defp build_const_dominance_defs(host, _cegar, %{const_chains: chains}) do
    actions = host.actions
    max_r_inv = chains |> Map.values() |> Enum.map(& &1.r_inv) |> Enum.max()
    max_trans = chains |> Map.values() |> Enum.map(& &1.trans) |> Enum.max()

    chain_defs =
      actions
      |> Enum.with_index()
      |> Enum.map_join("\n\n", fn {act, idx} ->
        %{steps: steps, inv: inv, r_inv: r_inv} = Map.fetch!(chains, act)

        """
        def const-chain-#{idx} : evidence BoxChain :=
          #{render_box_chain(steps, inv, r_inv)}

        def const-chain-init-sub-#{idx} : evidence {box-sub-bool init-box (chain-head const-chain-#{idx}) ≡ true : Bool} := refl

        def const-chain-valid-#{idx} : evidence {chain-valid-bool const-chain-#{idx} #{act} ≡ true : Bool} := refl

        def const-chain-steady-cap-#{idx} : evidence {c-le-nat (chain-steady-ub const-chain-#{idx}) #{max_r_inv} ≡ true : Bool} := refl

        def const-chain-trans-cap-#{idx} : evidence {c-le-nat (chain-transient-ub const-chain-#{idx}) #{max_trans} ≡ true : Bool} := refl
        """
        |> String.trim_trailing()
      end)

    idx_map = actions |> Enum.with_index() |> Map.new()

    chain_match =
      render_action_match(host.action_spec, "a", fn _ -> "BoxChain" end, fn act_key ->
        "const-chain-#{Map.fetch!(idx_map, act_key)}"
      end)

    init_sub_match =
      render_action_match(
        host.action_spec,
        "a",
        fn a_var ->
          "{box-sub-bool init-box (chain-head (const-chain #{a_var})) ≡ true : Bool}"
        end,
        fn act_key -> "const-chain-init-sub-#{Map.fetch!(idx_map, act_key)}" end
      )

    valid_match =
      render_action_match(
        host.action_spec,
        "a",
        fn a_var -> "{chain-valid-bool (const-chain #{a_var}) #{a_var} ≡ true : Bool}" end,
        fn act_key -> "const-chain-valid-#{Map.fetch!(idx_map, act_key)}" end
      )

    steady_cap_match =
      render_action_match(
        host.action_spec,
        "a",
        fn a_var ->
          "{c-le-nat (chain-steady-ub (const-chain #{a_var})) #{max_r_inv} ≡ true : Bool}"
        end,
        fn act_key -> "const-chain-steady-cap-#{Map.fetch!(idx_map, act_key)}" end
      )

    trans_cap_match =
      render_action_match(
        host.action_spec,
        "a",
        fn a_var ->
          "{c-le-nat (chain-transient-ub (const-chain #{a_var})) #{max_trans} ≡ true : Bool}"
        end,
        fn act_key -> "const-chain-trans-cap-#{Map.fetch!(idx_map, act_key)}" end
      )

    """


    -- Concrete upper-bound dominance over all constant-action policies from init-box
    data ChainSteps : Type where
      csloop : Π (+ b : Box) → ChainSteps
      csstep : Π (+ b : Box) → Π (+ rHi : Nat) → Π (+ rest : ChainSteps) → ChainSteps

    data BoxChain : Type where
      mkChain : Π (+ rInv : Nat) → Π (+ steps : ChainSteps) → BoxChain

    def steps-head : evidence Π (st : ChainSteps) → Box :=
      λ (st : ChainSteps) →
        match st motive (λ _ → Box)
          | csloop b => b
          | csstep b _ _ => b

    def chain-head : evidence Π (ch : BoxChain) → Box :=
      λ (ch : BoxChain) →
        match ch motive (λ _ → Box)
          | mkChain _ steps => steps-head steps

    def chain-steady-ub : evidence Π (ch : BoxChain) → Nat :=
      λ (ch : BoxChain) →
        match ch motive (λ _ → Nat)
          | mkChain rInv _ => rInv

    def steps-transient-ub : evidence Π (st : ChainSteps) → Π (+ rInv : Nat) → Nat :=
      λ (st : ChainSteps) → λ (+ rInv : Nat) →
        match st motive (λ _ → Nat)
          | csloop _ => 0
          | csstep _ rHi rest =>
              c-with-nat Nat (steps-transient-ub rest rInv) (λ (+ acc : Nat) →
                plus (minus rHi rInv) acc)

    def chain-transient-ub : evidence Π (ch : BoxChain) → Nat :=
      λ (ch : BoxChain) →
        match ch motive (λ _ → Nat)
          | mkChain rInv steps => steps-transient-ub steps rInv

    def chain-loop-valid-bool : evidence Π (+ b : Box) → Π (+ rInv : Nat) → Π (+ a : Action) → Bool :=
      λ (+ b : Box) → λ (+ rInv : Nat) → λ (+ a : Action) →
        and (and (box-sub-bool b safe-box) (box-sub-bool (step-box b a) b))
            (c-le-nat (reward-box-hi b a) rInv)

    def chain-step-valid-bool : evidence Π (+ b : Box) → Π (+ rHi : Nat) → Π (+ nxt : Box) → Π (+ a : Action) → Bool :=
      λ (+ b : Box) → λ (+ rHi : Nat) → λ (+ nxt : Box) → λ (+ a : Action) →
        and (and (box-sub-bool b safe-box) (box-sub-bool (step-box b a) nxt))
            (c-le-nat (reward-box-hi b a) rHi)

    def steps-valid-bool : evidence Π (st : ChainSteps) → Π (+ rInv : Nat) → Π (+ a : Action) → Bool :=
      λ (st : ChainSteps) → λ (+ rInv : Nat) → λ (+ a : Action) →
        match st motive (λ _ → Bool)
          | csloop b => chain-loop-valid-bool b rInv a
          | csstep b rHi rest =>
              and (chain-step-valid-bool b rHi (steps-head rest) a)
                  (steps-valid-bool rest rInv a)

    def chain-valid-bool : evidence Π (ch : BoxChain) → Π (+ a : Action) → Bool :=
      λ (ch : BoxChain) → λ (+ a : Action) →
        match ch motive (λ _ → Bool)
          | mkChain rInv steps => steps-valid-bool steps rInv a

    def const-rollout-return : evidence Π (n : Nat) → Π (+ a : Action) → Π (+ s : State) → Nat :=
      λ (n : Nat) →
        match n motive (λ _ → Π (+ a : Action) → Π (+ s : State) → Nat)
          | 0 => λ (+ _ : Action) → λ (+ _ : State) → 0
          | suc m => λ (+ a : Action) → λ (+ s : State) →
              plus (snd (step s a)) (const-rollout-return m a (fst (step s a)))

    def c-plus-4-swap : evidence
        Π (+ a : Nat) → Π (+ b : Nat) → Π (+ c : Nat) → Π (+ d : Nat) →
        {plus (plus a b) (plus c d) ≡ plus (plus a c) (plus b d) : Nat} :=
      λ (+ a : Nat) → λ (+ b : Nat) → λ (+ c : Nat) → λ (+ d : Nat) →
        c-eq-trans Nat (plus (plus a b) (plus c d)) (plus a (plus b (plus c d))) (plus (plus a c) (plus b d))
          (c-plus-assoc a b (plus c d))
          (c-eq-trans Nat (plus a (plus b (plus c d))) (plus a (plus c (plus b d))) (plus (plus a c) (plus b d))
            (cong Nat Nat (λ (z : Nat) → plus a z) (plus b (plus c d)) (plus c (plus b d))
              (c-plus-mid-swap b c d))
            (sym Nat (plus (plus a c) (plus b d)) (plus a (plus c (plus b d)))
              (c-plus-assoc a c (plus b d))))

    def c-times-suc-left : evidence
        Π (+ a : Nat) → Π (b : Nat) → {times (suc a) b ≡ plus b (times a b) : Nat} :=
      λ (+ a : Nat) → λ (b : Nat) →
        match b motive (λ (k : Nat) → {times (suc a) k ≡ plus k (times a k) : Nat})
          | 0 => refl
          | suc m =>
              cong Nat Nat (λ (z : Nat) → suc z)
                (plus a (times (suc a) m))
                (plus m (plus a (times a m)))
                (c-eq-trans Nat
                  (plus a (times (suc a) m))
                  (plus a (plus m (times a m)))
                  (plus m (plus a (times a m)))
                  (cong Nat Nat (λ (z : Nat) → plus a z)
                    (times (suc a) m) (plus m (times a m))
                    (c-times-suc-left a m))
                  (c-plus-mid-swap a m (times a m)))

    def c-steps-return-ub : evidence
        Π (n : Nat) → Π (st : ChainSteps) → Π (+ rInv : Nat) → Π (+ a : Action) → Π (+ s : State) →
        Π (_ : InBox (steps-head st) s) →
        Π (_ : {steps-valid-bool st rInv a ≡ true : Bool}) →
        Le (const-rollout-return n a s)
           (plus (times n rInv) (steps-transient-ub st rInv)) :=
      λ (n : Nat) →
        match n motive (λ (k : Nat) → Π (st : ChainSteps) → Π (+ rInv : Nat) → Π (+ a : Action) → Π (+ s : State) →
          Π (_ : InBox (steps-head st) s) →
          Π (_ : {steps-valid-bool st rInv a ≡ true : Bool}) →
          Le (const-rollout-return k a s)
             (plus (times k rInv) (steps-transient-ub st rInv)))
          | 0 => λ (st : ChainSteps) → λ (+ rInv : Nat) → λ (+ a : Action) → λ (+ s : State) →
                 λ (_ : InBox (steps-head st) s) → λ (_ : {steps-valid-bool st rInv a ≡ true : Bool}) → tt
          | suc m => λ (st : ChainSteps) →
              match st motive (λ (sx : ChainSteps) → Π (+ rInv : Nat) → Π (+ a : Action) → Π (+ s : State) →
                Π (_ : InBox (steps-head sx) s) →
                Π (_ : {steps-valid-bool sx rInv a ≡ true : Bool}) →
                Le (const-rollout-return (suc m) a s)
                   (plus (times (suc m) rInv) (steps-transient-ub sx rInv)))
                | csloop b => λ (+ rInv : Nat) → λ (+ a : Action) → λ (+ s : State) →
                    λ (hb : InBox b s) →
                    λ (hv : {chain-loop-valid-bool b rInv a ≡ true : Bool}) →
                      let (hv1, hv2) = c-eq-copy Bool (chain-loop-valid-bool b rInv a) true hv in
                      let (hpair, hrhiB) = c-andb-split
                        (and (box-sub-bool b safe-box) (box-sub-bool (step-box b a) b))
                        (c-le-nat (reward-box-hi b a) rInv) hv1 in
                      let (hsafeB, hloopB) = c-andb-split (box-sub-bool b safe-box) (box-sub-bool (step-box b a) b) hpair in
                      let (hb1, hb23) = c-in-box-at-copy b 0 s hb in
                      let (hb2, hb3) = c-in-box-at-copy b 0 s hb23 in
                      let (hs1, hs2) = c-in-box-at-copy safe-box 0 s (c-box-sub-at-sound safe-box b 0 s hb1 hsafeB) in
                      rewrite (c-times-suc-left m rInv)
                        motive (λ w → Le (plus (snd (step s a)) (const-rollout-return m a (fst (step s a)))) (plus w 0)) in
                      rewrite (c-plus-assoc rInv (times m rInv) 0)
                        motive (λ z → Le (plus (snd (step s a)) (const-rollout-return m a (fst (step s a)))) z) in
                      c-plus-mono
                        (snd (step s a)) rInv
                        (const-rollout-return m a (fst (step s a))) (plus (times m rInv) 0)
                        (le-trans (snd (step s a)) (reward-box-hi b a) rInv
                          (reward-box-hi-sound b s a hb2 hs1)
                          (c-le-true (reward-box-hi b a) rInv hrhiB))
                        (c-steps-return-ub m (csloop b) rInv a (fst (step s a))
                          (c-box-sub-at-sound b (step-box b a) 0 (fst (step s a))
                            (step-box-moves b s a hb3 hs2) hloopB)
                          hv2)
                | csstep b rHi rest => λ (+ rInv : Nat) → λ (+ a : Action) → λ (+ s : State) →
                    λ (hb : InBox b s) →
                    λ (hv : {and (chain-step-valid-bool b rHi (steps-head rest) a) (steps-valid-bool rest rInv a) ≡ true : Bool}) →
                      let (hstepAll, hrestV) = c-andb-split
                        (chain-step-valid-bool b rHi (steps-head rest) a)
                        (steps-valid-bool rest rInv a) hv in
                      let (hpair, hrhiB) = c-andb-split
                        (and (box-sub-bool b safe-box) (box-sub-bool (step-box b a) (steps-head rest)))
                        (c-le-nat (reward-box-hi b a) rHi) hstepAll in
                      let (hsafeB, hstepB) = c-andb-split (box-sub-bool b safe-box) (box-sub-bool (step-box b a) (steps-head rest)) hpair in
                      let (hb1, hb23) = c-in-box-at-copy b 0 s hb in
                      let (hb2, hb3) = c-in-box-at-copy b 0 s hb23 in
                      let (hs1, hs2) = c-in-box-at-copy safe-box 0 s (c-box-sub-at-sound safe-box b 0 s hb1 hsafeB) in
                      rewrite (c-times-suc-left m rInv)
                        motive (λ w → Le (plus (snd (step s a)) (const-rollout-return m a (fst (step s a)))) (plus w (c-with-nat Nat (steps-transient-ub rest rInv) (λ (+ acc : Nat) → plus (minus rHi rInv) acc)))) in
                      rewrite (c-with-nat-eq Nat (steps-transient-ub rest rInv) (λ (+ acc : Nat) → plus (minus rHi rInv) acc))
                        motive (λ w → Le (plus (snd (step s a)) (const-rollout-return m a (fst (step s a)))) (plus (plus rInv (times m rInv)) w)) in
                      rewrite (sym Nat
                                 (plus (plus rInv (minus rHi rInv))
                                       (plus (times m rInv) (steps-transient-ub rest rInv)))
                                 (plus (plus rInv (times m rInv))
                                       (plus (minus rHi rInv) (steps-transient-ub rest rInv)))
                                 (c-plus-4-swap rInv (minus rHi rInv) (times m rInv) (steps-transient-ub rest rInv)))
                        motive (λ z → Le (plus (snd (step s a)) (const-rollout-return m a (fst (step s a)))) z) in
                      c-plus-mono
                        (snd (step s a))
                        (plus rInv (minus rHi rInv))
                        (const-rollout-return m a (fst (step s a)))
                        (plus (times m rInv) (steps-transient-ub rest rInv))
                        (le-trans (snd (step s a)) rHi
                          (plus rInv (minus rHi rInv))
                          (le-trans (snd (step s a)) (reward-box-hi b a) rHi
                            (reward-box-hi-sound b s a hb2 hs1)
                            (c-le-true (reward-box-hi b a) rHi hrhiB))
                          (c-le-plus-minus rHi rInv))
                        (c-steps-return-ub m rest rInv a (fst (step s a))
                          (c-box-sub-at-sound (steps-head rest) (step-box b a) 0 (fst (step s a))
                            (step-box-moves b s a hb3 hs2) hstepB)
                          hrestV)

    def c-chain-return-ub : evidence
        Π (n : Nat) → Π (ch : BoxChain) → Π (+ a : Action) → Π (+ s : State) →
        Π (_ : InBox (chain-head ch) s) →
        Π (_ : {chain-valid-bool ch a ≡ true : Bool}) →
        Le (const-rollout-return n a s)
           (plus (times n (chain-steady-ub ch)) (chain-transient-ub ch)) :=
      λ (n : Nat) → λ (ch : BoxChain) →
        match ch motive (λ (cx : BoxChain) → Π (+ a : Action) → Π (+ s : State) →
          Π (_ : InBox (chain-head cx) s) →
          Π (_ : {chain-valid-bool cx a ≡ true : Bool}) →
          Le (const-rollout-return n a s)
             (plus (times n (chain-steady-ub cx)) (chain-transient-ub cx)))
          | mkChain rInv steps => λ (+ a : Action) → λ (+ s : State) →
              λ (hb : InBox (steps-head steps) s) → λ (hv : {steps-valid-bool steps rInv a ≡ true : Bool}) →
                c-steps-return-ub n steps rInv a s hb hv

    #{chain_defs}

    def const-chain : evidence Π (+ a : Action) → BoxChain :=
      λ (+ a : Action) → #{chain_match}

    def const-chain-init-sub : evidence Π (+ a : Action) → {box-sub-bool init-box (chain-head (const-chain a)) ≡ true : Bool} :=
      λ (+ a : Action) → #{init_sub_match}

    def const-chain-valid : evidence Π (+ a : Action) → {chain-valid-bool (const-chain a) a ≡ true : Bool} :=
      λ (+ a : Action) → #{valid_match}

    def concrete-const-return-ub : evidence
        Π (n : Nat) → Π (+ a : Action) → Π (+ s : State) → Π (_ : InBox init-box s) →
        Le (const-rollout-return n a s)
           (plus (times n (chain-steady-ub (const-chain a)))
                 (chain-transient-ub (const-chain a))) :=
      λ (n : Nat) → λ (+ a : Action) → λ (+ s : State) → λ (hi : InBox init-box s) →
        c-chain-return-ub n (const-chain a) a s
          (c-box-sub-at-sound (chain-head (const-chain a)) init-box 0 s hi (const-chain-init-sub a))
          (const-chain-valid a)

    def const-steady-le-cap : evidence Π (+ a : Action) → Le (chain-steady-ub (const-chain a)) #{max_r_inv} :=
      λ (+ a : Action) →
        c-le-true (chain-steady-ub (const-chain a)) #{max_r_inv} (#{steady_cap_match})

    def const-trans-le-cap : evidence Π (+ a : Action) → Le (chain-transient-ub (const-chain a)) #{max_trans} :=
      λ (+ a : Action) →
        c-le-true (chain-transient-ub (const-chain a)) #{max_trans} (#{trans_cap_match})

    def const-cap-lt-cert : evidence
        Le (suc (plus (times horizon #{max_r_inv}) #{max_trans}))
           (minus (times cert-rate-num horizon) cert-phi-max) := tt

    def concrete-const-ub-lt-cert : evidence
        Π (+ a : Action) →
        Le (suc (plus (times horizon (chain-steady-ub (const-chain a)))
                      (chain-transient-ub (const-chain a))))
           (minus (times cert-rate-num horizon) cert-phi-max) :=
      λ (+ a : Action) →
        le-trans
          (suc (plus (times horizon (chain-steady-ub (const-chain a)))
                     (chain-transient-ub (const-chain a))))
          (suc (plus (times horizon #{max_r_inv}) #{max_trans}))
          (minus (times cert-rate-num horizon) cert-phi-max)
          (c-plus-mono
            (times horizon (chain-steady-ub (const-chain a)))
            (times horizon #{max_r_inv})
            (chain-transient-ub (const-chain a))
            #{max_trans}
            (c-times-mono-right horizon (chain-steady-ub (const-chain a)) #{max_r_inv} (const-steady-le-cap a))
            (const-trans-le-cap a))
          const-cap-lt-cert

    def concrete-init-beats-all-const-actions : evidence
        Π (+ a : Action) → Π (+ s : State) → Π (_ : InBox init-box s) →
        Le (suc (const-rollout-return horizon a s)) (rollout-return horizon 0 s) :=
      λ (+ a : Action) → λ (+ s : State) → λ (hi : InBox init-box s) →
        let (hi1, hi2) = c-in-box-at-copy init-box 0 s hi in
        le-trans
          (suc (const-rollout-return horizon a s))
          (suc (plus (times horizon (chain-steady-ub (const-chain a)))
                     (chain-transient-ub (const-chain a))))
          (rollout-return horizon 0 s)
          (concrete-const-return-ub horizon a s hi1)
          (le-trans
            (suc (plus (times horizon (chain-steady-ub (const-chain a)))
                       (chain-transient-ub (const-chain a))))
            (minus (times cert-rate-num horizon) cert-phi-max)
            (rollout-return horizon 0 s)
            (concrete-const-ub-lt-cert a)
            (rewrite (sym Nat (times 1 (rollout-return horizon 0 s)) (rollout-return horizon 0 s)
                        (c-times-one-left (rollout-return horizon 0 s)))
               motive (λ z → Le (minus (times cert-rate-num horizon) cert-phi-max) z) in
             concrete-init-horizon-net-progress s hi2))
    """
    |> String.trim_trailing()
  end

  defp render_box_chain(steps, inv, r_inv) do
    "(mkChain #{r_inv} #{render_chain_steps(steps, inv)})"
  end

  defp render_chain_steps([], inv), do: "(csloop #{Book.render_box(inv)})"

  defp render_chain_steps([{b, r_hi} | rest], inv) do
    "(csstep #{Book.render_box(b)} #{r_hi} #{render_chain_steps(rest, inv)})"
  end

  # ---------------------------------------------------------------------------
  # Planning helpers (executed at synthesis time in Elixir)
  # ---------------------------------------------------------------------------

  defp extract_phase_entries(cegar, period) do
    by_phase =
      cegar.witnesses
      |> Enum.group_by(fn {{phi, _act}, _coords} -> phi end)

    if Enum.all?(0..(period - 1), fn phi -> match?([_], Map.get(by_phase, phi)) end) do
      entries =
        Enum.map(0..(period - 1), fn phi ->
          [{{^phi, act}, coords}] = Map.fetch!(by_phase, phi)
          {phi, "absPhase-#{phi}", act, coords}
        end)

      {:ok, entries}
    else
      :error
    end
  end

  defp compute_phase_hulls(_host, cegar, period) do
    hulls =
      Enum.reduce_while(0..(period - 1), %{}, fn phi, acc ->
        case tree_hull(Map.fetch!(cegar.trees, phi)) do
          nil -> {:halt, :error}
          hull -> {:cont, Map.put(acc, phi, hull)}
        end
      end)

    case hulls do
      :error -> :error
      map -> {:ok, map}
    end
  end

  defp tree_hull(:fail), do: nil
  defp tree_hull({:leaf, box, _pot}), do: box

  defp tree_hull({:split, _d, _c, l, r}) do
    case {tree_hull(l), tree_hull(r)} do
      {nil, b} -> b
      {a, nil} -> a
      {a, b} -> box_hull(a, b)
    end
  end

  defp all_phase_actions_stay_in_safe_box?(host, phase_hulls, period) do
    Enum.all?(0..(period - 1), fn phi ->
      hull = Map.fetch!(phase_hulls, phi)

      Enum.all?(host.actions, fn act ->
        box_sub?(host.step_box.(hull, act), host.safe_box)
      end)
    end)
  end

  defp all_phase_witnesses_separate_actions?(host, cegar, entries, period) do
    Enum.all?(entries, fn {phi, _cname, pol_act, coords} ->
      nxt_tree = Map.fetch!(cegar.trees, rem(phi + 1, period))
      st = host.mk_state.(coords)

      Enum.all?(host.actions, fn act ->
        {s2, _r} = host.step.(st, act)
        c2 = host.get_coords.(s2)
        in_next = Cegar.in_tree?(nxt_tree, c2)

        if act == pol_act do
          in_next
        else
          not in_next and in_box?(host.safe_box, c2)
        end
      end)
    end)
  end

  defp partition_safe_box_actions(host) do
    {keep, exit_acts} =
      Enum.split_with(host.actions, fn act ->
        box_sub?(host.step_box.(host.safe_box, act), host.safe_box)
      end)

    if keep != [] do
      {:ok, keep, exit_acts}
    else
      :error
    end
  end

  defp pick_safe_keep_action(host, keep_actions, cegar) do
    scored =
      keep_actions
      |> Enum.map(fn act -> {act, host.reward_box_lo.(host.safe_box, act)} end)
      |> Enum.sort_by(fn {act, rlo} -> {-rlo, act} end)

    case scored do
      [{best_act, rlo} | _] when rlo > 0 and rlo <= cegar.cert_rate_num ->
        # Every other safe-keeping action must have the same tier reward or we
        # require unique safe-keeping action so absSafeReward is unambiguous.
        if length(keep_actions) == 1 do
          {:ok, best_act, rlo}
        else
          :error
        end

      _ ->
        :error
    end
  end

  defp find_safe_witness(host, inv_tree_0) do
    candidates = box_corners_and_edges(host.safe_box)

    case Enum.find(candidates, fn c ->
           in_box?(host.safe_box, c) and
             not Cegar.in_tree?(inv_tree_0, c) and
             host.get_coords.(host.mk_state.(c)) == c
         end) do
      nil -> :error
      c -> {:ok, c}
    end
  end

  defp find_out_witness(host) do
    mid = Enum.map(host.safe_box, fn {lo, hi} -> div(lo + hi, 2) end)

    candidates =
      Enum.flat_map(0..(host.num_dims - 1), fn d ->
        {lo, hi} = Enum.at(host.safe_box, d)
        c_hi = List.replace_at(mid, d, hi + 1)
        c_lo = if lo > 0, do: [List.replace_at(mid, d, lo - 1)], else: []
        [c_hi | c_lo]
      end)

    case Enum.find(candidates, fn c ->
           not in_box?(host.safe_box, c) and
             host.get_coords.(host.mk_state.(c)) == c
         end) do
      nil -> :error
      c -> {:ok, c}
    end
  end

  defp find_safe_corner_exits(_host, []), do: nil

  defp find_safe_corner_exits(host, exit_actions) do
    corners = box_corners_and_edges(host.safe_box)

    found =
      Enum.reduce_while(exit_actions, [], fn act, acc ->
        wit =
          Enum.find(corners, fn c ->
            if in_box?(host.safe_box, c) and host.get_coords.(host.mk_state.(c)) == c do
              {s2, _r} = host.step.(host.mk_state.(c), act)
              not in_box?(host.safe_box, host.get_coords.(s2))
            else
              false
            end
          end)

        case wit do
          nil -> {:halt, nil}
          c -> {:cont, [{act, c} | acc]}
        end
      end)

    case found do
      nil -> nil
      list -> Enum.reverse(list)
    end
  end

  defp find_const_action_chains(host, cegar) do
    if not host.has_reward_box_hi do
      nil
    else
      cert_horizon_lo = cegar.cert_rate_num * host.horizon - cegar.phi_max

      if cert_horizon_lo <= 0 do
        nil
      else
        result =
          Enum.reduce_while(host.actions, %{}, fn act, acc ->
            case find_single_const_chain(host, act, cert_horizon_lo) do
              nil -> {:halt, nil}
              chain -> {:cont, Map.put(acc, act, chain)}
            end
          end)

        case result do
          nil ->
            nil

          chains ->
            max_r_inv = chains |> Map.values() |> Enum.map(& &1.r_inv) |> Enum.max()
            max_trans = chains |> Map.values() |> Enum.map(& &1.trans) |> Enum.max()
            if max_r_inv * host.horizon + max_trans < cert_horizon_lo, do: chains, else: nil
        end
      end
    end
  end

  defp find_single_const_chain(host, act, cert_horizon_lo) do
    max_k = 36
    # Forward-roll init-box up to max_k steps.
    rolled = Enum.scan(1..max_k, host.init_box, fn _, b -> host.step_box.(b, act) end)
    boxes = [host.init_box | rolled]

    Enum.find_value(0..max_k, fn k ->
      prefix = Enum.take(boxes, k)
      seed = Enum.at(boxes, k)

      if Enum.all?(prefix, &box_sub?(&1, host.safe_box)) and box_sub?(seed, host.safe_box) do
        inv = close_box_under_step(host, act, seed, 40)

        if inv != nil and box_sub?(inv, host.safe_box) and box_sub?(host.step_box.(inv, act), inv) do
          r_inv = host.reward_box_hi.(inv, act)

          steps = Enum.map(prefix, fn b -> {b, host.reward_box_hi.(b, act)} end)

          trans =
            steps
            |> Enum.map(fn {_b, r_hi} -> max(0, r_hi - r_inv) end)
            |> Enum.sum()

          if r_inv * host.horizon + trans < cert_horizon_lo do
            %{steps: steps, inv: inv, r_inv: r_inv, trans: trans}
          end
        end
      end
    end)
  end

  defp close_box_under_step(host, act, seed, max_iters) do
    Enum.reduce_while(1..max_iters, seed, fn _, cur ->
      nb = host.step_box.(cur, act)

      cond do
        box_sub?(nb, cur) ->
          {:halt, cur}

        not box_sub?(nb, host.safe_box) ->
          {:halt, nil}

        true ->
          {:cont, box_hull(cur, nb)}
      end
    end)
    |> case do
      nil ->
        nil

      box ->
        if box_sub?(host.step_box.(box, act), box), do: box, else: nil
    end
  end

  defp box_corners_and_edges(box) do
    n = length(box)
    mid = Enum.map(box, fn {lo, hi} -> div(lo + hi, 2) end)

    # Full corners when n <= 6 (at most 64 points), otherwise extreme faces + corners.
    corners =
      if n <= 6 do
        Enum.reduce(box, [[]], fn {lo, hi}, acc ->
          vals = if lo == hi, do: [lo], else: [lo, hi]
          for p <- acc, v <- vals, do: p ++ [v]
        end)
      else
        [
          Enum.map(box, &elem(&1, 0)),
          Enum.map(box, &elem(&1, 1))
        ]
      end

    axis_extremes =
      Enum.flat_map(0..(n - 1), fn d ->
        {lo, hi} = Enum.at(box, d)
        [List.replace_at(mid, d, lo), List.replace_at(mid, d, hi)]
      end)

    Enum.uniq(corners ++ axis_extremes)
  end

  defp box_sub?(a, b) do
    Enum.zip(a, b) |> Enum.all?(fn {{l1, h1}, {l2, h2}} -> l1 >= l2 and h1 <= h2 end)
  end

  defp box_hull(a, b) do
    Enum.zip(a, b) |> Enum.map(fn {{l1, h1}, {l2, h2}} -> {min(l1, l2), max(h1, h2)} end)
  end

  defp in_box?(box, coords) do
    Enum.zip(box, coords) |> Enum.all?(fn {{lo, hi}, v} -> v >= lo and v <= hi end)
  end

  # ---------------------------------------------------------------------------
  # Symbolic tierMax-based Bellman fixed-point proof builders (O(k))
  # ---------------------------------------------------------------------------

  defp build_bellman_to_tier([a_last], _idx) do
    "(c-absReward-of-tier (absMove s #{a_last}))"
  end

  defp build_bellman_to_tier([a | rest], idx) do
    rest_tier = fold_tier_max_expr(Enum.map(rest, fn r -> "(absTier (absMove s #{r}))" end))
    rest_pf = build_bellman_to_tier(rest, idx + 1)

    "(rewrite #{rest_pf} motive (λ z#{idx} → {max (absReward (absMove s #{a})) z#{idx} ≡ tierReward (tierMax (absTier (absMove s #{a})) #{rest_tier}) : Nat}) in c-absReward-max-tier (absMove s #{a}) #{rest_tier})"
  end

  defp build_bellman_phase_tier(cname, actions, pol_act) do
    j = Enum.find_index(actions, &(&1 == pol_act))
    terms = Enum.map(actions, fn a -> "(absTier (absMove #{cname} #{a}))" end)

    pf_from_j =
      if j == length(actions) - 1 do
        "(c-absMove-policy-tier #{cname})"
      else
        rest_j = fold_tier_max_expr(Enum.drop(terms, j + 1))

        "(rewrite (c-absMove-policy-tier #{cname}) motive (λ z → {tierMax z #{rest_j} ≡ qtTube : QTier}) in refl)"
      end

    if j == 0 do
      pf_from_j
    else
      Enum.reduce((j - 1)..0//-1, pf_from_j, fn i, acc ->
        e_i = Enum.at(terms, i)

        "(rewrite #{acc} motive (λ z#{i} → {tierMax #{e_i} z#{i} ≡ qtTube : QTier}) in c-tierMax-tube-r #{e_i})"
      end)
    end
  end

  defp build_bellman_safe_tier(actions, safe_keep_act) do
    j = Enum.find_index(actions, &(&1 == safe_keep_act))
    terms = Enum.map(actions, fn a -> "(absTier (absMove absSafe #{a}))" end)

    pf_from_j =
      if j == length(actions) - 1 do
        "(c-absMove-policy-tier absSafe)"
      else
        tail_acts = Enum.drop(actions, j + 1)
        rest_j = fold_tier_max_expr(Enum.drop(terms, j + 1))
        pf_rest = build_safe_tail_le(tail_acts)

        "(rewrite (c-absMove-policy-tier absSafe) motive (λ z → {tierMax z #{rest_j} ≡ qtSafe : QTier}) in c-tierMax-le-safe-comm #{rest_j} #{pf_rest})"
      end

    if j == 0 do
      pf_from_j
    else
      Enum.reduce((j - 1)..0//-1, pf_from_j, fn i, acc ->
        e_i = Enum.at(terms, i)
        a_i = Enum.at(actions, i)

        "(rewrite #{acc} motive (λ z#{i} → {tierMax #{e_i} z#{i} ≡ qtSafe : QTier}) in c-absMove-safe-tier-le #{a_i})"
      end)
    end
  end

  defp build_safe_tail_le([a_last]), do: "(c-absMove-safe-tier-le #{a_last})"

  defp build_safe_tail_le([a | rest]) do
    rest_expr = fold_tier_max_expr(Enum.map(rest, fn r -> "(absTier (absMove absSafe #{r}))" end))

    "(c-tierMax-le-safe-comb (absTier (absMove absSafe #{a})) #{rest_expr} (c-absMove-safe-tier-le #{a}) #{build_safe_tail_le(rest)})"
  end

  # ---------------------------------------------------------------------------
  # Small rendering helpers (matching BookGraded conventions)
  # ---------------------------------------------------------------------------

  defp fold_max_expr([single]), do: single
  defp fold_max_expr([head | rest]), do: "(max #{head} #{fold_max_expr(rest)})"

  defp fold_tier_max_expr([single]), do: single
  defp fold_tier_max_expr([head | rest]), do: "(tierMax #{head} #{fold_tier_max_expr(rest)})"

  defp fold_pair_expr([single]), do: single
  defp fold_pair_expr([head | rest]), do: "(#{head}, #{fold_pair_expr(rest)})"

  defp fold_prod_type([single]), do: single
  defp fold_prod_type([head | rest]), do: "#{head} ×\n    (#{fold_prod_type(rest)})"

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

  defp render_action_match(%{kind: :flat, actions: actions}, expr, motive_fn, arm_fn) do
    arms = Enum.map_join(actions, " ", fn a -> "| #{a} => #{arm_fn.(a)}" end)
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
end
