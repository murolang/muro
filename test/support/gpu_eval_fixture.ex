defmodule Muro.Test.GpuEvalFixture do
  @moduledoc false

  # Checked 2D flat-action graded numeric book with U32 SoA GPU kernels and
  # wide per-step rewards (1_000_000_000 / 1_500_000_000) so multi-step sums
  # exceed 2^32 - 1 (exercising GpuEval's generic DAG extractor and widened
  # 64-bit reward accumulator outside Swimmer).
  def wide_2d_book do
    """
    import "std:gpu.muro"
    import "std:ord.muro"
    import "std:word.muro"

    data State : Type where
      mkS2 : Π (+ x0 : Nat) → Π (+ x1 : Nat) → State

    def getX0 : run Π (s : State) → Nat :=
      λ (s : State) → match s motive (λ _ → Nat) | mkS2 x0 _ => x0

    def getX1 : run Π (s : State) → Nat :=
      λ (s : State) → match s motive (λ _ → Nat) | mkS2 _ x1 => x1

    data Action : Type where
      actA : Action
      actB : Action

    def actToU32 : run Π (a : Action) → U32 :=
      λ (a : Action) →
        match a motive (λ _ → U32)
          | actA => toU32 0
          | actB => toU32 1

    data Box : Type where
      bnil  : Box
      bcons : Π (+ lo : Nat) → Π (+ hi : Nat) → Π (+ rest : Box) → Box

    data NList : Type where
      nnil  : NList
      ncons : Π (+ w : Nat) → Π (+ rest : NList) → NList

    data StayOrMove (A : Type) (B : Type) : Type where
      moved  : A → StayOrMove A B
      stayed : B → StayOrMove A B

    def num-dims        : run Nat := 2
    def state-bias      : run Nat := 100
    def horizon         : run Nat := 20
    def reward-offset   : run Nat := 1000000000
    def target-rate-num : run Nat := 1100000000
    def target-rate-den : run Nat := 1

    def get-dim : run Π (+ s : State) → Π (+ d : Nat) → Nat :=
      λ (+ s : State) → λ (+ d : Nat) →
        match d motive (λ _ → Nat)
          | 0 => getX0 s
          | suc d1 =>
              (match d1 motive (λ _ → Nat)
                | 0 => getX1 s
                | suc _ => 0)

    def mk-state : run Π (+ coords : NList) → State :=
      λ (+ coords : NList) →
        match coords motive (λ _ → State)
          | nnil => mkS2 100 100
          | ncons u0 r0 =>
              (match r0 motive (λ _ → State)
                | nnil => mkS2 u0 100
                | ncons u1 _ => mkS2 u0 u1)

    def init-box : run Box :=
      bcons 98 102 (bcons 98 102 bnil)

    def safe-box : run Box :=
      bcons 80 120 (bcons 80 120 bnil)

    def InBoxAt : spec Π (d : Nat) → Π (b : Box) → Π (+ s : State) → Type :=
      λ (d : Nat) → λ (b : Box) → λ (+ s : State) →
        match b motive (λ _ → Type)
          | bnil => Unit
          | bcons lo hi rest =>
              (Le lo (get-dim s d) × Le (get-dim s d) hi) × InBoxAt (suc d) rest s

    def InBox : spec Π (b : Box) → Π (+ s : State) → Type :=
      λ (b : Box) → λ (+ s : State) → InBoxAt 0 b s

    def step-state : run Π (+ s : State) → Π (+ a : Action) → State :=
      λ (+ s : State) → λ (+ a : Action) →
        match a motive (λ _ → State)
          | actA => mkS2 (plus (getX0 s) 1) (getX1 s)
          | actB => mkS2 (minus (getX0 s) 1) (plus (getX1 s) 5)

    def step-reward : run Π (+ s : State) → Π (+ a : Action) → Nat :=
      λ (+ s : State) → λ (+ a : Action) →
        match a motive (λ _ → Nat)
          | actA => 1000000000
          | actB => 1500000000

    def step : run Π (+ s : State) → Π (+ a : Action) → State × Nat :=
      λ (+ s : State) → λ (+ a : Action) →
        (step-state s a, step-reward s a)

    def step-box : run Π (+ b : Box) → Π (+ a : Action) → Box :=
      λ (+ b : Box) → λ (+ a : Action) →
        match b motive (λ _ → Box)
          | bnil => bnil
          | bcons lo0 hi0 r0 =>
              (match r0 motive (λ _ → Box)
                | bnil => bnil
                | bcons lo1 hi1 _ =>
                    (match a motive (λ _ → Box)
                      | actA => bcons (plus lo0 1) (plus hi0 1) (bcons lo1 hi1 bnil)
                      | actB => bcons (minus lo0 1) (minus hi0 1) (bcons (plus lo1 5) (plus hi1 5) bnil)))

    def reward-box-lo : run Π (+ b : Box) → Π (+ a : Action) → Nat :=
      λ (+ b : Box) → λ (+ a : Action) →
        match a motive (λ _ → Nat)
          | actA => 1000000000
          | actB => 1500000000

    def w2-minus1-mono : evidence Π (a : Nat) → Π (b : Nat) → Π (_ : Le a b) → Le (minus a 1) (minus b 1) :=
      λ (a : Nat) →
        match a motive (λ (x : Nat) → Π (b : Nat) → Π (_ : Le x b) → Le (minus x 1) (minus b 1))
          | 0 => λ (b : Nat) → λ (_ : Unit) → tt
          | suc a1 => λ (b : Nat) →
              match b motive (λ (y : Nat) → Π (_ : Le (suc a1) y) → Le a1 (minus y 1))
                | 0 => λ (h : Empty) → matchEmpty h motive (λ _ → Le a1 0)
                | suc b1 => λ (h : Le a1 b1) → h

    def step-box-sound : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        StayOrMove (InBox (step-box b a) (fst (step s a))) (InBox b (fst (step s a))) :=
      λ (+ b : Box) →
        match b motive (λ (bx : Box) → Π (+ s : State) → Π (+ a : Action) →
          Π (_ : InBox bx s) → Π (_ : InBox safe-box s) →
          StayOrMove (InBox (step-box bx a) (fst (step s a))) (InBox bx (fst (step s a))))
          | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : Unit) → λ (_ : InBox safe-box s) → moved tt
          | bcons lo0 hi0 r0 =>
              (match r0 motive (λ (rx0 : Box) → Π (+ s : State) → Π (+ a : Action) →
                 Π (_ : InBox (bcons lo0 hi0 rx0) s) → Π (_ : InBox safe-box s) →
                 StayOrMove (InBox (step-box (bcons lo0 hi0 rx0) a) (fst (step s a)))
                            (InBox (bcons lo0 hi0 rx0) (fst (step s a))))
                | bnil => λ (+ s : State) → λ (+ a : Action) → λ (_ : InBox (bcons lo0 hi0 bnil) s) → λ (_ : InBox safe-box s) → moved tt
                | bcons lo1 hi1 rest1 => λ (+ s : State) → λ (+ a : Action) →
                    λ (hb : (Le lo0 (getX0 s) × Le (getX0 s) hi0) × ((Le lo1 (getX1 s) × Le (getX1 s) hi1) × InBoxAt 2 rest1 s)) →
                    λ (_ : InBox safe-box s) →
                      let (h0, hr) = hb in
                      let (hlo0, hhi0) = h0 in
                      let (h1, _) = hr in
                      let (hlo1, hhi1) = h1 in
                      (match a motive (λ (act : Action) →
                         StayOrMove (InBox (step-box (bcons lo0 hi0 (bcons lo1 hi1 rest1)) act) (step-state s act))
                                    (InBox (bcons lo0 hi0 (bcons lo1 hi1 rest1)) (step-state s act)))
                        | actA =>
                            moved ((plus-mono-left lo0 (getX0 s) 1 hlo0, plus-mono-left (getX0 s) hi0 1 hhi0),
                                   ((hlo1, hhi1), tt))
                        | actB =>
                            moved ((w2-minus1-mono lo0 (getX0 s) hlo0, w2-minus1-mono (getX0 s) hi0 hhi0),
                                   ((plus-mono-left lo1 (getX1 s) 5 hlo1, plus-mono-left (getX1 s) hi1 5 hhi1), tt))))

    def reward-box-lo-sound : evidence
        Π (+ b : Box) → Π (+ s : State) → Π (+ a : Action) →
        Π (_ : InBox b s) → Π (_ : InBox safe-box s) →
        Le (reward-box-lo b a) (snd (step s a)) :=
      λ (+ b : Box) → λ (+ s : State) → λ (+ a : Action) →
      λ (_ : InBox b s) → λ (_ : InBox safe-box s) →
        match a motive (λ (act : Action) → Le (reward-box-lo b act) (step-reward s act))
          | actA => le-refl 1000000000
          | actB => le-refl 1500000000

    -- Batched U32 SoA GPU step and reward kernels (emitted via Muro.Emit.Wgsl.write/3).
    def nextX0U32 : run Π (+ x0 : U32) → Π (+ act : U32) → U32 :=
      λ (+ x0 : U32) → λ (+ act : U32) →
        match (eqi act (toU32 0)) motive (λ _ → U32)
          | wtrue => addi x0 (toU32 1)
          | wfalse => subi x0 (toU32 1)

    def nextX1U32 : run Π (+ x1 : U32) → Π (+ act : U32) → U32 :=
      λ (+ x1 : U32) → λ (+ act : U32) →
        match (eqi act (toU32 0)) motive (λ _ → U32)
          | wtrue => x1
          | wfalse => addi x1 (toU32 5)

    def rewU32 : run Π (+ act : U32) → U32 :=
      λ (+ act : U32) →
        match (eqi act (toU32 0)) motive (λ _ → U32)
          | wtrue => toU32 1000000000
          | wfalse => toU32 1500000000

    def batchNextX0 : run Π (- n : Nat) → Π (x0s : Vec U32 n) → Π (acts : Vec U32 n) → Vec U32 n :=
      λ (- n : Nat) → λ (x0s : Vec U32 n) → λ (acts : Vec U32 n) →
        gzip U32 U32 U32 n x0s (λ (x : U32) → λ (a : U32) → nextX0U32 x a) acts

    def batchNextX1 : run Π (- n : Nat) → Π (x1s : Vec U32 n) → Π (acts : Vec U32 n) → Vec U32 n :=
      λ (- n : Nat) → λ (x1s : Vec U32 n) → λ (acts : Vec U32 n) →
        gzip U32 U32 U32 n x1s (λ (x : U32) → λ (a : U32) → nextX1U32 x a) acts

    def batchRew : run Π (- n : Nat) → Π (acts : Vec U32 n) → Vec U32 n :=
      λ (- n : Nat) → λ (acts : Vec U32 n) →
        gmap U32 U32 n (λ (a : U32) → rewU32 a) acts

    data BatchState : Nat → Type where
      batchState : Π (n : Nat) → Π (+ x0s : Vec U32 n) → Π (+ x1s : Vec U32 n) → BatchState n

    def batchStep : run Π (- n : Nat) → Π (bs : BatchState n) → Π (+ acts : Vec U32 n) → BatchState n :=
      λ (- n : Nat) → λ (bs : BatchState n) → λ (+ acts : Vec U32 n) →
        (match bs motive (λ (k : Nat) → λ (_ : BatchState k) → Π (+ as : Vec U32 k) → BatchState k)
          | batchState m x0s x1s => λ (+ as : Vec U32 m) →
              batchState m (batchNextX0 m x0s as) (batchNextX1 m x1s as)) acts

    def batchStepReward : run Π (- n : Nat) → Π (bs : BatchState n) → Π (+ acts : Vec U32 n) → Vec U32 n :=
      λ (- n : Nat) → λ (bs : BatchState n) → λ (+ acts : Vec U32 n) →
        (match bs motive (λ (k : Nat) → λ (_ : BatchState k) → Π (+ as : Vec U32 k) → Vec U32 k)
          | batchState m _ _ => λ (+ as : Vec U32 m) → batchRew m as) acts
    """
  end
end
