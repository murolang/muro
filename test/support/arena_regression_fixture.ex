defmodule Muro.ArenaRegressionFixture do
  @moduledoc false

  def book do
    """
    import "std:gpu.muro"

    data Quad4 : Type where
      quad4 : Π (+a : U32) → Π (+b : U32) → Π (+c : U32) → Π (+d : U32) → Quad4

    data Big7 : Type where
      big7 :
        Π (+x0 : Quad4) → Π (+x1 : Quad4) → Π (+x2 : Quad4) → Π (+x3 : Quad4) →
        Π (+x4 : Quad4) → Π (+x5 : Quad4) → Π (+x6 : Quad4) → Big7

    data PairBig : Type where
      pairBig : Π (+a : Big7) → Π (+b : Big7) → PairBig

    data BigWithIdx : Type where
      bigWithIdx :
        Π (+i : Nat) →
        Π (+x0 : Quad4) → Π (+x1 : Quad4) → Π (+x2 : Quad4) → Π (+x3 : Quad4) →
        Π (+x4 : Quad4) → Π (+x5 : Quad4) → Π (+x6 : Quad4) → BigWithIdx

    data Med8 : Type where
      med8 :
        Π (+m0 : U32) → Π (+m1 : U32) → Π (+m2 : U32) → Π (+m3 : U32) →
        Π (+m4 : U32) → Π (+m5 : U32) → Π (+m6 : U32) → Π (+m7 : U32) → Med8

    data BigMed : Type where
      bigMed : Π (+s0 : Med8) → Π (+s1 : Med8) → Π (+s2 : Med8) → Π (+s3 : Med8) → BigMed

    def qZero : run Quad4 := quad4 (toU32 0) (toU32 0) (toU32 0) (toU32 0)
    def qOne : run Quad4 := quad4 (toU32 1) (toU32 2) (toU32 3) (toU32 4)
    def medOne : run Med8 :=
      med8 (toU32 1) (toU32 2) (toU32 3) (toU32 4) (toU32 5) (toU32 6) (toU32 7) (toU32 8)
    def bigZero : run Big7 := big7 qZero qZero qZero qZero qZero qZero qZero
    def mkPairBig : run Π (+a : Big7) → Π (+b : Big7) → PairBig :=
      λ (+a : Big7) → λ (+b : Big7) → pairBig a b
    def chooseBig : run Π (+c : WBool) → Π (+a : Big7) → Π (+b : Big7) → Big7 :=
      λ (+c : WBool) → λ (+a : Big7) → λ (+b : Big7) →
        match c motive (λ _ → Big7)
          | wtrue => a
          | wfalse => b
    def firstOfPair : run Π (+p : PairBig) → Big7 :=
      λ (+p : PairBig) →
        match p motive (λ _ → Big7)
          | pairBig a _ => a
    def pickInvLoop : run Π (+rem : Nat) → Π (+a : Big7) → Π (+b : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+a : Big7) → λ (+b : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => a
          | suc r => pickInvLoop r a (bigSet b r qOne)

    def qAdd : run Π (+p : Quad4) → Π (+q : Quad4) → Quad4 :=
      λ (+p : Quad4) → λ (+q : Quad4) →
        match p motive (λ _ → Quad4)
          | quad4 a0 a1 a2 a3 =>
              (match q motive (λ _ → Quad4)
                | quad4 b0 b1 b2 b3 =>
                    quad4 (addi a0 b0) (addi a1 b1) (addi a2 b2) (addi a3 b3))

    def bigGet : run Π (+v : Big7) → Π (+i : Nat) → Quad4 :=
      λ (+v : Big7) → λ (+i : Nat) →
        match v motive (λ _ → Quad4)
          | big7 x0 x1 x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → Quad4)
                | 0 => x0
                | suc i1 => (match i1 motive (λ _ → Quad4)
                  | 0 => x1
                  | suc i2 => (match i2 motive (λ _ → Quad4)
                    | 0 => x2
                    | suc i3 => (match i3 motive (λ _ → Quad4)
                      | 0 => x3
                      | suc i4 => (match i4 motive (λ _ → Quad4)
                        | 0 => x4
                        | suc i5 => (match i5 motive (λ _ → Quad4)
                          | 0 => x5
                          | suc _ => x6))))))

    def bigSet : run Π (+v : Big7) → Π (+i : Nat) → Π (+q : Quad4) → Big7 :=
      λ (+v : Big7) → λ (+i : Nat) → λ (+q : Quad4) →
        match v motive (λ _ → Big7)
          | big7 x0 x1 x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → Big7)
                | 0 => big7 q x1 x2 x3 x4 x5 x6
                | suc i1 => (match i1 motive (λ _ → Big7)
                  | 0 => big7 x0 q x2 x3 x4 x5 x6
                  | suc i2 => (match i2 motive (λ _ → Big7)
                    | 0 => big7 x0 x1 q x3 x4 x5 x6
                    | suc i3 => (match i3 motive (λ _ → Big7)
                      | 0 => big7 x0 x1 x2 q x4 x5 x6
                      | suc i4 => (match i4 motive (λ _ → Big7)
                        | 0 => big7 x0 x1 x2 x3 q x5 x6
                        | suc i5 => (match i5 motive (λ _ → Big7)
                          | 0 => big7 x0 x1 x2 x3 x4 q x6
                          | suc _ => big7 x0 x1 x2 x3 x4 x5 q))))))

    def bigAddGo : run Π (+rem : Nat) → Π (+acc : Big7) → Π (+rhs : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+acc : Big7) → λ (+rhs : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc i =>
              bigAddGo i (bigSet acc i (qAdd (bigGet acc i) (bigGet rhs i))) rhs

    def revIdx : run Π (+i : Nat) → Nat :=
      λ (+i : Nat) →
        match i motive (λ _ → Nat)
          | 0 => 6
          | suc i1 => (match i1 motive (λ _ → Nat)
            | 0 => 5
            | suc i2 => (match i2 motive (λ _ → Nat)
              | 0 => 4
              | suc i3 => (match i3 motive (λ _ → Nat)
                | 0 => 3
                | suc i4 => (match i4 motive (λ _ → Nat)
                  | 0 => 2
                  | suc i5 => (match i5 motive (λ _ → Nat)
                    | 0 => 1
                    | suc _ => 0)))))

    def bigRevAddGo : run Π (+rem : Nat) → Π (+acc : Big7) → Π (+rhs : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+acc : Big7) → λ (+rhs : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc i =>
              bigRevAddGo i (bigSet acc i (qAdd (bigGet acc i) (bigGet rhs (revIdx i)))) rhs

    -- Bug 1: deferred :mut_stmt with 3 temporary Big7 allocations (84 words)
    def heavyMut : run Π (+r : Nat) → Π (+v : Big7) → Big7 :=
      λ (+r : Nat) → λ (+v : Big7) →
        match r motive (λ _ → Big7)
          | 0 => v
          | suc r1 =>
              (λ (+t1 : Big7) →
                (λ (+t2 : Big7) →
                  (λ (+t3 : Big7) →
                    heavyMut r1 (bigSet v r1 (qAdd (bigGet t1 r1) (qAdd (bigGet t2 r1) (bigGet t3 r1)))))
                  (big7 (bigGet t2 0) (bigGet t2 1) (bigGet t2 2) (bigGet t2 3) (bigGet t2 4) (bigGet t2 5) qOne))
                (big7 (bigGet t1 0) (bigGet t1 1) (bigGet t1 2) (bigGet t1 3) (bigGet t1 4) qOne (bigGet t1 6)))
              (big7 (bigGet v 0) (bigGet v 1) (bigGet v 2) (bigGet v 3) qOne (bigGet v 5) (bigGet v 6))

    def loopOOB : run Π (+rem : Nat) → Π (+a : Big7) → Π (+b : Big7) → Π (+c : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+a : Big7) → λ (+b : Big7) → λ (+c : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => a
          | suc r =>
              loopOOB r
                (heavyMut 2 a)
                (big7 (bigGet c 0) (bigGet c 1) (bigGet c 2) (bigGet c 3) (bigGet c 4) (bigGet c 5) (bigGet c 6))
                (big7 (bigGet b 0) (bigGet b 1) (bigGet b 2) (bigGet b 3) (bigGet b 4) (bigGet b 5) (bigGet b 6))

    def runLoopOOBOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → loopOOB 2 x (bigSet x 0 qOne) (bigSet x 1 qOne)

    def runLoopOOB : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLoopOOBOne x) xs

    -- Bug 1 variant: swap staging allocations + deferred heavyMut
    def loopOOBStg : run Π (+rem : Nat) → Π (+a : Big7) → Π (+b : Big7) → Π (+c : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+a : Big7) → λ (+b : Big7) → λ (+c : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => bigAddGo 7 a b
          | suc r => loopOOBStg r (heavyMut 2 a) c b

    def runLoopOOBStgOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → loopOOBStg 3 x (bigSet x 0 qOne) (bigSet x 1 qOne)

    def runLoopOOBStg : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLoopOOBStgOne x) xs

    -- Audit: non-tail allocating call and muro_a_zero in sibling positions
    def mkBig7 :
      run Π (+x0 : Quad4) → Π (+x1 : Quad4) → Π (+x2 : Quad4) → Π (+x3 : Quad4) →
          Π (+x4 : Quad4) → Π (+x5 : Quad4) → Π (+x6 : Quad4) → Big7 :=
      λ (+x0 : Quad4) → λ (+x1 : Quad4) → λ (+x2 : Quad4) → λ (+x3 : Quad4) →
        λ (+x4 : Quad4) → λ (+x5 : Quad4) → λ (+x6 : Quad4) →
          big7 x0 x1 x2 x3 x4 x5 x6

    def freshHeavy : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        (λ (+t1 : Big7) →
          (λ (+t2 : Big7) →
            mkBig7 (qAdd (bigGet t1 0) (bigGet t2 0)) (bigGet t1 1) (bigGet t1 2) (bigGet t1 3) (bigGet t1 4) (bigGet t1 5) (bigGet t2 6))
          (bigSet t1 6 qOne))
        (bigSet x 0 qOne)

    def runNonTailAllocOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              pairBig
                (bigAddGo 7 bigZero (freshHeavy a))
                (big7 (bigGet (freshHeavy b) 0) (bigGet (freshHeavy a) 6) qZero qZero qZero qZero qOne)

    def runNonTailAlloc : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runNonTailAllocOne p) ps

    -- Bug 2a: deferred :mut_stmt reading b while b updates via :full_copy
    def loopB1 : run Π (+rem : Nat) → Π (+a : Big7) → Π (+b : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+a : Big7) → λ (+b : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => a
          | suc r => loopB1 r (bigAddGo 7 a b) bigZero

    def runLoopB1One : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → loopB1 2 x (bigSet x 0 qOne)

    def runLoopB1 : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLoopB1One x) xs

    -- Bug 2b: deferred :mut_stmt reading b while earlier param b updates via :inplace_scalar
    def loopB2 : run Π (+rem : Nat) → Π (+b : Big7) → Π (+a : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+b : Big7) → λ (+a : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => a
          | suc r => loopB2 r (bigSet b 0 qZero) (bigAddGo 7 a b)

    def runLoopB2One : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → loopB2 2 (bigSet x 0 qOne) x

    def runLoopB2 : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLoopB2One x) xs

    -- Bug 2 cycle: simultaneous mutual :mut_stmt cycle
    def loopCycle : run Π (+rem : Nat) → Π (+a : Big7) → Π (+b : Big7) → PairBig :=
      λ (+rem : Nat) → λ (+a : Big7) → λ (+b : Big7) →
        match rem motive (λ _ → PairBig)
          | 0 => pairBig a b
          | suc r => loopCycle r (bigAddGo 7 a b) (bigAddGo 7 b a)

    def runLoopCycleOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b => loopCycle 2 a b

    def runLoopCycle : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runLoopCycleOne p) ps

    -- Bug 2 chain: 3-param reverse-order read-before-write chain
    def loopChain : run Π (+rem : Nat) → Π (+c : Big7) → Π (+b : Big7) → Π (+a : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+c : Big7) → λ (+b : Big7) → λ (+a : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => a
          | suc r => loopChain r bigZero (bigAddGo 7 b c) (bigAddGo 7 a b)

    def runLoopChainOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → loopChain 3 (bigSet x 2 qOne) (bigSet x 1 qOne) x

    def runLoopChain : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLoopChainOne x) xs

    -- Bug 3a: let alias inside struct mutator reconstruction
    def badMut : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              (λ (+aliasA : Big7) → mkPairBig (bigSet a 0 qOne) (bigAddGo 7 b aliasA)) a

    def runBadMutOne : run Π (+p : PairBig) → PairBig := λ (+p : PairBig) → badMut p

    def runBadMut : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runBadMutOne p) ps

    -- Bug 3b: let alias inside tail loop before reverse-order mutator
    def badLoop : run Π (+rem : Nat) → Π (+acc : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+acc : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc r =>
              (λ (+snap : Big7) → badLoop r (bigRevAddGo 7 acc snap)) acc

    def runBadLoopOne : run Π (+x : Big7) → Big7 := λ (+x : Big7) → badLoop 2 x

    def runBadLoop : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runBadLoopOne x) xs

    -- Audit: lazy non-arena arena_field read across struct field mutation
    def lazyFieldAlias : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              (match a motive (λ _ → PairBig)
                | big7 q0 _ _ _ _ _ _ =>
                    pairBig (bigSet a 0 qZero) (bigSet b 0 q0))

    def runLazyFieldAliasOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) → lazyFieldAlias p

    def runLazyFieldAlias : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runLazyFieldAliasOne p) ps

    -- Audit: let-bound fresh value self-aliased into mutator
    def runSelfAliasFreshOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        (λ (+a : Big7) → bigRevAddGo 7 a a) (bigSet x 6 qOne)

    def runSelfAliasFresh : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runSelfAliasFreshOne x) xs

    -- Audit: genuine mut_param == nil helpers returning parameter aliases into tail-loop mutators
    def indirectAliasLoop : run Π (+rem : Nat) → Π (+acc : Big7) → Π (+other : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+acc : Big7) → λ (+other : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc r => indirectAliasLoop r (bigRevAddGo 7 acc (chooseBig wtrue acc other)) other

    def runIndirectAliasOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → indirectAliasLoop 2 x bigZero

    def runIndirectAlias : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runIndirectAliasOne x) xs

    def indirectAliasPairLoop : run Π (+rem : Nat) → Π (+p : PairBig) → PairBig :=
      λ (+rem : Nat) → λ (+p : PairBig) →
        match rem motive (λ _ → PairBig)
          | 0 => p
          | suc r =>
              match p motive (λ _ → PairBig)
                | pairBig a b =>
                    indirectAliasPairLoop r (pairBig (bigRevAddGo 7 a (firstOfPair p)) b)

    def runIndirectAliasPairOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) → indirectAliasPairLoop 2 p

    def runIndirectAliasPair : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runIndirectAliasPairOne p) ps

    def indirectAliasInvLoop : run Π (+rem : Nat) → Π (+acc : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+acc : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc r => indirectAliasInvLoop r (bigRevAddGo 7 acc (pickInvLoop 2 acc bigZero))

    def runIndirectAliasInvLoopOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → indirectAliasInvLoop 2 x

    def runIndirectAliasInvLoop : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runIndirectAliasInvLoopOne x) xs

    -- Round 4 Bug 1: mdata/letp/fst must never strip enclosing let/mdata/letp provenance tags
    def runBugLocalTagStripOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        (λ (+fresh : Big7) →
          bigRevAddGo 7
            (match fresh motive (λ _ → Big7) | big7 _ _ _ _ _ _ _ => fresh)
            fresh)
        (bigSet x 6 qOne)

    def runBugLocalTagStrip : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runBugLocalTagStripOne x) xs

    def runBugLocalTagFieldOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        (λ (+fp : PairBig) →
          match fp motive (λ _ → Big7)
            | pairBig a _ =>
                bigRevAddGo 7
                  (match fp motive (λ _ → Big7) | pairBig a2 _ => a2)
                  a)
        (pairBig (bigSet x 6 qOne) bigZero)

    def runBugLocalTagField : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runBugLocalTagFieldOne x) xs

    def runTwoAliasesMutOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        (λ (+fp : PairBig) →
          (λ (+a : Big7) →
            (λ (+b : Big7) →
              bigRevAddGo 7
                (match a motive (λ _ → Big7) | big7 _ _ _ _ _ _ _ => a)
                b)
            (match fp motive (λ _ → Big7) | pairBig y _ => y))
          (match fp motive (λ _ → Big7) | pairBig y _ => y))
        (pairBig (bigSet x 6 qOne) bigZero)

    def runTwoAliasesMut : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runTwoAliasesMutOne x) xs

    def runNestedMdataFreshOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        match (mkPairBig (bigSet x 6 qOne) bigZero) motive (λ _ → Big7)
          | pairBig a _ =>
              bigRevAddGo 7
                (match a motive (λ _ → Big7) | big7 _ _ _ _ _ _ _ => a)
                a

    def runNestedMdataFresh : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runNestedMdataFreshOne x) xs

    def runLetpMdataFreshOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        (λ (+pr : Big7 × Big7) →
          let (a, _) = pr in
            bigRevAddGo 7 a (fst pr))
        (bigSet x 6 qOne, bigZero)

    def runLetpMdataFresh : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLetpMdataFreshOne x) xs

    def runLetFstAliasOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) →
        (λ (+pr : Big7 × Big7) →
          bigRevAddGo 7 (fst pr) (fst pr))
        (bigSet x 6 qOne, bigZero)

    def runLetFstAlias : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLetFstAliasOne x) xs

    -- Round 4 Bug 2: arena struct with medium-struct (8..23 words) fields updated via detect_arena_update_fn
    def bigMedSet : run Π (+v : BigMed) → Π (+i : Nat) → Π (+m : Med8) → BigMed :=
      λ (+v : BigMed) → λ (+i : Nat) → λ (+m : Med8) →
        match v motive (λ _ → BigMed)
          | bigMed s0 s1 s2 s3 =>
              (match i motive (λ _ → BigMed)
                | 0 => bigMed m s1 s2 s3
                | suc i1 => (match i1 motive (λ _ → BigMed)
                  | 0 => bigMed s0 m s2 s3
                  | suc i2 => (match i2 motive (λ _ → BigMed)
                    | 0 => bigMed s0 s1 m s3
                    | suc _ => bigMed s0 s1 s2 m)))

    def bigMedGet : run Π (+v : BigMed) → Π (+i : Nat) → Med8 :=
      λ (+v : BigMed) → λ (+i : Nat) →
        match v motive (λ _ → Med8)
          | bigMed s0 s1 s2 s3 =>
              (match i motive (λ _ → Med8)
                | 0 => s0
                | suc i1 => (match i1 motive (λ _ → Med8)
                  | 0 => s1
                  | suc i2 => (match i2 motive (λ _ → Med8)
                    | 0 => s2
                    | suc _ => s3)))

    def bigMedMut : run Π (+v : BigMed) → Π (+m : Med8) → BigMed :=
      λ (+v : BigMed) → λ (+m : Med8) → bigMedSet v 2 m

    def bigMedLoop : run Π (+rem : Nat) → Π (+v : BigMed) → Π (+m : Med8) → BigMed :=
      λ (+rem : Nat) → λ (+v : BigMed) → λ (+m : Med8) →
        match rem motive (λ _ → BigMed)
          | 0 => v
          | suc r => bigMedLoop r (bigMedSet v r m) m

    def runBigMedSetOne : run Π (+x : BigMed) → BigMed :=
      λ (+x : BigMed) → bigMedSet (bigMedSet x 1 medOne) 3 (bigMedGet x 0)

    def runBigMedSet : run Π (-n : Nat) → Π (xs : Vec BigMed n) → Vec BigMed n :=
      λ (-n : Nat) → λ (xs : Vec BigMed n) → gmap BigMed BigMed n (λ (x : BigMed) → runBigMedSetOne x) xs

    def runBigMedMutOne : run Π (+x : BigMed) → BigMed :=
      λ (+x : BigMed) → bigMedMut x medOne

    def runBigMedMut : run Π (-n : Nat) → Π (xs : Vec BigMed n) → Vec BigMed n :=
      λ (-n : Nat) → λ (xs : Vec BigMed n) → gmap BigMed BigMed n (λ (x : BigMed) → runBigMedMutOne x) xs

    def runBigMedLoopOne : run Π (+x : BigMed) → BigMed :=
      λ (+x : BigMed) → bigMedLoop 2 x medOne

    def runBigMedLoop : run Π (-n : Nat) → Π (xs : Vec BigMed n) → Vec BigMed n :=
      λ (-n : Nat) → λ (xs : Vec BigMed n) → gmap BigMed BigMed n (λ (x : BigMed) → runBigMedLoopOne x) xs

    -- Bug 4: shadowed destructured binders in compile_mut_expr (let, mdata, mnat, duplicate)
    def overwriteA : run Π (+p : PairBig) → Π (+newA : Big7) → PairBig :=
      λ (+p : PairBig) → λ (+newA : Big7) →
        match p motive (λ _ → PairBig)
          | pairBig a b => (λ (+a : Big7) → mkPairBig a b) newA

    def runOverwriteAOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig _ b => overwriteA p (bigSet b 0 qOne)

    def runOverwriteA : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runOverwriteAOne p) ps

    def overwriteA2 : run Π (+p : PairBig) → Π (+q : PairBig) → PairBig :=
      λ (+p : PairBig) → λ (+q : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              (match q motive (λ _ → PairBig)
                | pairBig a _ => pairBig a b)

    def runOverwriteA2One : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b => overwriteA2 p (pairBig b a)

    def runOverwriteA2 : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runOverwriteA2One p) ps

    def overwriteNat : run Π (+n : Nat) → Π (+v : BigWithIdx) → BigWithIdx :=
      λ (+n : Nat) → λ (+v : BigWithIdx) →
        match v motive (λ _ → BigWithIdx)
          | bigWithIdx i x0 x1 x2 x3 x4 x5 x6 =>
              (match n motive (λ _ → BigWithIdx)
                | 0 => bigWithIdx i x0 x1 x2 x3 x4 x5 x6
                | suc i => bigWithIdx i x0 x1 x2 x3 x4 x5 x6)

    def big7ToWithIdx : run Π (+k : Nat) → Π (+v : Big7) → BigWithIdx :=
      λ (+k : Nat) → λ (+v : Big7) →
        match v motive (λ _ → BigWithIdx)
          | big7 x0 x1 x2 x3 x4 x5 x6 => bigWithIdx k x0 x1 x2 x3 x4 x5 x6

    def withIdxToBig7 : run Π (+bw : BigWithIdx) → Big7 :=
      λ (+bw : BigWithIdx) →
        match bw motive (λ _ → Big7)
          | bigWithIdx _ x0 x1 x2 x3 x4 x5 x6 => big7 x0 x1 x2 x3 x4 x5 x6

    def withIdxGetIdx : run Π (+bw : BigWithIdx) → Nat :=
      λ (+bw : BigWithIdx) →
        match bw motive (λ _ → Nat)
          | bigWithIdx k _ _ _ _ _ _ _ => k

    def runOverwriteNatOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b =>
              (λ (+bw : BigWithIdx) →
                mkPairBig (bigSet a (withIdxGetIdx bw) qOne) b)
              (overwriteNat 5 (big7ToWithIdx 1 a))

    def runOverwriteNat : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runOverwriteNatOne p) ps

    def dupDestr : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a a => pairBig a a

    def runDupDestrOne : run Π (+p : PairBig) → PairBig := λ (+p : PairBig) → dupDestr p

    def runDupDestr : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runDupDestrOne p) ps

    -- Bug 5a: shadowed parameter names in update, mutator, loop, ctor wrapper, and Nat loop
    def bigSetShadow : run Π (+v : Big7) → Π (+v : Big7) → Π (+i : Nat) → Π (+q : Quad4) → Big7 :=
      λ (+v : Big7) → λ (+v : Big7) → λ (+i : Nat) → λ (+q : Quad4) →
        match v motive (λ _ → Big7)
          | big7 x0 x1 x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → Big7)
                | 0 => big7 q x1 x2 x3 x4 x5 x6
                | suc i1 => (match i1 motive (λ _ → Big7)
                  | 0 => big7 x0 q x2 x3 x4 x5 x6
                  | suc i2 => (match i2 motive (λ _ → Big7)
                    | 0 => big7 x0 x1 q x3 x4 x5 x6
                    | suc i3 => (match i3 motive (λ _ → Big7)
                      | 0 => big7 x0 x1 x2 q x4 x5 x6
                      | suc i4 => (match i4 motive (λ _ → Big7)
                        | 0 => big7 x0 x1 x2 x3 q x5 x6
                        | suc i5 => (match i5 motive (λ _ → Big7)
                          | 0 => big7 x0 x1 x2 x3 x4 q x6
                          | suc _ => big7 x0 x1 x2 x3 x4 x5 q))))))

    def runBigSetShadowOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → bigSetShadow bigZero x 2 qOne

    def runBigSetShadow : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runBigSetShadowOne x) xs

    def shadowedMut : run Π (+v : Big7) → Π (+v : Big7) → Big7 :=
      λ (+v : Big7) → λ (+v : Big7) → bigSet v 0 qOne

    def runShadowedMutOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → shadowedMut bigZero x

    def runShadowedMut : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runShadowedMutOne x) xs

    def shadowedLoop : run Π (+rem : Nat) → Π (+acc : Big7) → Π (+acc : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+acc : Big7) → λ (+acc : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => acc
          | suc r => shadowedLoop r bigZero (bigSet acc r qOne)

    def runShadowedLoopOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → shadowedLoop 3 bigZero x

    def runShadowedLoop : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runShadowedLoopOne x) xs

    def badWrap : run Π (+a : Big7) → Π (+a : Big7) → PairBig :=
      λ (+a : Big7) → λ (+a : Big7) → pairBig a a

    def runBadWrapOne : run Π (+p : PairBig) → PairBig :=
      λ (+p : PairBig) →
        match p motive (λ _ → PairBig)
          | pairBig a b => badWrap a b

    def runBadWrap : run Π (-n : Nat) → Π (ps : Vec PairBig n) → Vec PairBig n :=
      λ (-n : Nat) → λ (ps : Vec PairBig n) → gmap PairBig PairBig n (λ (p : PairBig) → runBadWrapOne p) ps

    def letShadowLoop : run Π (+rem : Nat) → Π (+a : Big7) → Π (+b : Big7) → Big7 :=
      λ (+rem : Nat) → λ (+a : Big7) → λ (+b : Big7) →
        match rem motive (λ _ → Big7)
          | 0 => a
          | suc r =>
              (λ (+a : Big7) → letShadowLoop r (bigAddGo 7 a b) b) b

    def runLetShadowLoopOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → letShadowLoop 2 x (bigSet bigZero 0 qOne)

    def runLetShadowLoop : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runLetShadowLoopOne x) xs

    def shadowNatLoop : run Π (+r : Nat) → Π (+r : Nat) → Π (+acc : Big7) → Big7 :=
      λ (+r : Nat) → λ (+r : Nat) → λ (+acc : Big7) →
        match r motive (λ _ → Big7)
          | 0 => acc
          | suc k => shadowNatLoop 0 k (bigSet acc k qOne)

    def runShadowNatLoopOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → shadowNatLoop 6 2 x

    def runShadowNatLoop : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runShadowNatLoopOne x) xs

    -- Bug 5b: struct field shadowing index parameter (both setter and getter)
    def setByOwnIdx : run Π (+i : Nat) → Π (+v : BigWithIdx) → Π (+q : Quad4) → BigWithIdx :=
      λ (+i : Nat) → λ (+v : BigWithIdx) → λ (+q : Quad4) →
        match v motive (λ _ → BigWithIdx)
          | bigWithIdx i x0 x1 x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → BigWithIdx)
                | 0 => bigWithIdx i q x1 x2 x3 x4 x5 x6
                | suc i1 => (match i1 motive (λ _ → BigWithIdx)
                  | 0 => bigWithIdx i x0 q x2 x3 x4 x5 x6
                  | suc i2 => (match i2 motive (λ _ → BigWithIdx)
                    | 0 => bigWithIdx i x0 x1 q x3 x4 x5 x6
                    | suc i3 => (match i3 motive (λ _ → BigWithIdx)
                      | 0 => bigWithIdx i x0 x1 x2 q x4 x5 x6
                      | suc i4 => (match i4 motive (λ _ → BigWithIdx)
                        | 0 => bigWithIdx i x0 x1 x2 x3 q x5 x6
                        | suc i5 => (match i5 motive (λ _ → BigWithIdx)
                          | 0 => bigWithIdx i x0 x1 x2 x3 x4 q x6
                          | suc _ => bigWithIdx i x0 x1 x2 x3 x4 x5 q))))))

    def runSetByOwnIdxOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → withIdxToBig7 (setByOwnIdx 0 (big7ToWithIdx 3 x) qOne)

    def runSetByOwnIdx : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runSetByOwnIdxOne x) xs

    def getByOwnIdx : run Π (+i : Nat) → Π (+v : BigWithIdx) → Quad4 :=
      λ (+i : Nat) → λ (+v : BigWithIdx) →
        match v motive (λ _ → Quad4)
          | bigWithIdx i x0 x1 x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → Quad4)
                | 0 => x0
                | suc i1 => (match i1 motive (λ _ → Quad4)
                  | 0 => x1
                  | suc i2 => (match i2 motive (λ _ → Quad4)
                    | 0 => x2
                    | suc i3 => (match i3 motive (λ _ → Quad4)
                      | 0 => x3
                      | suc i4 => (match i4 motive (λ _ → Quad4)
                        | 0 => x4
                        | suc i5 => (match i5 motive (λ _ → Quad4)
                          | 0 => x5
                          | suc _ => x6))))))

    def runGetByOwnIdxOne : run Π (+x : Big7) → Quad4 :=
      λ (+x : Big7) → getByOwnIdx 0 (big7ToWithIdx 4 x)

    def runGetByOwnIdx : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Quad4 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Quad4 n (λ (x : Big7) → runGetByOwnIdxOne x) xs

    -- Bug 5c: duplicate constructor pattern binders
    def dupBind : run Π (+v : Big7) → Π (+i : Nat) → Π (+q : Quad4) → Big7 :=
      λ (+v : Big7) → λ (+i : Nat) → λ (+q : Quad4) →
        match v motive (λ _ → Big7)
          | big7 x x x2 x3 x4 x5 x6 =>
              (match i motive (λ _ → Big7)
                | 0 => big7 x x q x3 x4 x5 x6
                | suc _ => big7 x x x2 x3 x4 x5 q)

    def runDupBindOne : run Π (+x : Big7) → Big7 :=
      λ (+x : Big7) → dupBind x 0 qOne

    def runDupBind : run Π (-n : Nat) → Π (xs : Vec Big7 n) → Vec Big7 n :=
      λ (-n : Nat) → λ (xs : Vec Big7 n) → gmap Big7 Big7 n (λ (x : Big7) → runDupBindOne x) xs
    """
  end
end
