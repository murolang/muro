------------------------------------------------------------------------
-- Linear-time SCC reachability for the compiled agreement checker,
-- proved extensionally equal to Muro.Check.checkSig under --safe
-- --without-K.
--
-- Muro.Check.reaches is a fuel-free well-founded path search whose
-- unvisited list is not threaded across sibling edges, so on large DAGs
-- it explores every path. This module precomputes deduplicated edges
-- and a worklist DFS reachability table once per signature, computes
-- each definition's strongly connected component from that table, and
-- proves checkSigFast k σ ≡ checkSig k σ.
------------------------------------------------------------------------

{-# OPTIONS --safe #-}
module Muro.Agree.Fast where

open import Data.Bool.Base using (Bool; true; false; _∧_; _∨_; not; if_then_else_)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base as List using (List; []; _∷_; length; _++_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≡ᵇ_; _<ᵇ_; _+_; _≤_; _<_; z≤n; s≤s)
open import Data.Product.Base using (_×_; _,_; Σ; proj₁; proj₂)
open import Data.String.Base as Str using (String)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Data.Unit.Base using (⊤; tt)
open import Data.Vec.Base as Vec using (Vec)
open import Function.Base using (case_of_)
open import Relation.Binary.PropositionalEquality.Core
  using (_≡_; refl; sym; trans; cong; subst)

open import Muro.Base
  using (Mode; run; evid; spec; Result; ok; fail; _>>=_; _>>_; tag)
open import Muro.Env
  using (Sig; Def; UseVec; lookupDef; lookupList)
open import Muro.Check
  using ( RecSt; recst; elemℕ; mentions; keepRec; keepStep; recMode
        ; edge; edgeOf; reaches; compGo; component; posOf; argPositions
        ; sharedArgs; zeroPos; defRec; allOk; findPos; mutual?; pickPos
        ; checkAt; retryBody; refuseShared; checkBodyAt; checkBody
        ; runDecl; checkTy; emptyRec; check′; checkNu; checkDatas
        ; checkDef; checkDefs; checkSig; noDescent )
open import Muro.Productive.Reach as Reach
  using ( true≢false; ≡ᵇ-≡; ≡ᵇ-refl; ≡ᵇ-sym
        ; ∨-left; ∨-introʳ; ∨-trueʳ; ∨-false₂
        ; ≤-refl; ≤-trans; n≮n; +-0; +-suc
        ; elem-head; elem-tail; elem-subst
        ; Path; p-here; p-step; path-trans
        ; NoDup; nd-[]; nd-∷; Below; bw-[]; bw-∷; bounded
        ; lookup-len; keep-len; keep-of; edge-tgt; edge-fail
        ; reaches-sound; reaches-complete; bool-same; component-same )

------------------------------------------------------------------------
-- Small arithmetic, list, and lookup helpers.
------------------------------------------------------------------------

<ᵇ-sound : ∀ {i n} → (i <ᵇ n) ≡ true → i < n
<ᵇ-sound {zero}  {zero}  ()
<ᵇ-sound {zero}  {suc _} _  = s≤s z≤n
<ᵇ-sound {suc _} {zero}  ()
<ᵇ-sound {suc i} {suc n} eq = s≤s (<ᵇ-sound {i} {n} eq)

<ᵇ-complete : ∀ {i n} → i < n → (i <ᵇ n) ≡ true
<ᵇ-complete (s≤s z≤n)         = refl
<ᵇ-complete (s≤s lt@(s≤s _))  = <ᵇ-complete lt

lookupList-ok : ∀ {A : Set} (xs : List A) i → i < length xs
  → Σ A (λ a → lookupList xs i ≡ ok a)
lookupList-ok []       _       ()
lookupList-ok (x ∷ _)  zero    _        = x , refl
lookupList-ok (_ ∷ xs) (suc i) (s≤s lt) = lookupList-ok xs i lt

lookupDef-ok : ∀ σ i → i < length (Sig.defs σ)
  → Σ Def (λ d → lookupDef σ i ≡ ok d)
lookupDef-ok σ = lookupList-ok (Sig.defs σ)

elem-++ˡ : ∀ {v xs ys} → elemℕ v xs ≡ true → elemℕ v (xs ++ ys) ≡ true
elem-++ˡ {xs = []} ()
elem-++ˡ {v} {x ∷ xs} {ys} eq = go (v ≡ᵇ x) refl eq
  where
  go : (b : Bool) → (v ≡ᵇ x) ≡ b → (b ∨ elemℕ v xs) ≡ true
    → (b ∨ elemℕ v (xs ++ ys)) ≡ true
  go true  _ _   = refl
  go false _ eq′ = elem-++ˡ {v} {xs} {ys} eq′

elem-++ʳ : ∀ {v xs ys} → elemℕ v ys ≡ true → elemℕ v (xs ++ ys) ≡ true
elem-++ʳ {xs = []} eq = eq
elem-++ʳ {v} {x ∷ xs} {ys} eq = ∨-introʳ (v ≡ᵇ x) (elem-++ʳ {v} {xs} {ys} eq)

elem-++⁻ : ∀ {v xs ys} → elemℕ v (xs ++ ys) ≡ true
  → elemℕ v xs ≡ true ⊎ elemℕ v ys ≡ true
elem-++⁻ {xs = []} eq = inj₂ eq
elem-++⁻ {v} {x ∷ xs} {ys} eq = go (v ≡ᵇ x) refl eq
  where
  go : (b : Bool) → (v ≡ᵇ x) ≡ b → (b ∨ elemℕ v (xs ++ ys)) ≡ true
    → (b ∨ elemℕ v xs) ≡ true ⊎ elemℕ v ys ≡ true
  go true  _ _   = inj₁ refl
  go false _ eq′ = elem-++⁻ {v} {xs} {ys} eq′

------------------------------------------------------------------------
-- Precomputed deduplicated adjacency lists.
------------------------------------------------------------------------

filterLt : ℕ → List ℕ → List ℕ → List ℕ
filterLt _ []       acc = acc
filterLt n (x ∷ xs) acc =
  if (x <ᵇ n) ∧ not (elemℕ x acc)
  then filterLt n xs (x ∷ acc)
  else filterLt n xs acc

filterLt-sound : ∀ n xs acc v
  → elemℕ v (filterLt n xs acc) ≡ true
  → elemℕ v acc ≡ true ⊎ (elemℕ v xs ≡ true × v < n)
filterLt-sound _ [] acc _ eq = inj₁ eq
filterLt-sound n (x ∷ xs) acc v eq =
  step (x <ᵇ n) refl (elemℕ x acc) refl eq
  where
  step : (b1 : Bool) → (x <ᵇ n) ≡ b1
    → (b2 : Bool) → elemℕ x acc ≡ b2
    → elemℕ v (if b1 ∧ not b2 then filterLt n xs (x ∷ acc) else filterLt n xs acc) ≡ true
    → elemℕ v acc ≡ true ⊎ (elemℕ v (x ∷ xs) ≡ true × v < n)
  step true lt false _ eq′ with filterLt-sound n xs (x ∷ acc) v eq′
  ... | inj₂ (el , v<) = inj₂ (elem-tail {j = v} {x = x} {xs = xs} el , v<)
  ... | inj₁ el = hit (v ≡ᵇ x) refl el
    where
    hit : (c : Bool) → (v ≡ᵇ x) ≡ c → (c ∨ elemℕ v acc) ≡ true
      → elemℕ v acc ≡ true ⊎ ((c ∨ elemℕ v xs) ≡ true × v < n)
    hit true  beq _   =
      inj₂ (refl , subst (λ z → z < n) (sym (≡ᵇ-≡ v x beq)) (<ᵇ-sound {x} {n} lt))
    hit false _   el′ = inj₁ el′
  step true  _ true  _ eq′ with filterLt-sound n xs acc v eq′
  ... | inj₁ el        = inj₁ el
  ... | inj₂ (el , v<) = inj₂ (elem-tail {j = v} {x = x} {xs = xs} el , v<)
  step false _ _     _ eq′ with filterLt-sound n xs acc v eq′
  ... | inj₁ el        = inj₁ el
  ... | inj₂ (el , v<) = inj₂ (elem-tail {j = v} {x = x} {xs = xs} el , v<)

filterLt-acc : ∀ n xs acc v
  → elemℕ v acc ≡ true
  → elemℕ v (filterLt n xs acc) ≡ true
filterLt-acc _ [] _ _ eq = eq
filterLt-acc n (x ∷ xs) acc v eq with (x <ᵇ n) ∧ not (elemℕ x acc)
... | true  = filterLt-acc n xs (x ∷ acc) v (elem-tail {j = v} {x = x} {xs = acc} eq)
... | false = filterLt-acc n xs acc v eq

filterLt-complete : ∀ n xs acc v
  → elemℕ v xs ≡ true → v < n
  → elemℕ v (filterLt n xs acc) ≡ true
filterLt-complete _ [] _ _ () _
filterLt-complete n (x ∷ xs) acc v eq v< = hit (v ≡ᵇ x) refl eq
  where
  hit : (c : Bool) → (v ≡ᵇ x) ≡ c → (c ∨ elemℕ v xs) ≡ true
    → elemℕ v (filterLt n (x ∷ xs) acc) ≡ true
  hit true beq _ =
    let vx = ≡ᵇ-≡ v x beq
        x< = <ᵇ-complete (subst (λ z → z < n) vx v<)
    in branch x< (elemℕ x acc) refl
    where
    branch : (x <ᵇ n) ≡ true → (b : Bool) → elemℕ x acc ≡ b
      → elemℕ v (if (x <ᵇ n) ∧ not (elemℕ x acc)
                 then filterLt n xs (x ∷ acc)
                 else filterLt n xs acc) ≡ true
    branch x< false ex rewrite x< | ex =
      filterLt-acc n xs (x ∷ acc) v (∨-left {b = elemℕ v acc} beq)
    branch x< true ex rewrite x< | ex =
      filterLt-acc n xs acc v (elem-subst {a = x} {b = v} {xs = acc} (sym (≡ᵇ-≡ v x beq)) ex)
  hit false _ eq′ with (x <ᵇ n) ∧ not (elemℕ x acc)
  ... | true  = filterLt-complete n xs (x ∷ acc) v eq′ v<
  ... | false = filterLt-complete n xs acc v eq′ v<

adjTable : Sig → List (List ℕ)
adjTable σ =
  let n = length (Sig.defs σ)
  in List.map (λ d → filterLt n (mentions (Def.dbody d)) []) (Sig.defs σ)

adjLookup : List (List ℕ) → ℕ → List ℕ
adjLookup []       _       = []
adjLookup (e ∷ _)  zero    = e
adjLookup (_ ∷ es) (suc i) = adjLookup es i

adjLookup-map-ok : ∀ {A : Set} (f : A → List ℕ) (xs : List A) i a
  → lookupList xs i ≡ ok a
  → adjLookup (List.map f xs) i ≡ f a
adjLookup-map-ok _ []       _       _ ()
adjLookup-map-ok _ (_ ∷ _)  zero    _ refl = refl
adjLookup-map-ok f (_ ∷ xs) (suc i) a eq   = adjLookup-map-ok f xs i a eq

adjLookup-map-fail : ∀ {A : Set} (f : A → List ℕ) (xs : List A) i s
  → lookupList xs i ≡ fail s
  → adjLookup (List.map f xs) i ≡ []
adjLookup-map-fail _ []       _       _ _  = refl
adjLookup-map-fail _ (_ ∷ _)  zero    _ ()
adjLookup-map-fail f (_ ∷ xs) (suc i) s eq = adjLookup-map-fail f xs i s eq

mutual
  keep-mem : ∀ {σ j js} → elemℕ j (keepRec σ js) ≡ true → elemℕ j js ≡ true
  keep-mem {js = []} ()
  keep-mem {σ} {j} {x ∷ xs} eq = keep-mem-step σ j x xs (lookupDef σ x) refl eq

  keep-mem-step : ∀ σ j x xs (r : Result Def) → lookupDef σ x ≡ r
    → elemℕ j (keepStep σ x xs r) ≡ true
    → elemℕ j (x ∷ xs) ≡ true
  keep-mem-step σ j x xs (fail _) _ eq =
    elem-tail {j = j} {x = x} {xs = xs} (keep-mem {σ} {j} {xs} eq)
  keep-mem-step σ j x xs (ok d) _ eq =
    keep-mem-mode σ j x xs (Def.dmode d) eq

  keep-mem-mode : ∀ σ j x xs (m : Mode)
    → elemℕ j (if recMode m then (x ∷ keepRec σ xs) else keepRec σ xs) ≡ true
    → elemℕ j (x ∷ xs) ≡ true
  keep-mem-mode σ j x xs run  eq = keep-mem-hit σ j x xs (j ≡ᵇ x) refl eq
  keep-mem-mode σ j x xs evid eq = keep-mem-hit σ j x xs (j ≡ᵇ x) refl eq
  keep-mem-mode σ j x xs spec eq = keep-mem-hit σ j x xs (j ≡ᵇ x) refl eq

  keep-mem-hit : ∀ σ j x xs (b : Bool) → (j ≡ᵇ x) ≡ b
    → (b ∨ elemℕ j (keepRec σ xs)) ≡ true
    → (b ∨ elemℕ j xs) ≡ true
  keep-mem-hit _ _ _ _  true  _ _  = refl
  keep-mem-hit σ j _ xs false _ eq = keep-mem {σ} {j} {xs} eq

edgeOf-ok : ∀ σ d → edgeOf σ (ok d) ≡ keepRec σ (mentions (Def.dbody d))
edgeOf-ok σ d with Def.dmode d
... | run  = refl
... | evid = refl
... | spec = refl

adj-iff : ∀ σ i v → elemℕ v (adjLookup (adjTable σ) i) ≡ elemℕ v (edge σ i)
adj-iff σ i v = go (lookupDef σ i) refl
  where
  n = length (Sig.defs σ)
  f : Def → List ℕ
  f d = filterLt n (mentions (Def.dbody d)) []
  go : (r : Result Def) → lookupDef σ i ≡ r
    → elemℕ v (adjLookup (adjTable σ) i) ≡ elemℕ v (edge σ i)
  go (fail s) eq =
    trans (cong (elemℕ v) (adjLookup-map-fail f (Sig.defs σ) i s eq))
          (sym (cong (elemℕ v) (edge-fail {σ = σ} {i = i} eq)))
  go (ok d) eq =
    let lhs = cong (elemℕ v) (adjLookup-map-ok f (Sig.defs σ) i d eq)
        rhs = cong (elemℕ v) (trans (cong (edgeOf σ) eq) (edgeOf-ok σ d))
        ms  = mentions (Def.dbody d)
    in trans lhs (trans (bool-same toEdge toFilt) (sym rhs))
    where
    ms = mentions (Def.dbody d)
    toEdge : elemℕ v (filterLt n ms []) ≡ true → elemℕ v (keepRec σ ms) ≡ true
    toEdge el with filterLt-sound n ms [] v el
    ... | inj₁ ()
    ... | inj₂ (mem , v<) = keep-of {σ = σ} {j = v} {js = ms} mem (lookupDef-ok σ v v<)
    toFilt : elemℕ v (keepRec σ ms) ≡ true → elemℕ v (filterLt n ms []) ≡ true
    toFilt el =
      filterLt-complete n ms [] v (keep-mem {σ = σ} {j = v} {js = ms} el)
                        (keep-len {σ = σ} {j = v} {js = ms} el)

------------------------------------------------------------------------
-- Worklist DFS with explicit visited list and fuel budget n.
------------------------------------------------------------------------

mutual
  explore : (ℕ → List ℕ) → ℕ → ℕ → List ℕ → List ℕ → List ℕ
  explore _   _ _ []       vis = vis
  explore adj n b (x ∷ xs) vis =
    exploreItem adj n b x xs vis (elemℕ x vis) (x <ᵇ n)

  exploreItem : (ℕ → List ℕ) → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool → Bool → List ℕ
  exploreItem adj n b       _ xs vis true  _     = explore adj n b xs vis
  exploreItem adj n b       _ xs vis false false = explore adj n b xs vis
  exploreItem _   _ zero    _ _  vis false true  = vis
  exploreItem adj n (suc b) x xs vis false true  =
    explore adj n b (adj x ++ xs) (x ∷ vis)

reachFrom : (ℕ → List ℕ) → ℕ → ℕ → List ℕ
reachFrom adj n src = explore adj n n (src ∷ []) []

-- Soundness: every node added to vis is reachable from src.
mutual
  explore-sound : ∀ {σ adj n b wl vis src}
    → (∀ u v → elemℕ v (adj u) ≡ true → elemℕ v (edge σ u) ≡ true)
    → (∀ u → elemℕ u vis ≡ true → Path σ src u)
    → (∀ u → elemℕ u wl  ≡ true → Path σ src u)
    → ∀ u → elemℕ u (explore adj n b wl vis) ≡ true → Path σ src u
  explore-sound {wl = []} _ hvis _ u el = hvis u el
  explore-sound {σ} {adj} {n} {b} {x ∷ xs} {vis} {src} hadj hvis hwl u el =
    exploreItem-sound {σ} {adj} {n} {b} {x} {xs} {vis} {src}
      (elemℕ x vis) (x <ᵇ n) hadj hvis hwl u el

  exploreItem-sound : ∀ {σ adj n b x xs vis src} (inV inB : Bool)
    → (∀ u v → elemℕ v (adj u) ≡ true → elemℕ v (edge σ u) ≡ true)
    → (∀ u → elemℕ u vis ≡ true → Path σ src u)
    → (∀ u → elemℕ u (x ∷ xs) ≡ true → Path σ src u)
    → ∀ u → elemℕ u (exploreItem adj n b x xs vis inV inB) ≡ true → Path σ src u
  exploreItem-sound {σ} {adj} {n} {b} {x} {xs} {vis} {src} true _ hadj hvis hwl u el =
    explore-sound {σ = σ} {adj = adj} {n = n} {b = b} {wl = xs} {vis = vis} {src = src}
      hadj hvis (λ w ew → hwl w (elem-tail {j = w} {x = x} {xs = xs} ew)) u el
  exploreItem-sound {σ} {adj} {n} {b} {x} {xs} {vis} {src} false false hadj hvis hwl u el =
    explore-sound {σ = σ} {adj = adj} {n = n} {b = b} {wl = xs} {vis = vis} {src = src}
      hadj hvis (λ w ew → hwl w (elem-tail {j = w} {x = x} {xs = xs} ew)) u el
  exploreItem-sound {b = zero} false true _ hvis _ u el = hvis u el
  exploreItem-sound {σ} {adj} {n} {suc b} {x} {xs} {vis} {src}
                    false true hadj hvis hwl u el =
    explore-sound {σ = σ} {adj = adj} {n = n} {b = b} {wl = adj x ++ xs} {vis = x ∷ vis} {src = src}
      hadj hvis′ hwl′ u el
    where
    px : Path σ src x
    px = hwl x (elem-head x xs)
    hvis′ : ∀ w → elemℕ w (x ∷ vis) ≡ true → Path σ src w
    hvis′ w ew = hit (w ≡ᵇ x) refl ew
      where
      hit : (c : Bool) → (w ≡ᵇ x) ≡ c → (c ∨ elemℕ w vis) ≡ true → Path σ src w
      hit true  beq _   = subst (Path σ src) (sym (≡ᵇ-≡ w x beq)) px
      hit false _   ew′ = hvis w ew′
    hwl′ : ∀ w → elemℕ w (adj x ++ xs) ≡ true → Path σ src w
    hwl′ w ew with elem-++⁻ {v = w} {xs = adj x} {ys = xs} ew
    ... | inj₁ ea = path-trans px (p-step (hadj x w ea) (p-here w))
    ... | inj₂ es = hwl w (elem-tail {j = w} {x = x} {xs = xs} es)

-- Edge closure modulo the pending worklist.
Closed : (ℕ → List ℕ) → ℕ → List ℕ → List ℕ → Set
Closed adj n vis wl =
  ∀ u v → elemℕ u vis ≡ true → elemℕ v (adj u) ≡ true → v < n
    → elemℕ v vis ≡ true ⊎ elemℕ v wl ≡ true

record ExploreProps (adj : ℕ → List ℕ) (n : ℕ) (vis wl res : List ℕ) : Set where
  constructor mkProps
  field
    keepVis : ∀ u → elemℕ u vis ≡ true → elemℕ u res ≡ true
    keepWl  : ∀ u → elemℕ u wl  ≡ true → u < n → elemℕ u res ≡ true
    closed  : ∀ u v → elemℕ u res ≡ true → elemℕ v (adj u) ≡ true → v < n
              → elemℕ v res ≡ true

mutual
  explore-props : ∀ adj n b wl vis
    → NoDup vis
    → Below n vis
    → n ≤ length vis + b
    → Closed adj n vis wl
    → ExploreProps adj n vis wl (explore adj n b wl vis)
  explore-props adj n b [] vis _ _ _ cl =
    mkProps (λ _ e → e)
            (λ _ → λ ())
            (λ u v eu ev v< → case cl u v eu ev v< of λ where
               (inj₁ ev′) → ev′
               (inj₂ ()) )
  explore-props adj n b (x ∷ xs) vis nd bw bud cl =
    exploreItem-props adj n b x xs vis
      (elemℕ x vis) refl (x <ᵇ n) refl nd bw bud cl

  exploreItem-props : ∀ adj n b x xs vis
    → (inV : Bool) → elemℕ x vis ≡ inV
    → (inB : Bool) → (x <ᵇ n) ≡ inB
    → NoDup vis
    → Below n vis
    → n ≤ length vis + b
    → Closed adj n vis (x ∷ xs)
    → ExploreProps adj n vis (x ∷ xs) (exploreItem adj n b x xs vis inV inB)
  exploreItem-props adj n b x xs vis true ex _ _ nd bw bud cl =
    mkProps (ExploreProps.keepVis ih) kwl (ExploreProps.closed ih)
    where
    cl′ : Closed adj n vis xs
    cl′ u v eu ev v< with cl u v eu ev v<
    ... | inj₁ ev′ = inj₁ ev′
    ... | inj₂ ewl = hit (v ≡ᵇ x) refl ewl
      where
      hit : (c : Bool) → (v ≡ᵇ x) ≡ c → (c ∨ elemℕ v xs) ≡ true
        → elemℕ v vis ≡ true ⊎ elemℕ v xs ≡ true
      hit true  beq _    = inj₁ (elem-subst {a = x} {b = v} {xs = vis} (sym (≡ᵇ-≡ v x beq)) ex)
      hit false _   ewl′ = inj₂ ewl′
    ih = explore-props adj n b xs vis nd bw bud cl′
    kwl : ∀ u → elemℕ u (x ∷ xs) ≡ true → u < n → elemℕ u (explore adj n b xs vis) ≡ true
    kwl u eu u< = hit (u ≡ᵇ x) refl eu
      where
      hit : (c : Bool) → (u ≡ᵇ x) ≡ c → (c ∨ elemℕ u xs) ≡ true
        → elemℕ u (explore adj n b xs vis) ≡ true
      hit true  beq _   =
        ExploreProps.keepVis ih u
          (elem-subst {a = x} {b = u} {xs = vis} (sym (≡ᵇ-≡ u x beq)) ex)
      hit false _   eu′ = ExploreProps.keepWl ih u eu′ u<

  exploreItem-props adj n b x xs vis false _ false xb nd bw bud cl =
    mkProps (ExploreProps.keepVis ih) kwl (ExploreProps.closed ih)
    where
    cl′ : Closed adj n vis xs
    cl′ u v eu ev v< with cl u v eu ev v<
    ... | inj₁ ev′ = inj₁ ev′
    ... | inj₂ ewl = hit (v ≡ᵇ x) refl ewl
      where
      hit : (c : Bool) → (v ≡ᵇ x) ≡ c → (c ∨ elemℕ v xs) ≡ true
        → elemℕ v vis ≡ true ⊎ elemℕ v xs ≡ true
      hit true beq _ =
        let x< = subst (λ z → z < n) (≡ᵇ-≡ v x beq) v<
        in ⊥-elim (true≢false (trans (sym (<ᵇ-complete x<)) xb))
      hit false _ ewl′ = inj₂ ewl′
    ih = explore-props adj n b xs vis nd bw bud cl′
    kwl : ∀ u → elemℕ u (x ∷ xs) ≡ true → u < n → elemℕ u (explore adj n b xs vis) ≡ true
    kwl u eu u< = hit (u ≡ᵇ x) refl eu
      where
      hit : (c : Bool) → (u ≡ᵇ x) ≡ c → (c ∨ elemℕ u xs) ≡ true
        → elemℕ u (explore adj n b xs vis) ≡ true
      hit true beq _ =
        let x< = subst (λ z → z < n) (≡ᵇ-≡ u x beq) u<
        in ⊥-elim (true≢false (trans (sym (<ᵇ-complete x<)) xb))
      hit false _ eu′ = ExploreProps.keepWl ih u eu′ u<

  exploreItem-props _ n zero x _ vis false ex true xb nd bw bud _ =
    let nd′ = nd-∷ ex nd
        bw′ = bw-∷ (<ᵇ-sound {x} {n} xb) bw
        le1 = bounded n (x ∷ vis) nd′ bw′
        le2 = subst (λ z → n ≤ z) (+-0 (length vis)) bud
    in ⊥-elim (n≮n (≤-trans le1 le2))

  exploreItem-props adj n (suc b) x xs vis false ex true xb nd bw bud cl =
    mkProps kv kw (ExploreProps.closed ih)
    where
    nd′ : NoDup (x ∷ vis)
    nd′ = nd-∷ ex nd
    bw′ : Below n (x ∷ vis)
    bw′ = bw-∷ (<ᵇ-sound {x} {n} xb) bw
    bud′ : n ≤ length (x ∷ vis) + b
    bud′ = subst (λ z → n ≤ z) (+-suc (length vis) b) bud
    cl′ : Closed adj n (x ∷ vis) (adj x ++ xs)
    cl′ u v eu ev v< = hitU (u ≡ᵇ x) refl eu
      where
      hitU : (c : Bool) → (u ≡ᵇ x) ≡ c → (c ∨ elemℕ u vis) ≡ true
        → elemℕ v (x ∷ vis) ≡ true ⊎ elemℕ v (adj x ++ xs) ≡ true
      hitU true beq _ =
        inj₂ (elem-++ˡ {v = v} {xs = adj x} {ys = xs}
          (subst (λ z → elemℕ v (adj z) ≡ true) (≡ᵇ-≡ u x beq) ev))
      hitU false _ eu′ with cl u v eu′ ev v<
      ... | inj₁ ev′ = inj₁ (elem-tail {j = v} {x = x} {xs = vis} ev′)
      ... | inj₂ ewl = hitV (v ≡ᵇ x) refl ewl
        where
        hitV : (d : Bool) → (v ≡ᵇ x) ≡ d → (d ∨ elemℕ v xs) ≡ true
          → elemℕ v (x ∷ vis) ≡ true ⊎ elemℕ v (adj x ++ xs) ≡ true
        hitV true  beq _    = inj₁ (∨-left {b = elemℕ v vis} beq)
        hitV false _   ewl′ = inj₂ (elem-++ʳ {v = v} {xs = adj x} {ys = xs} ewl′)
    ih = explore-props adj n b (adj x ++ xs) (x ∷ vis) nd′ bw′ bud′ cl′
    kv : ∀ u → elemℕ u vis ≡ true → elemℕ u (explore adj n b (adj x ++ xs) (x ∷ vis)) ≡ true
    kv u eu = ExploreProps.keepVis ih u (elem-tail {j = u} {x = x} {xs = vis} eu)
    kw : ∀ u → elemℕ u (x ∷ xs) ≡ true → u < n
       → elemℕ u (explore adj n b (adj x ++ xs) (x ∷ vis)) ≡ true
    kw u eu u< = hit (u ≡ᵇ x) refl eu
      where
      hit : (c : Bool) → (u ≡ᵇ x) ≡ c → (c ∨ elemℕ u xs) ≡ true
        → elemℕ u (explore adj n b (adj x ++ xs) (x ∷ vis)) ≡ true
      hit true  beq _   = ExploreProps.keepVis ih u (∨-left {b = elemℕ u vis} beq)
      hit false _   eu′ =
        ExploreProps.keepWl ih u (elem-++ʳ {v = u} {xs = adj x} {ys = xs} eu′) u<

path-in-closed : ∀ {σ : Sig} {adj : ℕ → List ℕ} {res : List ℕ}
  → (∀ u v → elemℕ v (edge σ u) ≡ true → elemℕ v (adj u) ≡ true)
  → (∀ u v → elemℕ u res ≡ true → elemℕ v (adj u) ≡ true → v < length (Sig.defs σ)
       → elemℕ v res ≡ true)
  → ∀ {i k} → elemℕ i res ≡ true → Path σ i k → elemℕ k res ≡ true
path-in-closed _ _ hi (p-here _) = hi
path-in-closed {σ} {adj} {res} hadj hcl hi (p-step {i} {j} e p) =
  path-in-closed {σ = σ} {adj = adj} {res = res} hadj hcl
    (hcl i j hi (hadj i j e) (edge-tgt {σ = σ} {i = i} {j = j} e)) p

reachFrom-≡ : ∀ σ i j → i < length (Sig.defs σ) → j < length (Sig.defs σ)
  → elemℕ j (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i) ≡ reaches σ i j
reachFrom-≡ σ i j i< j< = bool-same toR toF
  where
  n = length (Sig.defs σ)
  adj = adjLookup (adjTable σ)
  res = reachFrom adj n i
  toR : elemℕ j res ≡ true → reaches σ i j ≡ true
  toR el =
    reaches-complete
      (explore-sound {σ = σ} {adj = adj} {n = n} {b = n} {wl = i ∷ []} {vis = []} {src = i}
        (λ u v ev → subst (λ b → b ≡ true) (adj-iff σ u v) ev)
        (λ _ → λ ())
        (λ u eu → hit u (u ≡ᵇ i) refl eu)
        j el)
    where
    hit : ∀ u (c : Bool) → (u ≡ᵇ i) ≡ c → (c ∨ false) ≡ true → Path σ i u
    hit u true  beq _ = subst (Path σ i) (sym (≡ᵇ-≡ u i beq)) (p-here i)
    hit _ false _   ()
  toF : reaches σ i j ≡ true → elemℕ j res ≡ true
  toF r =
    let props = explore-props adj n n (i ∷ []) [] nd-[] bw-[] ≤-refl (λ _ _ → λ ())
        hi = ExploreProps.keepWl props i (∨-left {b = false} (≡ᵇ-refl i)) i<
    in path-in-closed {σ = σ} {adj = adj} {res = res}
         (λ u v ev → subst (λ b → b ≡ true) (sym (adj-iff σ u v)) ev)
         (ExploreProps.closed props)
         hi
         (reaches-sound {σ = σ} {src = i} {tgt = j} r)

------------------------------------------------------------------------
-- Precomputed reachability table and component extraction.
------------------------------------------------------------------------

buildReach : (ℕ → List ℕ) → ℕ → ℕ → List Def → List (List ℕ)
buildReach _   _ _ []       = []
buildReach adj n i (_ ∷ ds) = reachFrom adj n i ∷ buildReach adj n (suc i) ds

reachTable : Sig → List (List ℕ)
reachTable σ = buildReach (adjLookup (adjTable σ)) (length (Sig.defs σ)) 0 (Sig.defs σ)

compFastZip : List ℕ → ℕ → ℕ → List (List ℕ) → List ℕ
compFastZip _  _ _ []         = []
compFastZip ri i j (rj ∷ rts) =
  let rest = compFastZip ri i (suc j) rts in
  if elemℕ j ri ∧ elemℕ i rj then j ∷ rest else rest

compFastZip-≡ : ∀ σ i j ds
  → i < length (Sig.defs σ)
  → j + length ds ≤ length (Sig.defs σ)
  → compFastZip (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i) i j
      (buildReach (adjLookup (adjTable σ)) (length (Sig.defs σ)) j ds)
    ≡ compGo σ i j ds
compFastZip-≡ _ _ _ [] _ _ = refl
compFastZip-≡ σ i j (_ ∷ ds) i< le =
  let j< : j < length (Sig.defs σ)
      j< = ≤-trans (s≤s (≤-add-r j (length ds))) (subst (λ z → z ≤ length (Sig.defs σ)) (+-suc j (length ds)) le)
      le′ : suc j + length ds ≤ length (Sig.defs σ)
      le′ = subst (λ z → z ≤ length (Sig.defs σ)) (+-suc j (length ds)) le
      eq1 = reachFrom-≡ σ i j i< j<
      eq2 = reachFrom-≡ σ j i j< i<
      ih  = compFastZip-≡ σ i (suc j) ds i< le′
  in step (elemℕ j (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i))
          (reaches σ i j) eq1
          (elemℕ i (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) j))
          (reaches σ j i) eq2
          ih
  where
  ≤-add-r : ∀ a b → a ≤ a + b
  ≤-add-r zero    _ = z≤n
  ≤-add-r (suc a) b = s≤s (≤-add-r a b)

  step : ∀ a1 a2 → a1 ≡ a2 → ∀ b1 b2 → b1 ≡ b2
    → compFastZip (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i) i (suc j)
        (buildReach (adjLookup (adjTable σ)) (length (Sig.defs σ)) (suc j) ds)
      ≡ compGo σ i (suc j) ds
    → (if a1 ∧ b1 then j ∷ compFastZip (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i) i (suc j)
                           (buildReach (adjLookup (adjTable σ)) (length (Sig.defs σ)) (suc j) ds)
       else compFastZip (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i) i (suc j)
              (buildReach (adjLookup (adjTable σ)) (length (Sig.defs σ)) (suc j) ds))
      ≡ (if a2 ∧ b2 then j ∷ compGo σ i (suc j) ds else compGo σ i (suc j) ds)
  step a .a refl b .b refl ih rewrite ih = refl

compFast : Sig → List (List ℕ) → List ℕ → ℕ → List ℕ
compFast _ rtb ri i = compFastZip ri i 0 rtb

compFast-≡ : ∀ σ i → i < length (Sig.defs σ)
  → compFast σ (reachTable σ)
      (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i) i
    ≡ component σ i
compFast-≡ σ i i< = compFastZip-≡ σ i 0 (Sig.defs σ) i< ≤-refl

------------------------------------------------------------------------
-- checkSigFast: same body check as Muro.Check, taking the component
-- computed once from reachTable instead of recomputing component σ i.
------------------------------------------------------------------------

defRecWith : List ℕ → ℕ → List ℕ → RecSt 0
defRecWith blk i ps = recst (just i) ps (posOf blk ps i) Vec.[] Vec.[] false blk

allOkWith : ℕ → Sig → List ℕ → List ℕ → List ℕ → Bool
allOkWith _ _ _   []       _  = true
allOkWith k σ blk (i ∷ is) ps with lookupDef σ i
... | fail _ = false
... | ok d with check′ k σ (defRecWith blk i ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d)
... | ok _   = allOkWith k σ blk is ps
... | fail _ = false

findPosWith : ℕ → Sig → List ℕ → List (List ℕ) → Maybe (List ℕ)
findPosWith _ _ _   []         = nothing
findPosWith k σ blk (ps ∷ pss) =
  if allOkWith k σ blk blk ps then just ps else findPosWith k σ blk pss

pickPosWith : ℕ → Sig → List ℕ → Def → List (List ℕ)
pickPosWith k σ blk d =
  if recMode (Def.dmode d)
  then choose (sharedArgs σ blk)
  else List.map (_∷ []) (argPositions 0 (Def.dtype d))
  where
  choose : List (List ℕ) → List (List ℕ)
  choose pss with findPosWith k σ blk pss
  ... | just ps = ps ∷ []
  ... | nothing = if mutual? blk then [] else pss

checkAtWith : ℕ → Sig → List ℕ → ℕ → Def → List ℕ → Result (UseVec 0)
checkAtWith k σ blk i d ps =
  check′ k σ (defRecWith blk i ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d)

retryBodyWith : ℕ → Sig → List ℕ → ℕ → Def → String → List (List ℕ) → Result (UseVec 0)
retryBodyWith _ _ _   _ _ msg []         = fail msg
retryBodyWith k σ blk i d msg (ps ∷ pss) =
  case checkAtWith k σ blk i d ps of λ where
    (ok u)   → ok u
    (fail _) → retryBodyWith k σ blk i d msg pss

refuseSharedWith : ℕ → Sig → List ℕ → ℕ → Def → List (List ℕ) → Result (UseVec 0)
refuseSharedWith _ _ _   _ _ []       = fail noDescent
refuseSharedWith k σ blk i d (ps ∷ _) =
  case checkAtWith k σ blk i d ps of λ where
    (fail msg) → fail msg
    (ok _)     → fail noDescent

checkBodyAtWith : ℕ → Sig → List ℕ → ℕ → Def → List (List ℕ) → Result (UseVec 0)
checkBodyAtWith k σ blk i d [] with sharedArgs σ blk
... | [] = checkAtWith k σ blk i d (List.map (λ _ → 0) blk)
... | pss@(_ ∷ _) =
  if recMode (Def.dmode d) ∧ mutual? blk
  then refuseSharedWith k σ blk i d pss
  else checkAtWith k σ blk i d (List.map (λ _ → 0) blk)
checkBodyAtWith k σ blk i d (p ∷ ps) =
  case checkAtWith k σ blk i d p of λ where
    (ok u)     → ok u
    (fail msg) → retryBodyWith k σ blk i d msg ps

checkBodyWith : ℕ → Sig → List ℕ → ℕ → Def → Result (UseVec 0)
checkBodyWith k σ blk i d = checkBodyAtWith k σ blk i d (pickPosWith k σ blk d)

checkDefWith : ℕ → Sig → List ℕ → ℕ → Result ⊤
checkDefWith k σ blk i =
  lookupDef σ i >>= λ d →
  tag (Def.dname d Str.++ " type")
      (checkTy k σ emptyRec Vec.[] (Def.dtype d) >> runDecl k σ (Def.dmode d) (Def.dtype d)) >>
  tag (Def.dname d Str.++ " body") (checkBodyWith k σ blk i d) >>
  tag (Def.dname d Str.++ " productivity")
      (checkNu k σ blk Vec.[] (Def.dmode d) (Def.dtype d) (Def.dbody d)) >>
  ok tt

checkDefsFast : ℕ → Sig → List (List ℕ) → ℕ → List Def → List (List ℕ) → Result ⊤
checkDefsFast _ _ _   _ []       _          = ok tt
checkDefsFast k σ rtb i (_ ∷ ds) (ri ∷ ris) =
  checkDefWith k σ (compFast σ rtb ri i) i >>
  checkDefsFast k σ rtb (suc i) ds ris
checkDefsFast k σ _   i (_ ∷ ds) []         =
  checkDef k σ i >> checkDefs k σ (suc i) ds

checkSigFast : ℕ → Sig → Result ⊤
checkSigFast k σ =
  let rtb = reachTable σ
  in checkDatas k σ >> checkDefsFast k σ rtb 0 (Sig.defs σ) rtb

------------------------------------------------------------------------
-- Equivalence proof: checkSigFast k σ ≡ checkSig k σ.
------------------------------------------------------------------------

defRecWith-≡ : ∀ σ blk i ps → blk ≡ component σ i → defRecWith blk i ps ≡ defRec σ i ps
defRecWith-≡ _ _ _ _ refl = refl

allOkWith-≡ : ∀ k σ blk js ps
  → (∀ j → elemℕ j js ≡ true → blk ≡ component σ j)
  → allOkWith k σ blk js ps ≡ allOk k σ js ps
allOkWith-≡ _ _ _ [] _ _ = refl
allOkWith-≡ k σ blk (j ∷ js) ps h with lookupDef σ j
... | fail _ = refl
... | ok d
  rewrite defRecWith-≡ σ blk j ps (h j (elem-head j js))
  with check′ k σ (defRec σ j ps) Vec.[] (Def.dmode d) (Def.dbody d) (Def.dtype d)
... | fail _ = refl
... | ok _   = allOkWith-≡ k σ blk js ps (λ m em → h m (elem-tail {j = m} {x = j} {xs = js} em))

findPosWith-≡ : ∀ k σ i pss
  → findPosWith k σ (component σ i) pss ≡ findPos k σ (component σ i) pss
findPosWith-≡ _ _ _ [] = refl
findPosWith-≡ k σ i (ps ∷ pss)
  rewrite allOkWith-≡ k σ (component σ i) (component σ i) ps
            (λ j ej → sym (component-same σ i j ej))
  with allOk k σ (component σ i) ps
... | true  = refl
... | false = findPosWith-≡ k σ i pss

pickPosWith-≡ : ∀ k σ i d → pickPosWith k σ (component σ i) d ≡ pickPos k σ i d
pickPosWith-≡ k σ i d with recMode (Def.dmode d)
... | false = refl
... | true
  rewrite findPosWith-≡ k σ i (sharedArgs σ (component σ i))
  with findPos k σ (component σ i) (sharedArgs σ (component σ i))
... | just _  = refl
... | nothing = refl

checkAtWith-≡ : ∀ k σ i d ps → checkAtWith k σ (component σ i) i d ps ≡ checkAt k σ i d ps
checkAtWith-≡ _ _ _ _ _ = refl

retryBodyWith-≡ : ∀ k σ i d msg pss
  → retryBodyWith k σ (component σ i) i d msg pss ≡ retryBody k σ i d msg pss
retryBodyWith-≡ _ _ _ _ _ [] = refl
retryBodyWith-≡ k σ i d msg (ps ∷ pss) with checkAt k σ i d ps
... | ok _   = refl
... | fail _ = retryBodyWith-≡ k σ i d msg pss

refuseSharedWith-≡ : ∀ k σ i d pss
  → refuseSharedWith k σ (component σ i) i d pss ≡ refuseShared k σ i d pss
refuseSharedWith-≡ _ _ _ _ []       = refl
refuseSharedWith-≡ k σ i d (ps ∷ _) with checkAt k σ i d ps
... | fail _ = refl
... | ok _   = refl

checkBodyAtWith-≡ : ∀ k σ i d pss
  → checkBodyAtWith k σ (component σ i) i d pss ≡ checkBodyAt k σ i d pss
checkBodyAtWith-≡ k σ i d [] with sharedArgs σ (component σ i)
... | []      = refl
... | pss@(_ ∷ _) with recMode (Def.dmode d) ∧ mutual? (component σ i)
...   | true  = refuseSharedWith-≡ k σ i d pss
...   | false = refl
checkBodyAtWith-≡ k σ i d (p ∷ ps) with checkAt k σ i d p
... | ok _      = refl
... | fail msg  = retryBodyWith-≡ k σ i d msg ps

checkBodyWith-≡ : ∀ k σ i d → checkBodyWith k σ (component σ i) i d ≡ checkBody k σ i d
checkBodyWith-≡ k σ i d
  rewrite pickPosWith-≡ k σ i d = checkBodyAtWith-≡ k σ i d (pickPos k σ i d)

checkDefWith-≡ : ∀ k σ blk i → blk ≡ component σ i → checkDefWith k σ blk i ≡ checkDef k σ i
checkDefWith-≡ k σ .(component σ i) i refl with lookupDef σ i
... | fail _ = refl
... | ok d
  rewrite checkBodyWith-≡ k σ i d = refl

checkDefsFast-≡ : ∀ k σ i ds
  → i + length ds ≤ length (Sig.defs σ)
  → checkDefsFast k σ (reachTable σ) i ds
      (buildReach (adjLookup (adjTable σ)) (length (Sig.defs σ)) i ds)
    ≡ checkDefs k σ i ds
checkDefsFast-≡ _ _ _ [] _ = refl
checkDefsFast-≡ k σ i (_ ∷ ds) le =
  let i< : i < length (Sig.defs σ)
      i< = ≤-trans (s≤s (≤-add-r i (length ds)))
             (subst (λ z → z ≤ length (Sig.defs σ)) (+-suc i (length ds)) le)
      le′ : suc i + length ds ≤ length (Sig.defs σ)
      le′ = subst (λ z → z ≤ length (Sig.defs σ)) (+-suc i (length ds)) le
      eqD = checkDefWith-≡ k σ
              (compFast σ (reachTable σ)
                 (reachFrom (adjLookup (adjTable σ)) (length (Sig.defs σ)) i) i)
              i (compFast-≡ σ i i<)
      ih  = checkDefsFast-≡ k σ (suc i) ds le′
  in cong₂-seq eqD ih
  where
  ≤-add-r : ∀ a b → a ≤ a + b
  ≤-add-r zero    _ = z≤n
  ≤-add-r (suc a) b = s≤s (≤-add-r a b)

  cong₂-seq : ∀ {a1 a2 b1 b2 : Result ⊤} → a1 ≡ a2 → b1 ≡ b2 → (a1 >> b1) ≡ (a2 >> b2)
  cong₂-seq refl refl = refl

checkSigFast-≡ : ∀ k σ → checkSigFast k σ ≡ checkSig k σ
checkSigFast-≡ k σ =
  cong (checkDatas k σ >>_) (checkDefsFast-≡ k σ 0 (Sig.defs σ) ≤-refl)
