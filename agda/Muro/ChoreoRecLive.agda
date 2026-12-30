------------------------------------------------------------------------
-- Coinductive local denotation and deadlock freedom for recursive
-- choreographies, with no crashes and no `TERMINATING` pragmas.
--
-- Each role runs `denoteL (placeR g r) : ∞Local`, the coinductive
-- unfolding of its recursive local projection `localR g r` from
-- `Muro.ChoreoRec`. One unfolding reads `headL`, which unrolls any
-- leading `muL` binders structurally on `lmuDepth`.
--
-- As in `Muro.ChoreoLive`, execution is synchronous rendezvous:
-- `msg a b ℓ A` matches one `l-send` with one `l-recv`, and `pick p ℓ`
-- is a synchronous multicast choice matching `p` at `l-sel` with every
-- other role at `l-bra p` on branch `ℓ`. An independent message may
-- fire under a prefix message (`g-under`) and after a guarded loop
-- unfolding (`g-mu`), so a role that has not yet stepped can stay at
-- its folded local type while the residual global type unfolds it once;
-- `_≈ˢ_` (pointwise bisimulation `_~ᴸ_` on `System∞`) relates the two.
--
-- `projectSExp-elab` and `pairwise-dual-∞Proto` prove that every
-- pairwise projection of a `WellFormedR` choreography elaborates
-- cleanly in `Muro.Rec.elabC` and denotes coinductively dual
-- `Muro.Rec.∞Proto`s (`dual∞ (unfoldC cS) ~ unfoldC cT`).
-- `proj-step∞` and `proj-unstep∞` give the operational correspondence
-- up to `_≈ˢ_`. `ChoreoProgress∞` is the guarded coinductive progress
-- witness: a system is `AllEnd∞`, or it can take a `_─[_]→ˢ∞_` step and
-- every outgoing `_─[_]→ˢ∞_` step lands in `ChoreoProgress∞`.
-- `choreo-progress∞` builds that witness for every `WellFormedR`
-- choreography, `choreo-progress-reach∞` reads finite reachability
-- off it, and `embedSys-build` / `embedSys-step` / `embedSys-unstep` /
-- `embedG-progress∞` establish exact system-step conservative extension
-- over finite `Muro.ChoreoLive`.
------------------------------------------------------------------------

{-# OPTIONS --safe --guardedness #-}

module Muro.ChoreoRecLive where

open import Data.Bool.Base using (Bool; true; false; if_then_else_; _∧_; _∨_; not)
open import Data.Empty using (⊥; ⊥-elim)
open import Data.List.Base using (List; []; _∷_)
open import Data.Maybe.Base using (Maybe; just; nothing)
open import Data.Nat.Base using (ℕ; zero; suc; _≤_; z≤n; s≤s)
open import Data.Nat.Properties using (≤-refl)
open import Data.Product using (Σ; _×_; _,_; proj₁; proj₂)
open import Data.String.Base using (String)
open import Data.String.Properties using (_≟_)
open import Data.Sum.Base using (_⊎_; inj₁; inj₂)
open import Relation.Binary.PropositionalEquality using (_≡_; refl; sym; trans; cong; cong₂; subst)
open import Relation.Nullary.Decidable.Core using (yes; no)
open import Relation.Nullary.Negation.Core using (¬_)

open import Muro.Session using (Ty; unit; nat)
open import Muro.Rec using
  ( SExp; end; send; recv; choose; branch; mu; svar; dualS
  ; GExp; g-end; g-send; g-recv; g-choose; g-branch
  ; CExp; c-emb; c-var; c-mu; dualC
  ; Stat; ung; gua; SCtx; guard; find
  ; Elab; good; bad-free; bad-unguarded; elabC; elabNest
  ; cont; unfold; ∞Proto; dual∞; _~_; comm; bindAll
  )
open import Muro.Choreo using (DecEq; yes′; no′; ok; Role; role; role-eq)
open import Muro.ChoreoPrefix using (Ev; msg; pick)
open import Muro.ChoreoLive using (
  Local; local; place; System; build; Lookup; set; ArmL; armL-agrees; cut; cut-bra;
  Rest; Ready; apply; _─[_]→ˢ_; AllEnd; ae[]; ae∷;
  mapL; true≢false; left; right; not-true; just-inj; dec; ≢-sym;
  mem; distinct?; long?; WellFormed;
  Has; hhere; hlater; mem-here; mem-has; mem-tail)
  renaming (endL to fendL; send to fsendL; recv to frecvL; sel to fselL; bra to fbraL;
            here to fhere; later to flater; at to fat; skip to fskip;
            rz to frz; r-cons to fr-cons; r-here to fr-here; r-later to fr-later;
            s-msg to fs-msg; s-pick to fs-pick)
open import Muro.ChoreoRec

------------------------------------------------------------------------
-- Connection between `RSExp` (`Muro.ChoreoRec`) and `Muro.Rec.SExp`.
------------------------------------------------------------------------

toSExp : RSExp → SExp
toSExp rsend-end = end
toSExp (rsend-s A s) = send A (toSExp s)
toSExp (rrecv-s A s) = recv A (toSExp s)
toSExp (rchoose-s s t) = choose (toSExp s) (toSExp t)
toSExp (rbranch-s s t) = branch (toSExp s) (toSExp t)
toSExp (rmu-s x s) = mu x (toSExp s)
toSExp (rvar-s x) = svar x

toSExp-dual : ∀ s → toSExp (dualRS s) ≡ dualS (toSExp s)
toSExp-dual rsend-end = refl
toSExp-dual (rsend-s A s) = cong (recv A) (toSExp-dual s)
toSExp-dual (rrecv-s A s) = cong (send A) (toSExp-dual s)
toSExp-dual (rchoose-s s t) = cong₂ branch (toSExp-dual s) (toSExp-dual t)
toSExp-dual (rbranch-s s t) = cong₂ choose (toSExp-dual s) (toSExp-dual t)
toSExp-dual (rmu-s x s) = cong (mu x) (toSExp-dual s)
toSExp-dual (rvar-s _) = refl

projectSExp : RGType → Role → Role → Maybe SExp
projectSExp g r s = mapL toSExp (projectR g r s)

pairwise-dual-SExp : ∀ g r s S →
  projectSExp g r s ≡ just S →
  projectSExp g s r ≡ just (dualS S)
pairwise-dual-SExp g r s S eq with projectR g r s in pq
pairwise-dual-SExp _ _ _ _ () | nothing
pairwise-dual-SExp g r s .(toSExp rs) refl | just rs
  rewrite pairwise-dualR g r s rs pq = cong just (toSExp-dual rs)

-- Every pairwise projection of a `WellFormedR` choreography elaborates
-- cleanly in `Muro.Rec.elabC` and denotes coinductively dual `∞Proto`s.

unfoldC : CExp → ∞Proto
unfoldC c = unfold (proj₁ (cont [] c)) (proj₂ (cont [] c))

comm-unfoldC : ∀ c → dual∞ (unfoldC c) ~ unfoldC (dualC c)
comm-unfoldC (c-emb g) = comm [] g
comm-unfoldC (c-var _) = comm [] g-end
comm-unfoldC (c-mu xs g) = comm (bindAll xs g []) g

∨-inl : ∀ a b → a ≡ true → a ∨ b ≡ true
∨-inl true _ refl = refl

∨-inr : ∀ a b → b ≡ true → a ∨ b ≡ true
∨-inr false true refl = refl
∨-inr true true refl = refl

find-guard-guaR : ∀ z Γ s → find z Γ ≡ just s → find z (guard Γ) ≡ just gua
find-guard-guaR _ [] _ ()
find-guard-guaR z ((y , _) ∷ Γ) s eq with z ≟ y
... | yes _ = refl
... | no _ = find-guard-guaR z Γ s eq

AllGuaB : SCtx → RBin → Set
AllGuaB Γ b = ∀ z → mentionsB z b ≡ true → find z Γ ≡ just gua

AllInB : SCtx → RBin → Set
AllInB Γ b = ∀ z → mentionsB z b ≡ true → Σ Stat (λ s → find z Γ ≡ just s)

allGua-guard : ∀ Γ b → AllGuaB Γ b → AllGuaB (guard Γ) b
allGua-guard Γ b hyp z mz = find-guard-guaR z Γ gua (hyp z mz)

allIn-guard : ∀ Γ b → AllInB Γ b → AllGuaB (guard Γ) b
allIn-guard Γ b hyp z mz with hyp z mz
... | s , eq = find-guard-guaR z Γ s eq

allIn-push : ∀ x Γ b → AllInB Γ (rbmu x b) → AllInB ((x , ung) ∷ Γ) b
allIn-push x Γ b hyp z mz with z ≟ x in eq
... | yes _ = ung , refl
... | no _ = hyp z (subst (λ d → (if dec d then false else mentionsB z b) ≡ true) (sym eq) mz)

allGua-push : ∀ x Γ b → AllGuaB Γ (rbmu x b) → AllInB ((x , ung) ∷ Γ) b
allGua-push x Γ b hyp z mz with z ≟ x in eq
... | yes _ = ung , refl
... | no _ = gua , hyp z (subst (λ d → (if dec d then false else mentionsB z b) ≡ true) (sym eq) mz)

mutual
  elabB-good : ∀ Γ b → cleanB b ≡ true → AllGuaB Γ b →
    Σ CExp (λ c → elabC Γ (toSExp ⌊ b ⌋ᴿ) ≡ good c)
  elabB-good _ rbend _ _ = c-emb g-end , refl
  elabB-good Γ (rbsend A b) cl hyp
    with elabB-good (guard Γ) b cl (allGua-guard Γ b hyp)
  ... | c , eq rewrite eq = c-emb (g-send A c) , refl
  elabB-good Γ (rbrecv A b) cl hyp
    with elabB-good (guard Γ) b cl (allGua-guard Γ b hyp)
  ... | c , eq rewrite eq = c-emb (g-recv A c) , refl
  elabB-good Γ (rbchoose b1 b2) cl hyp
    with elabB-good (guard Γ) b1 (left (cleanB b1) (cleanB b2) cl)
           (allGua-guard Γ b1 (λ z mz → hyp z (∨-inl (mentionsB z b1) (mentionsB z b2) mz)))
       | elabB-good (guard Γ) b2 (right (cleanB b1) (cleanB b2) cl)
           (allGua-guard Γ b2 (λ z mz → hyp z (∨-inr (mentionsB z b1) (mentionsB z b2) mz)))
  ... | c1 , eq1 | c2 , eq2 rewrite eq1 | eq2 = c-emb (g-choose c1 c2) , refl
  elabB-good Γ (rbbranch b1 b2) cl hyp
    with elabB-good (guard Γ) b1 (left (cleanB b1) (cleanB b2) cl)
           (allGua-guard Γ b1 (λ z mz → hyp z (∨-inl (mentionsB z b1) (mentionsB z b2) mz)))
       | elabB-good (guard Γ) b2 (right (cleanB b1) (cleanB b2) cl)
           (allGua-guard Γ b2 (λ z mz → hyp z (∨-inr (mentionsB z b1) (mentionsB z b2) mz)))
  ... | c1 , eq1 | c2 , eq2 rewrite eq1 | eq2 = c-emb (g-branch c1 c2) , refl
  elabB-good Γ (rbvar x) _ hyp with hyp x (dec-refl x)
    where
    dec-refl : ∀ z → dec (z ≟ z) ≡ true
    dec-refl z with z ≟ z
    ... | yes _ = refl
    ... | no ¬zz = ⊥-elim (¬zz refl)
  ... | eqF rewrite eqF = c-var x , refl
  elabB-good Γ (rbmu x b) cl hyp =
    elabNestB-good (x ∷ []) ((x , ung) ∷ Γ) b
      (right (not (anyHeadVarB b)) (cleanB b) cl)
      (not-true (anyHeadVarB b) (left (not (anyHeadVarB b)) (cleanB b) cl))
      (allGua-push x Γ b hyp)

  elabNestB-good : ∀ xs Γ b → cleanB b ≡ true → anyHeadVarB b ≡ false → AllInB Γ b →
    Σ CExp (λ c → elabNest xs Γ (toSExp ⌊ b ⌋ᴿ) ≡ good c)
  elabNestB-good _ _ rbend _ _ _ = c-emb g-end , refl
  elabNestB-good _ _ (rbvar _) _ () _
  elabNestB-good xs Γ (rbsend A b) cl _ hyp
    with elabB-good (guard Γ) b cl (allIn-guard Γ b hyp)
  ... | c , eq rewrite eq = c-mu xs (g-send A c) , refl
  elabNestB-good xs Γ (rbrecv A b) cl _ hyp
    with elabB-good (guard Γ) b cl (allIn-guard Γ b hyp)
  ... | c , eq rewrite eq = c-mu xs (g-recv A c) , refl
  elabNestB-good xs Γ (rbchoose b1 b2) cl _ hyp
    with elabB-good (guard Γ) b1 (left (cleanB b1) (cleanB b2) cl)
           (allIn-guard Γ b1 (λ z mz → hyp z (∨-inl (mentionsB z b1) (mentionsB z b2) mz)))
       | elabB-good (guard Γ) b2 (right (cleanB b1) (cleanB b2) cl)
           (allIn-guard Γ b2 (λ z mz → hyp z (∨-inr (mentionsB z b1) (mentionsB z b2) mz)))
  ... | c1 , eq1 | c2 , eq2 rewrite eq1 | eq2 = c-mu xs (g-choose c1 c2) , refl
  elabNestB-good xs Γ (rbbranch b1 b2) cl _ hyp
    with elabB-good (guard Γ) b1 (left (cleanB b1) (cleanB b2) cl)
           (allIn-guard Γ b1 (λ z mz → hyp z (∨-inl (mentionsB z b1) (mentionsB z b2) mz)))
       | elabB-good (guard Γ) b2 (right (cleanB b1) (cleanB b2) cl)
           (allIn-guard Γ b2 (λ z mz → hyp z (∨-inr (mentionsB z b1) (mentionsB z b2) mz)))
  ... | c1 , eq1 | c2 , eq2 rewrite eq1 | eq2 = c-mu xs (g-branch c1 c2) , refl
  elabNestB-good xs Γ (rbmu y b) cl hv hyp =
    elabNestB-good (y ∷ xs) ((y , ung) ∷ Γ) b
      (right (not (anyHeadVarB b)) (cleanB b) cl) hv (allIn-push y Γ b hyp)

mutual
  elabC-bin-dual : ∀ Γ b c →
    elabC Γ (toSExp ⌊ b ⌋ᴿ) ≡ good c →
    elabC Γ (toSExp ⌊ rbin-dual b ⌋ᴿ) ≡ good (dualC c)
  elabC-bin-dual _ rbend .(c-emb g-end) refl = refl
  elabC-bin-dual Γ (rbsend A b) c eq with elabC (guard Γ) (toSExp ⌊ b ⌋ᴿ) in eq1
  elabC-bin-dual _ (rbsend _ _) _ () | bad-free _
  elabC-bin-dual _ (rbsend _ _) _ () | bad-unguarded
  elabC-bin-dual Γ (rbsend A b) .(c-emb (g-send A c1)) refl | good c1
    rewrite elabC-bin-dual (guard Γ) b c1 eq1 = refl
  elabC-bin-dual Γ (rbrecv A b) c eq with elabC (guard Γ) (toSExp ⌊ b ⌋ᴿ) in eq1
  elabC-bin-dual _ (rbrecv _ _) _ () | bad-free _
  elabC-bin-dual _ (rbrecv _ _) _ () | bad-unguarded
  elabC-bin-dual Γ (rbrecv A b) .(c-emb (g-recv A c1)) refl | good c1
    rewrite elabC-bin-dual (guard Γ) b c1 eq1 = refl
  elabC-bin-dual Γ (rbchoose b1 b2) c eq
    with elabC (guard Γ) (toSExp ⌊ b1 ⌋ᴿ) in eq1 | elabC (guard Γ) (toSExp ⌊ b2 ⌋ᴿ) in eq2
  elabC-bin-dual _ (rbchoose _ _) _ () | bad-free _ | _
  elabC-bin-dual _ (rbchoose _ _) _ () | bad-unguarded | _
  elabC-bin-dual _ (rbchoose _ _) _ () | good _ | bad-free _
  elabC-bin-dual _ (rbchoose _ _) _ () | good _ | bad-unguarded
  elabC-bin-dual Γ (rbchoose b1 b2) .(c-emb (g-choose c1 c2)) refl | good c1 | good c2
    rewrite elabC-bin-dual (guard Γ) b1 c1 eq1 | elabC-bin-dual (guard Γ) b2 c2 eq2 = refl
  elabC-bin-dual Γ (rbbranch b1 b2) c eq
    with elabC (guard Γ) (toSExp ⌊ b1 ⌋ᴿ) in eq1 | elabC (guard Γ) (toSExp ⌊ b2 ⌋ᴿ) in eq2
  elabC-bin-dual _ (rbbranch _ _) _ () | bad-free _ | _
  elabC-bin-dual _ (rbbranch _ _) _ () | bad-unguarded | _
  elabC-bin-dual _ (rbbranch _ _) _ () | good _ | bad-free _
  elabC-bin-dual _ (rbbranch _ _) _ () | good _ | bad-unguarded
  elabC-bin-dual Γ (rbbranch b1 b2) .(c-emb (g-branch c1 c2)) refl | good c1 | good c2
    rewrite elabC-bin-dual (guard Γ) b1 c1 eq1 | elabC-bin-dual (guard Γ) b2 c2 eq2 = refl
  elabC-bin-dual Γ (rbvar x) c eq with find x Γ
  elabC-bin-dual _ (rbvar _) _ () | nothing
  elabC-bin-dual _ (rbvar _) _ () | just ung
  elabC-bin-dual _ (rbvar x) .(c-var x) refl | just gua = refl
  elabC-bin-dual Γ (rbmu x b) c eq =
    elabNest-bin-dual (x ∷ []) ((x , ung) ∷ Γ) b c eq

  elabNest-bin-dual : ∀ xs Γ b c →
    elabNest xs Γ (toSExp ⌊ b ⌋ᴿ) ≡ good c →
    elabNest xs Γ (toSExp ⌊ rbin-dual b ⌋ᴿ) ≡ good (dualC c)
  elabNest-bin-dual _ _ rbend .(c-emb g-end) refl = refl
  elabNest-bin-dual _ Γ (rbvar x) c eq with find x Γ
  elabNest-bin-dual _ _ (rbvar _) _ () | nothing
  elabNest-bin-dual _ _ (rbvar _) _ () | just ung
  elabNest-bin-dual _ _ (rbvar x) .(c-var x) refl | just gua = refl
  elabNest-bin-dual xs Γ (rbmu y b) c eq =
    elabNest-bin-dual (y ∷ xs) ((y , ung) ∷ Γ) b c eq
  elabNest-bin-dual xs Γ (rbsend A b) c eq with elabC (guard Γ) (toSExp ⌊ b ⌋ᴿ) in eq1
  elabNest-bin-dual _ _ (rbsend _ _) _ () | bad-free _
  elabNest-bin-dual _ _ (rbsend _ _) _ () | bad-unguarded
  elabNest-bin-dual xs Γ (rbsend A b) .(c-mu xs (g-send A c1)) refl | good c1
    rewrite elabC-bin-dual (guard Γ) b c1 eq1 = refl
  elabNest-bin-dual xs Γ (rbrecv A b) c eq with elabC (guard Γ) (toSExp ⌊ b ⌋ᴿ) in eq1
  elabNest-bin-dual _ _ (rbrecv _ _) _ () | bad-free _
  elabNest-bin-dual _ _ (rbrecv _ _) _ () | bad-unguarded
  elabNest-bin-dual xs Γ (rbrecv A b) .(c-mu xs (g-recv A c1)) refl | good c1
    rewrite elabC-bin-dual (guard Γ) b c1 eq1 = refl
  elabNest-bin-dual xs Γ (rbchoose b1 b2) c eq
    with elabC (guard Γ) (toSExp ⌊ b1 ⌋ᴿ) in eq1 | elabC (guard Γ) (toSExp ⌊ b2 ⌋ᴿ) in eq2
  elabNest-bin-dual _ _ (rbchoose _ _) _ () | bad-free _ | _
  elabNest-bin-dual _ _ (rbchoose _ _) _ () | bad-unguarded | _
  elabNest-bin-dual _ _ (rbchoose _ _) _ () | good _ | bad-free _
  elabNest-bin-dual _ _ (rbchoose _ _) _ () | good _ | bad-unguarded
  elabNest-bin-dual xs Γ (rbchoose b1 b2) .(c-mu xs (g-choose c1 c2)) refl | good c1 | good c2
    rewrite elabC-bin-dual (guard Γ) b1 c1 eq1 | elabC-bin-dual (guard Γ) b2 c2 eq2 = refl
  elabNest-bin-dual xs Γ (rbbranch b1 b2) c eq
    with elabC (guard Γ) (toSExp ⌊ b1 ⌋ᴿ) in eq1 | elabC (guard Γ) (toSExp ⌊ b2 ⌋ᴿ) in eq2
  elabNest-bin-dual _ _ (rbbranch _ _) _ () | bad-free _ | _
  elabNest-bin-dual _ _ (rbbranch _ _) _ () | bad-unguarded | _
  elabNest-bin-dual _ _ (rbbranch _ _) _ () | good _ | bad-free _
  elabNest-bin-dual _ _ (rbbranch _ _) _ () | good _ | bad-unguarded
  elabNest-bin-dual xs Γ (rbbranch b1 b2) .(c-mu xs (g-branch c1 c2)) refl | good c1 | good c2
    rewrite elabC-bin-dual (guard Γ) b1 c1 eq1 | elabC-bin-dual (guard Γ) b2 c2 eq2 = refl

projectSExp-elab : ∀ {g rs r s S} →
  WellFormedR g rs → ¬ (r ≡ s) →
  projectSExp g r s ≡ just S →
  Σ CExp (λ c → elabC [] S ≡ good c)
projectSExp-elab {g} {rs} {r} {s} w ¬rs eq with projectBinR g r s in pb
projectSExp-elab _ _ () | nothing
projectSExp-elab {g} {rs} {r} {s} w ¬rs refl | just b =
  elabB-good [] b (projectBinR-clean g r s b pb)
    (λ z mz → ⊥-elim (false≢true
      (trans (sym (projectBinR-no-var z g r s b ¬rs (guarded-closed {g} (wfR-gua w) z) pb)) mz)))

pairwise-dual-∞Proto : ∀ {g rs r s S T} →
  WellFormedR g rs → ¬ (r ≡ s) →
  projectSExp g r s ≡ just S →
  projectSExp g s r ≡ just T →
  Σ CExp (λ cS → Σ CExp (λ cT →
    elabC [] S ≡ good cS ×
    elabC [] T ≡ good cT ×
    dual∞ (unfoldC cS) ~ unfoldC cT))
pairwise-dual-∞Proto {g} {rs} {r} {s} w ¬rs eqS eqT with projectBinR g r s in pb
pairwise-dual-∞Proto _ _ () _ | nothing
pairwise-dual-∞Proto {g} {rs} {r} {s} w ¬rs refl eqT | just b
  with elabB-good [] b (projectBinR-clean g r s b pb)
         (λ z mz → ⊥-elim (false≢true
           (trans (sym (projectBinR-no-var z g r s b ¬rs (guarded-closed {g} (wfR-gua w) z) pb)) mz)))
... | cS , elS =
  let pbDual = projectBinR-dual g r s b pb
      tEq : toSExp ⌊ rbin-dual b ⌋ᴿ ≡ _
      tEq = just-inj (trans (sym (cong (λ m → mapL toSExp (eraseR m)) pbDual)) eqT)
      elT = subst (λ X → elabC [] X ≡ good (dualC cS)) tEq (elabC-bin-dual [] b cS elS)
  in cS , dualC cS , elS , elT , comm-unfoldC cS

------------------------------------------------------------------------
-- Coinductive local types and their coalgebra denotation from `RLocal`.
------------------------------------------------------------------------

data ArmLF (P A : Set) : Set where
  al-nil  : ArmLF P A
  al-cons : String → P → A → ArmLF P A

mutual
  record ∞Local : Set where
    coinductive
    field obsL : LStep ∞Local ArmsL∞

  record ArmsL∞ : Set where
    coinductive
    field aheadL : ArmLF ∞Local ArmsL∞

open ∞Local
open ArmsL∞

mutual
  denoteL : RLocal → ∞Local
  obsL (denoteL L) = mapLStep (headL L)

  mapLStep : LStep RLocal (List (String × RLocal)) → LStep ∞Local ArmsL∞
  mapLStep l-end = l-end
  mapLStep (l-send q ℓ A k) = l-send q ℓ A (denoteL k)
  mapLStep (l-recv q ℓ A k) = l-recv q ℓ A (denoteL k)
  mapLStep (l-sel as) = l-sel (denoteArmsL as)
  mapLStep (l-bra q as) = l-bra q (denoteArmsL as)

  denoteArmsL : List (String × RLocal) → ArmsL∞
  aheadL (denoteArmsL []) = al-nil
  aheadL (denoteArmsL ((ℓ , k) ∷ as)) = al-cons ℓ (denoteL k) (denoteArmsL as)

unfold-obs : ∀ {x g0 rs} → WellFormedR (rmuG x g0) rs → ∀ r →
  obsL (denoteL (placeR (rmuG x g0) r)) ≡
  obsL (denoteL (placeR (substG x (rmuG x g0) g0) r))
unfold-obs {x} {g0} {rs} w r =
  cong mapLStep
    (unfold-place-head {x} {g0} r
      (wfR-ns {rmuG x g0} {rs} w)
      (wfR-ch {rmuG x g0} {rs} w)
      (wfR-gua {rmuG x g0} {rs} w))

------------------------------------------------------------------------
-- Coinductive bisimulation on `∞Local` and `ArmsL∞`.
------------------------------------------------------------------------

mutual
  data _~ᴸStep_ : LStep ∞Local ArmsL∞ → LStep ∞Local ArmsL∞ → Set where
    ~l-end  : l-end ~ᴸStep l-end
    ~l-send : ∀ {q ℓ A p p′} → p ~ᴸ p′ → l-send q ℓ A p ~ᴸStep l-send q ℓ A p′
    ~l-recv : ∀ {q ℓ A p p′} → p ~ᴸ p′ → l-recv q ℓ A p ~ᴸStep l-recv q ℓ A p′
    ~l-sel  : ∀ {as bs} → as ~ᴬ bs → l-sel as ~ᴸStep l-sel bs
    ~l-bra  : ∀ {q as bs} → as ~ᴬ bs → l-bra q as ~ᴸStep l-bra q bs

  data _~ᴬStep_ : ArmLF ∞Local ArmsL∞ → ArmLF ∞Local ArmsL∞ → Set where
    ~al-nil  : al-nil ~ᴬStep al-nil
    ~al-cons : ∀ {ℓ p p′ as bs} → p ~ᴸ p′ → as ~ᴬ bs →
               al-cons ℓ p as ~ᴬStep al-cons ℓ p′ bs

  record _~ᴸ_ (p q : ∞Local) : Set where
    coinductive
    field obs~ : obsL p ~ᴸStep obsL q

  record _~ᴬ_ (as bs : ArmsL∞) : Set where
    coinductive
    field aobs~ : aheadL as ~ᴬStep aheadL bs

open _~ᴸ_
open _~ᴬ_

mutual
  ~ᴸ-refl : ∀ (p : ∞Local) → p ~ᴸ p
  obs~ (~ᴸ-refl p) = ~ᴸStep-refl (obsL p)

  ~ᴸStep-refl : ∀ (s : LStep ∞Local ArmsL∞) → s ~ᴸStep s
  ~ᴸStep-refl l-end = ~l-end
  ~ᴸStep-refl (l-send _ _ _ k) = ~l-send (~ᴸ-refl k)
  ~ᴸStep-refl (l-recv _ _ _ k) = ~l-recv (~ᴸ-refl k)
  ~ᴸStep-refl (l-sel as) = ~l-sel (~ᴬ-refl as)
  ~ᴸStep-refl (l-bra _ as) = ~l-bra (~ᴬ-refl as)

  ~ᴬ-refl : ∀ (as : ArmsL∞) → as ~ᴬ as
  aobs~ (~ᴬ-refl as) with aheadL as
  ... | al-nil = ~al-nil
  ... | al-cons _ k rest = ~al-cons (~ᴸ-refl k) (~ᴬ-refl rest)

eq-obs-~ᴸ : ∀ {p q} → obsL p ≡ obsL q → p ~ᴸ q
obs~ (eq-obs-~ᴸ {p} eq) rewrite sym eq = ~ᴸStep-refl (obsL p)

mutual
  ~ᴸ-sym : ∀ {p q} → p ~ᴸ q → q ~ᴸ p
  obs~ (~ᴸ-sym {p} {q} sim) with obsL p | obsL q | obs~ sim
  ... | _ | _ | ~l-end = ~l-end
  ... | _ | _ | ~l-send s = ~l-send (~ᴸ-sym s)
  ... | _ | _ | ~l-recv s = ~l-recv (~ᴸ-sym s)
  ... | _ | _ | ~l-sel s = ~l-sel (~ᴬ-sym s)
  ... | _ | _ | ~l-bra s = ~l-bra (~ᴬ-sym s)

  ~ᴬ-sym : ∀ {as bs} → as ~ᴬ bs → bs ~ᴬ as
  aobs~ (~ᴬ-sym {as} {bs} sim) with aheadL as | aheadL bs | aobs~ sim
  ... | _ | _ | ~al-nil = ~al-nil
  ... | _ | _ | ~al-cons s r = ~al-cons (~ᴸ-sym s) (~ᴬ-sym r)

mutual
  ~ᴸ-trans : ∀ {p q u} → p ~ᴸ q → q ~ᴸ u → p ~ᴸ u
  obs~ (~ᴸ-trans {p} {q} {u} s1 s2)
    with obsL p | obsL q | obsL u | obs~ s1 | obs~ s2
  ... | _ | _ | _ | ~l-end | ~l-end = ~l-end
  ... | _ | _ | _ | ~l-send a | ~l-send b = ~l-send (~ᴸ-trans a b)
  ... | _ | _ | _ | ~l-recv a | ~l-recv b = ~l-recv (~ᴸ-trans a b)
  ... | _ | _ | _ | ~l-sel a | ~l-sel b = ~l-sel (~ᴬ-trans a b)
  ... | _ | _ | _ | ~l-bra a | ~l-bra b = ~l-bra (~ᴬ-trans a b)

  ~ᴬ-trans : ∀ {as bs cs} → as ~ᴬ bs → bs ~ᴬ cs → as ~ᴬ cs
  aobs~ (~ᴬ-trans {as} {bs} {cs} s1 s2)
    with aheadL as | aheadL bs | aheadL cs | aobs~ s1 | aobs~ s2
  ... | _ | _ | _ | ~al-nil | ~al-nil = ~al-nil
  ... | _ | _ | _ | ~al-cons a r1 | ~al-cons b r2 =
      ~al-cons (~ᴸ-trans a b) (~ᴬ-trans r1 r2)

inv-~l-end : ∀ {s} → l-end ~ᴸStep s → s ≡ l-end
inv-~l-end ~l-end = refl

inv-~l-send : ∀ {q ℓ A p s} → l-send q ℓ A p ~ᴸStep s →
  Σ ∞Local (λ p′ → s ≡ l-send q ℓ A p′ × (p ~ᴸ p′))
inv-~l-send (~l-send sim) = _ , refl , sim

inv-~l-recv : ∀ {q ℓ A p s} → l-recv q ℓ A p ~ᴸStep s →
  Σ ∞Local (λ p′ → s ≡ l-recv q ℓ A p′ × (p ~ᴸ p′))
inv-~l-recv (~l-recv sim) = _ , refl , sim

inv-~l-sel : ∀ {as s} → l-sel as ~ᴸStep s →
  Σ ArmsL∞ (λ bs → s ≡ l-sel bs × (as ~ᴬ bs))
inv-~l-sel (~l-sel sim) = _ , refl , sim

inv-~l-bra : ∀ {q as s} → l-bra q as ~ᴸStep s →
  Σ ArmsL∞ (λ bs → s ≡ l-bra q bs × (as ~ᴬ bs))
inv-~l-bra (~l-bra sim) = _ , refl , sim

inv-~al-cons : ∀ {ℓ p rest s} → al-cons ℓ p rest ~ᴬStep s →
  Σ ∞Local (λ p′ → Σ ArmsL∞ (λ rest′ →
    s ≡ al-cons ℓ p′ rest′ × (p ~ᴸ p′) × (rest ~ᴬ rest′)))
inv-~al-cons (~al-cons sp sr) = _ , _ , refl , sp , sr

l-send-inj : ∀ {q ℓ A p q′ ℓ′ A′ p′} →
  l-send {∞Local} {ArmsL∞} q ℓ A p ≡ l-send q′ ℓ′ A′ p′ →
  q ≡ q′ × ℓ ≡ ℓ′ × A ≡ A′ × p ≡ p′
l-send-inj refl = refl , refl , refl , refl

l-recv-inj : ∀ {q ℓ A p q′ ℓ′ A′ p′} →
  l-recv {∞Local} {ArmsL∞} q ℓ A p ≡ l-recv q′ ℓ′ A′ p′ →
  q ≡ q′ × ℓ ≡ ℓ′ × A ≡ A′ × p ≡ p′
l-recv-inj refl = refl , refl , refl , refl

l-sel-inj : ∀ {as bs} → l-sel {∞Local} {ArmsL∞} as ≡ l-sel bs → as ≡ bs
l-sel-inj refl = refl

al-cons-inj : ∀ {ℓ L rest k M rest′} →
  al-cons {∞Local} {ArmsL∞} ℓ L rest ≡ al-cons k M rest′ →
  ℓ ≡ k × L ≡ M × rest ≡ rest′
al-cons-inj refl = refl , refl , refl

------------------------------------------------------------------------
-- Systems of coinductive local types and pointwise bisimulation `_≈ˢ_`.
------------------------------------------------------------------------

System∞ : Set
System∞ = List (Role × ∞Local)

buildP∞ : (Role → ∞Local) → List Role → System∞
buildP∞ _ [] = []
buildP∞ f (r ∷ rs) = (r , f r) ∷ buildP∞ f rs

place∞ : RGType → Role → ∞Local
place∞ g r = denoteL (placeR g r)

build∞ : RGType → List Role → System∞
build∞ g rs = buildP∞ (place∞ g) rs

sys-of∞ : (g : RGType) (rs : List Role) → WellFormedR g rs → System∞
sys-of∞ g rs _ = build∞ g rs

infix 4 _≈ˢ_

data _≈ˢ_ : System∞ → System∞ → Set where
  sb[] : [] ≈ˢ []
  sb∷  : ∀ {r L M S T} → L ~ᴸ M → S ≈ˢ T → ((r , L) ∷ S) ≈ˢ ((r , M) ∷ T)

≈ˢ-refl : ∀ (S : System∞) → S ≈ˢ S
≈ˢ-refl [] = sb[]
≈ˢ-refl ((_ , L) ∷ S) = sb∷ (~ᴸ-refl L) (≈ˢ-refl S)

≈ˢ-sym : ∀ {S T} → S ≈ˢ T → T ≈ˢ S
≈ˢ-sym sb[] = sb[]
≈ˢ-sym (sb∷ s rest) = sb∷ (~ᴸ-sym s) (≈ˢ-sym rest)

≈ˢ-trans : ∀ {S T U} → S ≈ˢ T → T ≈ˢ U → S ≈ˢ U
≈ˢ-trans sb[] sb[] = sb[]
≈ˢ-trans (sb∷ s1 r1) (sb∷ s2 r2) = sb∷ (~ᴸ-trans s1 s2) (≈ˢ-trans r1 r2)

buildP∞-bisim : ∀ (f h : Role → ∞Local) rs →
  (∀ r → mem r rs ≡ true → f r ~ᴸ h r) →
  buildP∞ f rs ≈ˢ buildP∞ h rs
buildP∞-bisim _ _ [] _ = sb[]
buildP∞-bisim f h (r ∷ rs) hyp =
  sb∷ (hyp r (mem-here r rs))
      (buildP∞-bisim f h rs (λ q mq → hyp q (mem-tail r q rs mq)))

unfold-sys-bisim : ∀ {x g0 rs} (w : WellFormedR (rmuG x g0) rs) →
  sys-of∞ (rmuG x g0) rs w ≈ˢ sys-of∞ (substG x (rmuG x g0) g0) rs (wfR-unfold w)
unfold-sys-bisim {rs = rs} w =
  buildP∞-bisim _ _ rs (λ r _ → eq-obs-~ᴸ (unfold-obs w r))

------------------------------------------------------------------------
-- Lookups, updates, arm selection, and synchronous system steps.
------------------------------------------------------------------------

data Lookup∞ (r : Role) (L : ∞Local) : System∞ → Set where
  here∞  : ∀ {S} → Lookup∞ r L ((r , L) ∷ S)
  later∞ : ∀ {q M S} → ¬ (r ≡ q) → Lookup∞ r L S → Lookup∞ r L ((q , M) ∷ S)

upd-on∞ : {r q : Role} → DecEq (r ≡ q) → (Role → ∞Local) → ∞Local → ∞Local
upd-on∞ (yes′ _) _ L = L
upd-on∞ {q = q} (no′ _) f _ = f q

upd∞ : (Role → ∞Local) → Role → ∞Local → Role → ∞Local
upd∞ f r L q = upd-on∞ {r} {q} (role-eq r q) f L

mutual
  set-on∞ : {r q : Role} → DecEq (r ≡ q) → ∞Local → ∞Local → System∞ → System∞
  set-on∞ {q = q} (yes′ _) L _ S = (q , L) ∷ S
  set-on∞ {r = r} {q = q} (no′ _) L M S = (q , M) ∷ set∞ r L S

  set∞ : Role → ∞Local → System∞ → System∞
  set∞ _ _ [] = []
  set∞ r L ((q , M) ∷ S) = set-on∞ {r} {q} (role-eq r q) L M S

set∞-bisim : ∀ r {L M S T} → L ~ᴸ M → S ≈ˢ T → set∞ r L S ≈ˢ set∞ r M T
set∞-bisim _ _ sb[] = sb[]
set∞-bisim r simL (sb∷ {r = q} simH simT) with role-eq r q
... | yes′ _ = sb∷ simL simT
... | no′ _ = sb∷ simH (set∞-bisim r simL simT)

lookup∞-bisim : ∀ {r L S T} → Lookup∞ r L S → S ≈ˢ T →
  Σ ∞Local (λ M → Lookup∞ r M T × (L ~ᴸ M))
lookup∞-bisim here∞ (sb∷ sim _) = _ , here∞ , sim
lookup∞-bisim (later∞ ¬rq lk) (sb∷ _ rest) =
  let M , lk′ , sim = lookup∞-bisim lk rest
  in M , later∞ ¬rq lk′ , sim

mem-head-apart∞ : ∀ r q rs → mem r (q ∷ rs) ≡ false → ¬ (r ≡ q)
mem-head-apart∞ r q _ eq with role-eq r q
... | yes′ _ = ⊥-elim (true≢false eq)
... | no′ ¬rq = ¬rq

mem-tail-false∞ : ∀ r q rs → mem r (q ∷ rs) ≡ false → mem r rs ≡ false
mem-tail-false∞ r q _ eq with role-eq r q
... | yes′ _ = ⊥-elim (true≢false eq)
... | no′ _ = eq

upd∞-miss : ∀ f r L q → ¬ (r ≡ q) → upd∞ f r L q ≡ f q
upd∞-miss _ r _ q ¬eq with role-eq r q
... | yes′ eq = ⊥-elim (¬eq eq)
... | no′ _ = refl

buildP∞-upd-miss : ∀ f r L rs → mem r rs ≡ false →
  buildP∞ (upd∞ f r L) rs ≡ buildP∞ f rs
buildP∞-upd-miss _ _ _ [] _ = refl
buildP∞-upd-miss f r L (q ∷ rs) memf =
  trans (cong (λ L′ → (q , L′) ∷ buildP∞ (upd∞ f r L) rs)
          (upd∞-miss f r L q (mem-head-apart∞ r q rs memf)))
        (cong (λ S → (q , f q) ∷ S)
          (buildP∞-upd-miss f r L rs (mem-tail-false∞ r q rs memf)))

set∞-hit : ∀ f r L rs → distinct? rs ≡ true → Has r rs →
  set∞ r L (buildP∞ f rs) ≡ buildP∞ (upd∞ f r L) rs
set∞-hit _ _ _ [] _ ()
set∞-hit f r L (s ∷ rs) dst h with role-eq r s
set∞-hit f r L (s ∷ rs) dst hhere | yes′ _ =
  cong (λ S → (s , L) ∷ S)
    (sym (buildP∞-upd-miss f r L rs
      (not-true (mem s rs) (left (not (mem s rs)) (distinct? rs) dst))))
set∞-hit _ _ _ (_ ∷ _) _ (hlater ¬rs _) | yes′ eq = ⊥-elim (¬rs eq)
set∞-hit _ _ _ (_ ∷ _) _ hhere | no′ ¬rs = ⊥-elim (¬rs refl)
set∞-hit f r L (s ∷ rs) dst (hlater _ h) | no′ _ =
  cong (λ S → (s , f s) ∷ S)
    (set∞-hit f r L rs (right (not (mem s rs)) (distinct? rs) dst) h)

set∞-two : ∀ f a b La Lb rs → distinct? rs ≡ true → Has a rs → Has b rs →
  set∞ a La (set∞ b Lb (buildP∞ f rs)) ≡ buildP∞ (upd∞ (upd∞ f b Lb) a La) rs
set∞-two f a b La Lb rs dst ha hb =
  trans (cong (set∞ a La) (set∞-hit f b Lb rs dst hb))
        (set∞-hit (upd∞ f b Lb) a La rs dst ha)

upd∞-both-hit : ∀ f c L d M → upd∞ (upd∞ f d M) c L c ≡ L
upd∞-both-hit _ c _ _ _ with role-eq c c
... | yes′ _ = refl
... | no′ ¬cc = ⊥-elim (¬cc refl)

upd∞-both-mid : ∀ f c L d M → ¬ (c ≡ d) → upd∞ (upd∞ f d M) c L d ≡ M
upd∞-both-mid _ c _ d _ ¬cd with role-eq c d
... | yes′ eq = ⊥-elim (¬cd eq)
... | no′ _ with role-eq d d
...   | yes′ _ = refl
...   | no′ ¬dd = ⊥-elim (¬dd refl)

upd∞-both-miss : ∀ f c L d M r → ¬ (c ≡ r) → ¬ (d ≡ r) →
  upd∞ (upd∞ f d M) c L r ≡ f r
upd∞-both-miss f c L d M r ¬cr ¬dr =
  trans (upd∞-miss (upd∞ f d M) c L r ¬cr) (upd∞-miss f d M r ¬dr)

set∞-two-bisim : ∀ (f h : Role → ∞Local) c d Lc Ld rs →
  ¬ (c ≡ d) → distinct? rs ≡ true → Has c rs → Has d rs →
  Lc ~ᴸ h c → Ld ~ᴸ h d →
  (∀ r → ¬ (r ≡ c) → ¬ (r ≡ d) → f r ~ᴸ h r) →
  set∞ c Lc (set∞ d Ld (buildP∞ f rs)) ≈ˢ buildP∞ h rs
set∞-two-bisim f h c d Lc Ld rs ¬cd dst hc hd simC simD simOther
  rewrite set∞-two f c d Lc Ld rs dst hc hd =
  buildP∞-bisim (upd∞ (upd∞ f d Ld) c Lc) h rs pt
  where
  pt : ∀ r → mem r rs ≡ true → upd∞ (upd∞ f d Ld) c Lc r ~ᴸ h r
  pt r _ = go (role-eq c r) (role-eq d r)
    where
    go : DecEq (c ≡ r) → DecEq (d ≡ r) → upd∞ (upd∞ f d Ld) c Lc r ~ᴸ h r
    go (yes′ refl) _ rewrite upd∞-both-hit f c Lc d Ld = simC
    go (no′ ¬cr) (yes′ refl) rewrite upd∞-both-mid f c Lc d Ld ¬cr = simD
    go (no′ ¬cr) (no′ ¬dr) rewrite upd∞-both-miss f c Lc d Ld r ¬cr ¬dr =
      simOther r (≢-sym ¬cr) (≢-sym ¬dr)

mem-lookup∞ : ∀ f r rs → mem r rs ≡ true → Lookup∞ r (f r) (buildP∞ f rs)
mem-lookup∞ _ _ [] ()
mem-lookup∞ f r (s ∷ rs) eq with role-eq r s
... | yes′ refl = here∞
... | no′ ¬eq = later∞ ¬eq (mem-lookup∞ f r rs eq)

cons-inj∞ : ∀ {r s : Role} {L M : ∞Local} {S T : System∞} →
  (r , L) ∷ S ≡ (s , M) ∷ T → r ≡ s × L ≡ M × S ≡ T
cons-inj∞ refl = refl , refl , refl

nil-cons∞ : ∀ {x : Role × ∞Local} {xs} → x ∷ xs ≡ [] → ⊥
nil-cons∞ ()

lookup∞-place : ∀ {f r L rs} → Lookup∞ r L (buildP∞ f rs) → f r ≡ L
lookup∞-place {f} {rs = rs} lk = lp lk f rs refl
  where
  lp : ∀ {r L S} → Lookup∞ r L S → (f : Role → ∞Local) → (rs : List Role) →
    S ≡ buildP∞ f rs → f r ≡ L
  lp here∞ _ [] eq = ⊥-elim (nil-cons∞ eq)
  lp (later∞ _ _) _ [] eq = ⊥-elim (nil-cons∞ eq)
  lp here∞ f (_ ∷ _) eq =
    let rq , LM , _ = cons-inj∞ eq in trans (cong f rq) (sym LM)
  lp (later∞ _ lk′) f (_ ∷ rs′) eq =
    let _ , _ , tail = cons-inj∞ eq in lp lk′ f rs′ tail

lookup∞-has : ∀ {f r L rs} → Lookup∞ r L (buildP∞ f rs) → Has r rs
lookup∞-has {f} {rs = rs} lk = lh f lk rs refl
  where
  lh : (f : Role → ∞Local) → ∀ {r L S} → Lookup∞ r L S → (rs : List Role) →
    S ≡ buildP∞ f rs → Has r rs
  lh _ here∞ [] eq = ⊥-elim (nil-cons∞ eq)
  lh _ (later∞ _ _) [] eq = ⊥-elim (nil-cons∞ eq)
  lh _ here∞ (s ∷ _) eq =
    let rq , _ , _ = cons-inj∞ eq in subst (λ z → Has z (s ∷ _)) (sym rq) hhere
  lh f (later∞ ¬eq lk′) (_ ∷ rs′) eq =
    let qs , _ , tail = cons-inj∞ eq
    in hlater (λ e → ¬eq (trans e (sym qs))) (lh f lk′ rs′ tail)

data ArmL∞ (ℓ : String) : ArmsL∞ → ∞Local → Set where
  at∞   : ∀ {as L rest} →
          aheadL as ≡ al-cons ℓ L rest →
          ArmL∞ ℓ as L
  skip∞ : ∀ {as k L rest M} →
          aheadL as ≡ al-cons k L rest →
          ¬ (k ≡ ℓ) →
          ArmL∞ ℓ rest M →
          ArmL∞ ℓ as M

armL∞-det : ∀ {ℓ as M₁ M₂} → ArmL∞ ℓ as M₁ → ArmL∞ ℓ as M₂ → M₁ ≡ M₂
armL∞-det (at∞ eq1) (at∞ eq2) = proj₁ (proj₂ (al-cons-inj (trans (sym eq1) eq2)))
armL∞-det (at∞ eq1) (skip∞ eq2 ¬k _) =
  ⊥-elim (¬k (sym (proj₁ (al-cons-inj (trans (sym eq1) eq2)))))
armL∞-det (skip∞ eq1 ¬k _) (at∞ eq2) =
  ⊥-elim (¬k (proj₁ (al-cons-inj (trans (sym eq1) eq2))))
armL∞-det (skip∞ eq1 _ r1) (skip∞ eq2 _ r2) =
  armL∞-det (subst (λ a → ArmL∞ _ a _) (proj₂ (proj₂ (al-cons-inj (trans (sym eq1) eq2)))) r1) r2

armL∞-bisim : ∀ {ℓ as bs M} → ArmL∞ ℓ as M → as ~ᴬ bs →
  Σ ∞Local (λ N → ArmL∞ ℓ bs N × (M ~ᴸ N))
armL∞-bisim {bs = bs} (at∞ eq) sim with inv-~al-cons (subst (_~ᴬStep aheadL bs) eq (aobs~ sim))
... | N , _ , eqB , simM , _ = N , at∞ eqB , simM
armL∞-bisim {bs = bs} (skip∞ eq ¬k rest) sim
  with inv-~al-cons (subst (_~ᴬStep aheadL bs) eq (aobs~ sim))
... | _ , restB , eqB , _ , simR =
  let N , armB , simM = armL∞-bisim rest simR
  in N , skip∞ eqB ¬k armB , simM

data Rest∞ (p : Role) (ℓ : String) : System∞ → System∞ → Set where
  rz∞     : Rest∞ p ℓ [] []
  r-cons∞ : ∀ {r L as M S S′} →
            ¬ (r ≡ p) →
            obsL L ≡ l-bra p as →
            ArmL∞ ℓ as M →
            Rest∞ p ℓ S S′ →
            Rest∞ p ℓ ((r , L) ∷ S) ((r , M) ∷ S′)

data Ready∞ (p : Role) (ℓ : String) : System∞ → System∞ → Set where
  r-here∞  : ∀ {L as M S S′} →
             obsL L ≡ l-sel as →
             ArmL∞ ℓ as M →
             Rest∞ p ℓ S S′ →
             Ready∞ p ℓ ((p , L) ∷ S) ((p , M) ∷ S′)
  r-later∞ : ∀ {r L as M S S′} →
             ¬ (r ≡ p) →
             obsL L ≡ l-bra p as →
             ArmL∞ ℓ as M →
             Ready∞ p ℓ S S′ →
             Ready∞ p ℓ ((r , L) ∷ S) ((r , M) ∷ S′)

l-bra-inj : ∀ {p as q bs} →
  l-bra {∞Local} {ArmsL∞} p as ≡ l-bra q bs → p ≡ q × as ≡ bs
l-bra-inj refl = refl , refl

rest∞-det-eq : ∀ {p ℓ S T S₁ S₂} → S ≡ T → Rest∞ p ℓ S S₁ → Rest∞ p ℓ T S₂ → S₁ ≡ S₂
rest∞-det-eq _ rz∞ rz∞ = refl
rest∞-det-eq eq rz∞ (r-cons∞ _ _ _ _) = ⊥-elim (nil-cons∞ (sym eq))
rest∞-det-eq eq (r-cons∞ _ _ _ _) rz∞ = ⊥-elim (nil-cons∞ eq)
rest∞-det-eq eq (r-cons∞ _ o1 a1 r1) (r-cons∞ _ o2 a2 r2) =
  let req , Leq , Seq = cons-inj∞ eq
      o1′ = trans (sym (cong obsL Leq)) o1
      aeq = proj₂ (l-bra-inj (trans (sym o1′) o2))
      meq = armL∞-det (subst (λ x → ArmL∞ _ x _) aeq a1) a2
  in cong₂ _∷_ (cong₂ _,_ req meq) (rest∞-det-eq Seq r1 r2)

ready∞-det-eq : ∀ {p ℓ S T S₁ S₂} → S ≡ T → Ready∞ p ℓ S S₁ → Ready∞ p ℓ T S₂ → S₁ ≡ S₂
ready∞-det-eq eq (r-here∞ o1 a1 r1) (r-here∞ o2 a2 r2) =
  let req , Leq , Seq = cons-inj∞ eq
      o1′ = trans (sym (cong obsL Leq)) o1
      aeq = l-sel-inj (trans (sym o1′) o2)
      meq = armL∞-det (subst (λ x → ArmL∞ _ x _) aeq a1) a2
  in cong₂ _∷_ (cong₂ _,_ req meq) (rest∞-det-eq Seq r1 r2)
ready∞-det-eq eq (r-here∞ _ _ _) (r-later∞ ¬rp _ _ _) =
  ⊥-elim (¬rp (sym (proj₁ (cons-inj∞ eq))))
ready∞-det-eq eq (r-later∞ ¬rp _ _ _) (r-here∞ _ _ _) =
  ⊥-elim (¬rp (proj₁ (cons-inj∞ eq)))
ready∞-det-eq eq (r-later∞ _ o1 a1 r1) (r-later∞ _ o2 a2 r2) =
  let req , Leq , Seq = cons-inj∞ eq
      o1′ = trans (sym (cong obsL Leq)) o1
      aeq = proj₂ (l-bra-inj (trans (sym o1′) o2))
      meq = armL∞-det (subst (λ x → ArmL∞ _ x _) aeq a1) a2
  in cong₂ _∷_ (cong₂ _,_ req meq) (ready∞-det-eq Seq r1 r2)

ready∞-det : ∀ {p ℓ S S₁ S₂} → Ready∞ p ℓ S S₁ → Ready∞ p ℓ S S₂ → S₁ ≡ S₂
ready∞-det = ready∞-det-eq refl

rest∞-bisim : ∀ {p ℓ S S′ T} → Rest∞ p ℓ S S′ → S ≈ˢ T →
  Σ System∞ (λ T′ → Rest∞ p ℓ T T′ × (S′ ≈ˢ T′))
rest∞-bisim rz∞ sb[] = [] , rz∞ , sb[]
rest∞-bisim (r-cons∞ ¬rp oeq arm rest) (sb∷ {M = K} simL simS)
  with inv-~l-bra (subst (_~ᴸStep obsL K) oeq (obs~ simL))
... | bs , oeqB , simA =
  let N , armB , simM = armL∞-bisim arm simA
      T′ , restB , simT = rest∞-bisim rest simS
  in ((_ , N) ∷ T′) , r-cons∞ ¬rp oeqB armB restB , sb∷ simM simT

ready∞-bisim : ∀ {p ℓ S S′ T} → Ready∞ p ℓ S S′ → S ≈ˢ T →
  Σ System∞ (λ T′ → Ready∞ p ℓ T T′ × (S′ ≈ˢ T′))
ready∞-bisim (r-here∞ oeq arm rest) (sb∷ {M = K} simL simS)
  with inv-~l-sel (subst (_~ᴸStep obsL K) oeq (obs~ simL))
... | bs , oeqB , simA =
  let N , armB , simM = armL∞-bisim arm simA
      T′ , restB , simT = rest∞-bisim rest simS
  in ((_ , N) ∷ T′) , r-here∞ oeqB armB restB , sb∷ simM simT
ready∞-bisim (r-later∞ ¬rp oeq arm rd) (sb∷ {M = K} simL simS)
  with inv-~l-bra (subst (_~ᴸStep obsL K) oeq (obs~ simL))
... | bs , oeqB , simA =
  let N , armB , simM = armL∞-bisim arm simA
      T′ , rdB , simT = ready∞-bisim rd simS
  in ((_ , N) ∷ T′) , r-later∞ ¬rp oeqB armB rdB , sb∷ simM simT

infix 3 _─[_]→ˢ∞_

data _─[_]→ˢ∞_ : System∞ → Ev → System∞ → Set where
  s-msg∞ : ∀ {a b ℓ A La La′ Lb Lb′ S} →
    ¬ (a ≡ b) →
    Lookup∞ a La S →
    obsL La ≡ l-send b ℓ A La′ →
    Lookup∞ b Lb S →
    obsL Lb ≡ l-recv a ℓ A Lb′ →
    S ─[ msg a b ℓ A ]→ˢ∞ set∞ a La′ (set∞ b Lb′ S)
  s-pick∞ : ∀ {p ℓ S S′} →
    Ready∞ p ℓ S S′ →
    S ─[ pick p ℓ ]→ˢ∞ S′

data Reachˢ∞ : System∞ → System∞ → Set where
  rnil∞  : ∀ {S} → Reachˢ∞ S S
  rstep∞ : ∀ {S T U e} → S ─[ e ]→ˢ∞ T → Reachˢ∞ T U → Reachˢ∞ S U

data AllEnd∞ : System∞ → Set where
  ae[]∞ : AllEnd∞ []
  ae∷∞  : ∀ {r L S} → obsL L ≡ l-end → AllEnd∞ S → AllEnd∞ ((r , L) ∷ S)

ends-of∞ : ∀ rs → AllEnd∞ (build∞ rendG rs)
ends-of∞ [] = ae[]∞
ends-of∞ (_ ∷ rs) = ae∷∞ refl (ends-of∞ rs)

allEnd∞-bisim : ∀ {S T} → AllEnd∞ S → S ≈ˢ T → AllEnd∞ T
allEnd∞-bisim ae[]∞ sb[] = ae[]∞
allEnd∞-bisim (ae∷∞ eq rest) (sb∷ {M = M} simL simS) =
  ae∷∞ (inv-~l-end (subst (_~ᴸStep obsL M) eq (obs~ simL)))
       (allEnd∞-bisim rest simS)

step∞-bisim : ∀ {S S′ T e} → S ─[ e ]→ˢ∞ S′ → S ≈ˢ T →
  Σ System∞ (λ T′ → (T ─[ e ]→ˢ∞ T′) × (S′ ≈ˢ T′))
step∞-bisim {T = T} (s-msg∞ {a} {b} ¬ab lka oa lkb ob) sim =
  let Ma , lkaT , simA = lookup∞-bisim lka sim
      Ma′ , oaT , simA′ = inv-~l-send (subst (_~ᴸStep obsL Ma) oa (obs~ simA))
      Mb , lkbT , simB = lookup∞-bisim lkb sim
      Mb′ , obT , simB′ = inv-~l-recv (subst (_~ᴸStep obsL Mb) ob (obs~ simB))
  in set∞ a Ma′ (set∞ b Mb′ T) ,
     s-msg∞ ¬ab lkaT oaT lkbT obT ,
     set∞-bisim a simA′ (set∞-bisim b simB′ sim)
step∞-bisim (s-pick∞ rd) sim =
  let T′ , rdT , sim′ = ready∞-bisim rd sim
  in T′ , s-pick∞ rdT , sim′

allEnd∞-no-lookup-send : ∀ {a b ℓ A La La′ S} →
  AllEnd∞ S → Lookup∞ a La S → obsL La ≡ l-send b ℓ A La′ → ⊥
allEnd∞-no-lookup-send (ae∷∞ eq _) here∞ oa with trans (sym eq) oa
... | ()
allEnd∞-no-lookup-send (ae∷∞ _ rest) (later∞ _ lk) oa =
  allEnd∞-no-lookup-send rest lk oa

allEnd∞-no-ready : ∀ {p ℓ S S′} → AllEnd∞ S → Ready∞ p ℓ S S′ → ⊥
allEnd∞-no-ready (ae∷∞ eq _) (r-here∞ oeq _ _) with trans (sym eq) oeq
... | ()
allEnd∞-no-ready (ae∷∞ eq _) (r-later∞ _ oeq _ _) with trans (sym eq) oeq
... | ()

allEnd∞-no-step : ∀ {S S′ e} → AllEnd∞ S → ¬ (S ─[ e ]→ˢ∞ S′)
allEnd∞-no-step ae (s-msg∞ _ lka oa _ _) = allEnd∞-no-lookup-send ae lka oa
allEnd∞-no-step ae (s-pick∞ rd) = allEnd∞-no-ready ae rd

------------------------------------------------------------------------
-- Choice arm witnesses between `ArmR` and `ArmL∞`.
------------------------------------------------------------------------

arm-witness∞ : ∀ {ℓ bs g r as} → ArmR ℓ bs g → localsR bs r ≡ just as →
  ArmL∞ ℓ (denoteArmsL as) (place∞ g r)
arm-witness∞ {bs = (._ , g) ∷ bs} {r = r} hereR eq
  with localR g r | localsR bs r
arm-witness∞ hereR () | nothing | _
arm-witness∞ hereR () | just _ | nothing
arm-witness∞ hereR refl | just _ | just _ = at∞ refl
arm-witness∞ {bs = (_ , h) ∷ bs} {r = r} (thereR ¬k arm) eq
  with localR h r | localsR bs r in lks
arm-witness∞ (thereR _ _) () | nothing | _
arm-witness∞ (thereR _ _) () | just _ | nothing
arm-witness∞ (thereR ¬k arm) refl | just _ | just _ =
  skip∞ refl ¬k (arm-witness∞ arm lks)

from-armL∞ : ∀ {ℓ bs r as M} → localsR bs r ≡ just as →
  ArmL∞ ℓ (denoteArmsL as) M →
  Σ RGType (λ g → ArmR ℓ bs g × (place∞ g r ≡ M))
from-armL∞ {bs = []} refl (at∞ ())
from-armL∞ {bs = []} refl (skip∞ () _ _)
from-armL∞ {bs = (_ , h) ∷ bs} {r = r} eq aw
  with localR h r in lh | localsR bs r in lks
from-armL∞ {bs = (_ , _) ∷ _} () _ | nothing | _
from-armL∞ {bs = (_ , _) ∷ _} () _ | just _ | nothing
from-armL∞ {bs = (k , h) ∷ _} {r = r} refl (at∞ eqA) | just L | just _ =
  let keq , Leq , _ = al-cons-inj eqA
  in h , subst (λ z → ArmR z _ h) keq hereR ,
     trans (cong denoteL (placeR-of {h} {r} {L} lh)) Leq
from-armL∞ {bs = (_ , _) ∷ bs} refl (skip∞ eqA ¬k rest) | just _ | just as′ =
  let keq , _ , req = al-cons-inj eqA
      g , arm , peq = from-armL∞ lks (subst (λ a → ArmL∞ _ a _) (sym req) rest)
  in g , thereR (λ e → ¬k (trans (sym keq) e)) arm , peq

mem-false-tail∞ : ∀ {q r rs} → mem q (r ∷ rs) ≡ false → mem q rs ≡ false
mem-false-tail∞ {q} {r} eq with role-eq q r
... | yes′ _ = ⊥-elim (true≢false eq)
... | no′ _ = eq

mem-clash∞ : ∀ {q r rs} → mem q (r ∷ rs) ≡ false → r ≡ q → ⊥
mem-clash∞ {q} {rs = rs} memf refl = true≢false (trans (sym (mem-here q rs)) memf)

mem-skip∞ : ∀ {q r rs} → ¬ (r ≡ q) → mem q (r ∷ rs) ≡ true → mem q rs ≡ true
mem-skip∞ {q} {r} ¬rq eq with role-eq q r
... | yes′ e = ⊥-elim (¬rq (sym e))
... | no′ _ = eq

mk-rest∞ : ∀ {q ℓ bs g} (rs : List Role) → ArmR ℓ bs g →
  mem q rs ≡ false → distinct? rs ≡ true →
  no-selfR? (rchoice q bs) ≡ true → choicesR? (rchoice q bs) ≡ true →
  Rest∞ q ℓ (build∞ (rchoice q bs) rs) (build∞ g rs)
mk-rest∞ [] _ _ _ _ _ = rz∞
mk-rest∞ {q} {ℓ} {bs} (r ∷ rs) arm memf dst ns ch
  with choice-placeR {q} {bs} r ns ch
... | _ , _ , inj₁ (eq , _) = ⊥-elim (mem-clash∞ {q} {r} {rs} memf eq)
... | as , eql , inj₂ (¬rq , peq) =
  r-cons∞ ¬rq (cong (obsL ∘ denoteL) peq) (arm-witness∞ arm eql)
    (mk-rest∞ rs arm (mem-false-tail∞ {q} {r} {rs} memf)
      (right (not (mem r rs)) (distinct? rs) dst) ns ch)
  where
  _∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
  (f ∘ h) x = f (h x)

mutual
  ready-hit∞ : ∀ {ℓ bs g} (r : Role) (rs : List Role) → ArmR ℓ bs g →
    distinct? (r ∷ rs) ≡ true →
    no-selfR? (rchoice r bs) ≡ true → choicesR? (rchoice r bs) ≡ true →
    Ready∞ r ℓ (build∞ (rchoice r bs) (r ∷ rs)) (build∞ g (r ∷ rs))
  ready-hit∞ {bs = bs} r rs arm dst ns ch with choice-placeR {r} {bs} r ns ch
  ... | _ , _ , inj₂ (¬eq , _) = ⊥-elim (¬eq refl)
  ... | as , eql , inj₁ (_ , peq) =
    r-here∞ (cong (λ K → obsL (denoteL K)) peq) (arm-witness∞ arm eql)
      (mk-rest∞ rs arm
        (not-true (mem r rs) (left (not (mem r rs)) (distinct? rs) dst))
        (right (not (mem r rs)) (distinct? rs) dst) ns ch)

  ready-miss∞ : ∀ {q ℓ bs g} (r : Role) (rs : List Role) → ArmR ℓ bs g →
    ¬ (r ≡ q) → mem q (r ∷ rs) ≡ true → distinct? (r ∷ rs) ≡ true →
    no-selfR? (rchoice q bs) ≡ true → choicesR? (rchoice q bs) ≡ true →
    Ready∞ q ℓ (build∞ (rchoice q bs) (r ∷ rs)) (build∞ g (r ∷ rs))
  ready-miss∞ {q} {bs = bs} r rs arm ¬rq memt dst ns ch
    with choice-placeR {q} {bs} r ns ch
  ... | _ , _ , inj₁ (eqp , _) = ⊥-elim (¬rq eqp)
  ... | as , eql , inj₂ (_ , peq) =
    r-later∞ ¬rq (cong (λ K → obsL (denoteL K)) peq) (arm-witness∞ arm eql)
      (mk-ready∞ rs arm (mem-skip∞ {q} {r} {rs} ¬rq memt)
        (right (not (mem r rs)) (distinct? rs) dst) ns ch)

  mk-ready∞ : ∀ {q ℓ bs g} (rs : List Role) → ArmR ℓ bs g →
    mem q rs ≡ true → distinct? rs ≡ true →
    no-selfR? (rchoice q bs) ≡ true → choicesR? (rchoice q bs) ≡ true →
    Ready∞ q ℓ (build∞ (rchoice q bs) rs) (build∞ g rs)
  mk-ready∞ [] _ () _ _ _
  mk-ready∞ {q} {ℓ} {bs} {g} (r ∷ rs) arm memt dst ns ch = on (role-eq r q)
    where
    on : DecEq (r ≡ q) → Ready∞ q ℓ (build∞ (rchoice q bs) (r ∷ rs)) (build∞ g (r ∷ rs))
    on (yes′ refl) = ready-hit∞ r rs arm dst ns ch
    on (no′ ¬rq) = ready-miss∞ r rs arm ¬rq memt dst ns ch

------------------------------------------------------------------------
-- Forward operational correspondence: `proj-step∞`.
------------------------------------------------------------------------

FiredPack : RGType → RGType → Role → Role → String → Ty → Set
FiredPack g g′ c d k B =
  Σ ∞Local (λ Lc′ → Σ ∞Local (λ Ld′ →
    (obsL (place∞ g c) ≡ l-send d k B Lc′) ×
    (obsL (place∞ g d) ≡ l-recv c k B Ld′) ×
    (Lc′ ~ᴸ place∞ g′ c) ×
    (Ld′ ~ᴸ place∞ g′ d) ×
    (∀ r → ¬ (r ≡ c) → ¬ (r ≡ d) → place∞ g r ~ᴸ place∞ g′ r)))

fired∞ : ∀ {g g′ c d k B rs} → WellFormedR g rs →
  g ─[ msg c d k B ]→ᵍʳ g′ → FiredPack g g′ c d k B
fired∞ {rcomm a b ℓ A g1} {rs = rs} w (g-msg ¬ab) =
  let w1 = wfR-comm-body w
      ns1 = wfR-ns {g1} {rs} w1
      ch1 = wfR-ch {g1} {rs} w1
      ps = placeR-send {a} {b} {ℓ} {A} {g1} ¬ab ns1 ch1
      pr = placeR-recv {a} {b} {ℓ} {A} {g1} ¬ab ns1 ch1
  in place∞ g1 a , place∞ g1 b ,
     cong (λ K → obsL (denoteL K)) ps ,
     cong (λ K → obsL (denoteL K)) pr ,
     ~ᴸ-refl (place∞ g1 a) ,
     ~ᴸ-refl (place∞ g1 b) ,
     (λ r ¬ra ¬rb →
       eq-obs-~ᴸ (cong (λ K → obsL (denoteL K))
         (placeR-skip {a} {b} {ℓ} {A} {g1} {r} ¬ab ¬ra ¬rb)))
fired∞ {rcomm a0 b0 ℓ0 A0 g1} {rcomm .a0 .b0 .ℓ0 .A0 g1′} {c} {d} {k} {B} {rs}
  w (g-under st1 ¬ab0 ¬ca ¬cb ¬da ¬db) =
  let w1 = wfR-comm-body w
      w1′ = wfR-step w1 st1
      ns1 = wfR-ns {g1} {rs} w1
      ch1 = wfR-ch {g1} {rs} w1
      ns1′ = wfR-ns {g1′} {rs} w1′
      ch1′ = wfR-ch {g1′} {rs} w1′
      Lc′ , Ld′ , oc , od , simC , simD , simO = fired∞ w1 st1
      skipC  = placeR-skip {a0} {b0} {ℓ0} {A0} {g1}  {c} ¬ab0 ¬ca ¬cb
      skipC′ = placeR-skip {a0} {b0} {ℓ0} {A0} {g1′} {c} ¬ab0 ¬ca ¬cb
      skipD  = placeR-skip {a0} {b0} {ℓ0} {A0} {g1}  {d} ¬ab0 ¬da ¬db
      skipD′ = placeR-skip {a0} {b0} {ℓ0} {A0} {g1′} {d} ¬ab0 ¬da ¬db
  in Lc′ , Ld′ ,
     trans (cong (λ K → obsL (denoteL K)) skipC) oc ,
     trans (cong (λ K → obsL (denoteL K)) skipD) od ,
     ~ᴸ-trans simC (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym skipC′))) ,
     ~ᴸ-trans simD (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym skipD′))) ,
     other ns1 ch1 ns1′ ch1′ simO
  where
  wrap-send : ∀ {L1 L2} → denoteL L1 ~ᴸ denoteL L2 →
    denoteL (sendL b0 ℓ0 A0 L1) ~ᴸ denoteL (sendL b0 ℓ0 A0 L2)
  obs~ (wrap-send sim) = ~l-send sim

  wrap-recv : ∀ {L1 L2} → denoteL L1 ~ᴸ denoteL L2 →
    denoteL (recvL a0 ℓ0 A0 L1) ~ᴸ denoteL (recvL a0 ℓ0 A0 L2)
  obs~ (wrap-recv sim) = ~l-recv sim

  other : no-selfR? g1 ≡ true → choicesR? g1 ≡ true →
    no-selfR? g1′ ≡ true → choicesR? g1′ ≡ true →
    (∀ r → ¬ (r ≡ c) → ¬ (r ≡ d) → place∞ g1 r ~ᴸ place∞ g1′ r) →
    ∀ r → ¬ (r ≡ c) → ¬ (r ≡ d) →
    place∞ (rcomm a0 b0 ℓ0 A0 g1) r ~ᴸ place∞ (rcomm a0 b0 ℓ0 A0 g1′) r
  other ns1 ch1 ns1′ ch1′ simO r ¬rc ¬rd = go (role-eq r a0) (role-eq r b0)
    where
    go : DecEq (r ≡ a0) → DecEq (r ≡ b0) →
      place∞ (rcomm a0 b0 ℓ0 A0 g1) r ~ᴸ place∞ (rcomm a0 b0 ℓ0 A0 g1′) r
    go (yes′ refl) _ =
      ~ᴸ-trans (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (placeR-send {a0} {b0} {ℓ0} {A0} {g1} ¬ab0 ns1 ch1)))
        (~ᴸ-trans (wrap-send (simO a0 ¬rc ¬rd))
          (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym (placeR-send {a0} {b0} {ℓ0} {A0} {g1′} ¬ab0 ns1′ ch1′)))))
    go (no′ _) (yes′ refl) =
      ~ᴸ-trans (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (placeR-recv {a0} {b0} {ℓ0} {A0} {g1} ¬ab0 ns1 ch1)))
        (~ᴸ-trans (wrap-recv (simO b0 ¬rc ¬rd))
          (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym (placeR-recv {a0} {b0} {ℓ0} {A0} {g1′} ¬ab0 ns1′ ch1′)))))
    go (no′ ¬ra) (no′ ¬rb) =
      ~ᴸ-trans (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (placeR-skip {a0} {b0} {ℓ0} {A0} {g1} {r} ¬ab0 ¬ra ¬rb)))
        (~ᴸ-trans (simO r ¬rc ¬rd)
          (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym (placeR-skip {a0} {b0} {ℓ0} {A0} {g1′} {r} ¬ab0 ¬ra ¬rb)))))
fired∞ w (g-mu st1) =
  let Lc′ , Ld′ , oc , od , simC , simD , simO = fired∞ (wfR-unfold w) st1
  in Lc′ , Ld′ ,
     trans (unfold-obs w _) oc ,
     trans (unfold-obs w _) od ,
     simC , simD ,
     (λ r ¬rc ¬rd → ~ᴸ-trans (eq-obs-~ᴸ (unfold-obs w r)) (simO r ¬rc ¬rd))

proj-step∞ : ∀ {g g′ e rs} (w : WellFormedR g rs) → g ─[ e ]→ᵍʳ g′ →
  Σ (WellFormedR g′ rs) (λ w′ →
    Σ System∞ (λ S′ → (sys-of∞ g rs w ─[ e ]→ˢ∞ S′) × (S′ ≈ˢ sys-of∞ g′ rs w′)))
proj-step∞ {g} {g′} {msg c d k B} {rs} w st =
  let mc , md = fired-covR st w
      Lc′ , Ld′ , oc , od , simC , simD , simO = fired∞ w st
      w′ = wfR-step w st
      lka = mem-lookup∞ (place∞ g) c rs mc
      lkb = mem-lookup∞ (place∞ g) d rs md
  in w′ ,
     set∞ c Lc′ (set∞ d Ld′ (build∞ g rs)) ,
     s-msg∞ (apartR st) lka oc lkb od ,
     set∞-two-bisim (place∞ g) (place∞ g′) c d Lc′ Ld′ rs
       (apartR st) (wfR-dist {g} {rs} w) (mem-has c rs mc) (mem-has d rs md)
       simC simD simO
proj-step∞ {rchoice q bs} {g′} {pick .q ℓ} {rs} w (g-pick arm) =
  let w′ = wfR-step w (g-pick arm)
      rd = mk-ready∞ rs arm
             (covR-chooser {q} {bs} {rs} (wfR-cov {rchoice q bs} {rs} w))
             (wfR-dist {rchoice q bs} {rs} w)
             (wfR-ns {rchoice q bs} {rs} w)
             (wfR-ch {rchoice q bs} {rs} w)
  in w′ , build∞ g′ rs , s-pick∞ rd , ≈ˢ-refl (build∞ g′ rs)
proj-step∞ {rmuG x g0} {g′} {pick p ℓ} {rs} w (g-mu st1) =
  let w′ , S1′ , stS1 , sim1 = proj-step∞ (wfR-unfold w) st1
      S′ , stS , simBack = step∞-bisim stS1 (≈ˢ-sym (unfold-sys-bisim w))
  in w′ , S′ , stS , ≈ˢ-trans (≈ˢ-sym simBack) sim1

------------------------------------------------------------------------
-- Reverse operational correspondence: `proj-unstep∞`.
------------------------------------------------------------------------

data IsBuild∞ (g : RGType) : List Role → System∞ → Set where
  ib[]∞ : IsBuild∞ g [] []
  ib∷∞  : ∀ {r L rs S} → place∞ g r ≡ L → IsBuild∞ g rs S →
          IsBuild∞ g (r ∷ rs) ((r , L) ∷ S)

is-build∞ : ∀ g rs → IsBuild∞ g rs (build∞ g rs)
is-build∞ _ [] = ib[]∞
is-build∞ g (_ ∷ rs) = ib∷∞ refl (is-build∞ g rs)

find-ready∞ : ∀ {g p ℓ rs S S′} → Ready∞ p ℓ S S′ → IsBuild∞ g rs S →
  Σ ArmsL∞ (λ as → Σ ∞Local (λ M → obsL (place∞ g p) ≡ l-sel as × ArmL∞ ℓ as M))
find-ready∞ (r-here∞ oeq aw _) (ib∷∞ peq _) =
  _ , _ , trans (cong obsL peq) oeq , aw
find-ready∞ (r-later∞ _ _ _ rd) (ib∷∞ _ ib) = find-ready∞ rd ib

data Shape∞ : LStep ∞Local ArmsL∞ → Set where
  is-sel∞ : ∀ {as} → Shape∞ (l-sel as)
  is-bra∞ : ∀ {q as} → Shape∞ (l-bra q as)

mutual
  ready∞-shape : ∀ {p ℓ r L S S′} → Ready∞ p ℓ S S′ → Lookup∞ r L S → Shape∞ (obsL L)
  ready∞-shape (r-here∞ oeq _ _) here∞ rewrite oeq = is-sel∞
  ready∞-shape (r-here∞ _ _ rest) (later∞ _ lk) = rest∞-shape rest lk
  ready∞-shape (r-later∞ _ oeq _ _) here∞ rewrite oeq = is-bra∞
  ready∞-shape (r-later∞ _ _ _ rd) (later∞ _ lk) = ready∞-shape rd lk

  rest∞-shape : ∀ {p ℓ r L S S′} → Rest∞ p ℓ S S′ → Lookup∞ r L S → Shape∞ (obsL L)
  rest∞-shape rz∞ ()
  rest∞-shape (r-cons∞ _ oeq _ _) here∞ rewrite oeq = is-bra∞
  rest∞-shape (r-cons∞ _ _ _ rest) (later∞ _ lk) = rest∞-shape rest lk

ready∞-end : ∀ {p ℓ rs S′} → Ready∞ p ℓ (build∞ rendG rs) S′ → ⊥
ready∞-end {rs = []} ()
ready∞-end {rs = _ ∷ _} (r-here∞ () _ _)
ready∞-end {rs = _ ∷ _} (r-later∞ _ () _ _)

ready∞-comm : ∀ {a b ℓ A g p k rs S′} → WellFormedR (rcomm a b ℓ A g) rs →
  Ready∞ p k (build∞ (rcomm a b ℓ A g) rs) S′ → ⊥
ready∞-comm {a} {b} {ℓ} {A} {g} {rs = rs} w rd =
  let ¬ab , _ = nsR-open {a} {b} {ℓ} {A} {g} (wfR-ns {rcomm a b ℓ A g} {rs} w)
      ma , _ , _ = covR-open {a} {b} {ℓ} {A} {g} {rs} (wfR-cov {rcomm a b ℓ A g} {rs} w)
      w1 = wfR-comm-body w
      ps = placeR-send {a} {b} {ℓ} {A} {g} ¬ab (wfR-ns {g} {rs} w1) (wfR-ch {g} {rs} w1)
      sh = ready∞-shape rd (mem-lookup∞ (place∞ (rcomm a b ℓ A g)) a rs ma)
  in bad (subst Shape∞ (cong (λ K → obsL (denoteL K)) ps) sh)
  where
  bad : ∀ {q ℓ A L} → Shape∞ (l-send q ℓ A L) → ⊥
  bad ()

unstep-choice∞ : ∀ {q bs p ℓ rs S′} (w : WellFormedR (rchoice q bs) rs) →
  Ready∞ p ℓ (build∞ (rchoice q bs) rs) S′ →
  Σ RGType (λ g′ → Σ (WellFormedR g′ rs) (λ w′ →
    (rchoice q bs ─[ pick p ℓ ]→ᵍʳ g′) × (S′ ≈ˢ sys-of∞ g′ rs w′)))
unstep-choice∞ {q} {bs} {p} {ℓ} {rs} {S′} w rd =
  let ns = wfR-ns {rchoice q bs} {rs} w
      ch = wfR-ch {rchoice q bs} {rs} w
      as∞ , M , oeq , aw = find-ready∞ rd (is-build∞ (rchoice q bs) rs)
  in go ns ch as∞ M oeq aw (choice-placeR {q} {bs} p ns ch)
  where
  go : (ns : no-selfR? (rchoice q bs) ≡ true)
       (ch : choicesR? (rchoice q bs) ≡ true)
       (as∞ : ArmsL∞) (M : ∞Local) →
       obsL (place∞ (rchoice q bs) p) ≡ l-sel as∞ →
       ArmL∞ ℓ as∞ M →
       Σ (List (String × RLocal)) (λ as →
         localsR bs p ≡ just as ×
         ((p ≡ q × placeR (rchoice q bs) p ≡ selL as) ⊎
          (¬ (p ≡ q) × placeR (rchoice q bs) p ≡ braL q as))) →
       Σ RGType (λ g′ → Σ (WellFormedR g′ rs) (λ w′ →
         (rchoice q bs ─[ pick p ℓ ]→ᵍʳ g′) × (S′ ≈ˢ sys-of∞ g′ rs w′)))
  go _ _ _ _ oeq _ (_ , _ , inj₂ (_ , peq))
    with trans (sym (cong (λ K → obsL (denoteL K)) peq)) oeq
  ... | ()
  go ns ch as∞ M oeq aw (as , eql , inj₁ (refl , peq)) =
    let aeq = l-sel-inj (trans (sym (cong (λ K → obsL (denoteL K)) peq)) oeq)
        g′ , arm , _ = from-armL∞ eql (subst (λ a → ArmL∞ ℓ a M) (sym aeq) aw)
        w′ = wfR-step w (g-pick arm)
        rdStd = mk-ready∞ rs arm
                  (covR-chooser {p} {bs} {rs} (wfR-cov {rchoice p bs} {rs} w))
                  (wfR-dist {rchoice p bs} {rs} w) ns ch
        seq = ready∞-det rd rdStd
    in g′ , w′ , g-pick arm , subst (λ T → T ≈ˢ build∞ g′ rs) (sym seq) (≈ˢ-refl (build∞ g′ rs))

unstep-pickN : ∀ (n : ℕ) {g p ℓ rs S′} → muDepth g ≤ n →
  (w : WellFormedR g rs) → Ready∞ p ℓ (build∞ g rs) S′ →
  Σ RGType (λ g′ → Σ (WellFormedR g′ rs) (λ w′ →
    (g ─[ pick p ℓ ]→ᵍʳ g′) × (S′ ≈ˢ sys-of∞ g′ rs w′)))
unstep-pickN _ {rendG} _ _ rd = ⊥-elim (ready∞-end rd)
unstep-pickN _ {rvarG x} {rs = rs} _ w _ =
  ⊥-elim (false≢true (wfR-gua {rvarG x} {rs} w))
unstep-pickN _ {rcomm _ _ _ _ _} _ w rd = ⊥-elim (ready∞-comm w rd)
unstep-pickN _ {rchoice _ _} _ w rd = unstep-choice∞ w rd
unstep-pickN zero {rmuG _ _} () _ _
unstep-pickN (suc n) {rmuG x g0} {rs = rs} (s≤s le) w rd =
  let wUnf = wfR-unfold w
      leUnf = subst (_≤ n) (sym (muDepth-unfold (wfR-gua {rmuG x g0} {rs} w))) le
      T′ , rdUnf , simST = ready∞-bisim rd (unfold-sys-bisim w)
      g′ , w′ , st1 , simT = unstep-pickN n leUnf wUnf rdUnf
  in g′ , w′ , g-mu st1 , ≈ˢ-trans simST simT

-- Out-of-order message search bounded by `firstActDepth a g`.
FireOut : RGType → List Role → Role → Role → String → Ty → ∞Local → ∞Local → Set
FireOut g rs a b ℓ A La′ Lb′ =
  Σ RGType (λ g′ → Σ (WellFormedR g′ rs) (λ w′ →
    (g ─[ msg a b ℓ A ]→ᵍʳ g′) ×
    (La′ ~ᴸ place∞ g′ a) ×
    (Lb′ ~ᴸ place∞ g′ b) ×
    (∀ r → ¬ (r ≡ a) → ¬ (r ≡ b) → place∞ g r ~ᴸ place∞ g′ r)))

mu-not-hit-send : ∀ {a x g0 b ℓ A La′} →
  no-selfR? g0 ≡ true →
  obsL (place∞ (rmuG x g0) a) ≡ l-send b ℓ A La′ →
  spineHitsVar a x g0 ≡ false
mu-not-hit-send {a} {x} {g0} ns oa with spineHitsVar a x g0 in sh
... | false = refl
... | true =
  let lv = hits-varL a x g0 ns sh
      pEq : placeR (rmuG x g0) a ≡ make-lmu x (varL x)
      pEq = placeR-of {rmuG x g0} {a} (cong (mapL (make-lmu x)) lv)
  in ⊥-elim (not-send x (trans (sym (cong (λ K → obsL (denoteL K)) pEq)) oa))
  where
  end≢send : ∀ {b ℓ A La′} → l-end {∞Local} {ArmsL∞} ≡ l-send b ℓ A La′ → ⊥
  end≢send ()

  var-self : ∀ z → make-lmu z (varL z) ≡ endL
  var-self z with z ≟ z
  ... | yes _ = refl
  ... | no ¬e = ⊥-elim (¬e refl)

  not-send : ∀ x {b ℓ A La′} →
    obsL (denoteL (make-lmu x (varL x))) ≡ l-send b ℓ A La′ → ⊥
  not-send x eq = end≢send (trans (sym (cong (λ K → obsL (denoteL K)) (var-self x))) eq)

fireR : ∀ (n : ℕ) {g rs a b ℓ A La′ Lb′} →
  firstActDepth a g ≤ n →
  ¬ (a ≡ b) →
  WellFormedR g rs →
  obsL (place∞ g a) ≡ l-send b ℓ A La′ →
  obsL (place∞ g b) ≡ l-recv a ℓ A Lb′ →
  FireOut g rs a b ℓ A La′ Lb′
fireR _ {rendG} _ _ _ () _
fireR _ {rvarG x} {rs} _ _ w _ _ =
  ⊥-elim (false≢true (wfR-gua {rvarG x} {rs} w))
fireR _ {rchoice q bs} {rs} {a} _ _ w oa _
  with choice-placeR {q} {bs} a (wfR-ns {rchoice q bs} {rs} w) (wfR-ch {rchoice q bs} {rs} w)
... | _ , _ , inj₁ (_ , peq) =
  ⊥-elim (sel≢send (trans (sym (cong (λ K → obsL (denoteL K)) peq)) oa))
  where
  sel≢send : ∀ {as b ℓ A La′} → l-sel {∞Local} {ArmsL∞} as ≡ l-send b ℓ A La′ → ⊥
  sel≢send ()
... | _ , _ , inj₂ (_ , peq) =
  ⊥-elim (bra≢send (trans (sym (cong (λ K → obsL (denoteL K)) peq)) oa))
  where
  bra≢send : ∀ {p′ as b ℓ A La′} → l-bra {∞Local} {ArmsL∞} p′ as ≡ l-send b ℓ A La′ → ⊥
  bra≢send ()
fireR zero {rmuG _ _} () _ _ _ _
fireR (suc n) {rmuG x g0} {rs} {a} {b} (s≤s le) ¬ab w oa ob =
  let ns = wfR-ns {rmuG x g0} {rs} w
      sh = mu-not-hit-send {a} {x} {g0} ns oa
      leUnf = subst (_≤ n) (sym (depth-subst a x (rmuG x g0) g0 sh)) le
      oaUnf = trans (sym (unfold-obs w a)) oa
      obUnf = trans (sym (unfold-obs w b)) ob
      g′ , w′ , st1 , simA , simB , simO =
        fireR n leUnf ¬ab (wfR-unfold w) oaUnf obUnf
  in g′ , w′ , g-mu st1 , simA , simB ,
     (λ r ¬ra ¬rb → ~ᴸ-trans (eq-obs-~ᴸ (unfold-obs w r)) (simO r ¬ra ¬rb))
fireR n {rcomm p q ℓ0 A0 g1} {rs} {a} {b} {ℓ} {A} {La′} {Lb′} le ¬ab w oa ob =
  let ¬pq , _ = nsR-open {p} {q} {ℓ0} {A0} {g1} (wfR-ns {rcomm p q ℓ0 A0 g1} {rs} w)
      w1 = wfR-comm-body w
      ns1 = wfR-ns {g1} {rs} w1
      ch1 = wfR-ch {g1} {rs} w1
  in onHead (role-eq a p) (role-eq a q) n le ¬pq w1 ns1 ch1
  where
  wrap-send : ∀ {L1 L2} → denoteL L1 ~ᴸ denoteL L2 →
    denoteL (sendL q ℓ0 A0 L1) ~ᴸ denoteL (sendL q ℓ0 A0 L2)
  obs~ (wrap-send sim) = ~l-send sim

  wrap-recv : ∀ {L1 L2} → denoteL L1 ~ᴸ denoteL L2 →
    denoteL (recvL p ℓ0 A0 L1) ~ᴸ denoteL (recvL p ℓ0 A0 L2)
  obs~ (wrap-recv sim) = ~l-recv sim

  onMatch : q ≡ b → ℓ0 ≡ ℓ → A0 ≡ A → place∞ g1 p ≡ La′ →
    ¬ (p ≡ q) → WellFormedR g1 rs → no-selfR? g1 ≡ true → choicesR? g1 ≡ true →
    obsL (place∞ (rcomm p q ℓ0 A0 g1) b) ≡ l-recv p ℓ A Lb′ →
    FireOut (rcomm p q ℓ0 A0 g1) rs p b ℓ A La′ Lb′
  onMatch refl refl refl eqLa ¬pq w1 ns1 ch1 ob′ =
    let pr = placeR-recv {p} {q} {ℓ0} {A0} {g1} ¬pq ns1 ch1
        _ , _ , _ , eqLb = l-recv-inj (trans (sym (cong (λ K → obsL (denoteL K)) pr)) ob′)
    in g1 , w1 , g-msg ¬pq ,
       eq-obs-~ᴸ (cong obsL (sym eqLa)) ,
       eq-obs-~ᴸ (cong obsL (sym eqLb)) ,
       (λ r ¬rp ¬rq → eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (placeR-skip {p} {b} {ℓ} {A} {g1} {r} ¬pq ¬rp ¬rq)))

  stepUnder : (m : ℕ) → firstActDepth a g1 ≤ m →
    ¬ (p ≡ q) → ¬ (a ≡ p) → ¬ (a ≡ q) →
    WellFormedR g1 rs → no-selfR? g1 ≡ true → choicesR? g1 ≡ true →
    FireOut (rcomm p q ℓ0 A0 g1) rs a b ℓ A La′ Lb′
  stepUnder m le1 ¬pq ¬ap ¬aq w1 ns1 ch1 =
    let ¬bp : ¬ (b ≡ p)
        ¬bp eqbp =
          send≢recv
            (trans (sym (cong (λ K → obsL (denoteL K)) (placeR-send {p} {q} {ℓ0} {A0} {g1} ¬pq ns1 ch1)))
                   (subst (λ z → obsL (place∞ (rcomm p q ℓ0 A0 g1) z) ≡ l-recv a ℓ A Lb′) eqbp ob))
        ¬bq : ¬ (b ≡ q)
        ¬bq eqbq =
          let pr = placeR-recv {p} {q} {ℓ0} {A0} {g1} ¬pq ns1 ch1
              obq = subst (λ z → obsL (place∞ (rcomm p q ℓ0 A0 g1) z) ≡ l-recv a ℓ A Lb′) eqbq ob
              peq , _ = l-recv-inj (trans (sym (cong (λ K → obsL (denoteL K)) pr)) obq)
          in ¬ap (sym peq)
        oa1 = trans (sym (cong (λ K → obsL (denoteL K)) (placeR-skip {p} {q} {ℓ0} {A0} {g1} {a} ¬pq ¬ap ¬aq))) oa
        ob1 = trans (sym (cong (λ K → obsL (denoteL K)) (placeR-skip {p} {q} {ℓ0} {A0} {g1} {b} ¬pq ¬bp ¬bq))) ob
        g1′ , w1′ , st1 , simA , simB , simO1 = fireR m le1 ¬ab w1 oa1 ob1
        st = g-under st1 ¬pq ¬ap ¬aq ¬bp ¬bq
        w′ = wfR-step w st
        ns1′ = wfR-ns {g1′} {rs} w1′
        ch1′ = wfR-ch {g1′} {rs} w1′
        skipA′ = placeR-skip {p} {q} {ℓ0} {A0} {g1′} {a} ¬pq ¬ap ¬aq
        skipB′ = placeR-skip {p} {q} {ℓ0} {A0} {g1′} {b} ¬pq ¬bp ¬bq
    in rcomm p q ℓ0 A0 g1′ , w′ , st ,
       ~ᴸ-trans simA (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym skipA′))) ,
       ~ᴸ-trans simB (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym skipB′))) ,
       other {g1′} ns1 ch1 ns1′ ch1′ simO1
    where
    send≢recv : ∀ {q′ ℓ1 A1 L1 a′ ℓ2 A2 L2} →
      l-send {∞Local} {ArmsL∞} q′ ℓ1 A1 L1 ≡ l-recv a′ ℓ2 A2 L2 → ⊥
    send≢recv ()

    other : ∀ {g1′} →
      no-selfR? g1 ≡ true → choicesR? g1 ≡ true →
      no-selfR? g1′ ≡ true → choicesR? g1′ ≡ true →
      (∀ r → ¬ (r ≡ a) → ¬ (r ≡ b) → place∞ g1 r ~ᴸ place∞ g1′ r) →
      ∀ r → ¬ (r ≡ a) → ¬ (r ≡ b) →
      place∞ (rcomm p q ℓ0 A0 g1) r ~ᴸ place∞ (rcomm p q ℓ0 A0 g1′) r
    other {g1′} ns1 ch1 ns1′ ch1′ simO r ¬ra ¬rb = go (role-eq r p) (role-eq r q)
      where
      go : DecEq (r ≡ p) → DecEq (r ≡ q) →
        place∞ (rcomm p q ℓ0 A0 g1) r ~ᴸ place∞ (rcomm p q ℓ0 A0 g1′) r
      go (yes′ refl) _ =
        ~ᴸ-trans (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (placeR-send {p} {q} {ℓ0} {A0} {g1} ¬pq ns1 ch1)))
          (~ᴸ-trans (wrap-send (simO p ¬ra ¬rb))
            (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym (placeR-send {p} {q} {ℓ0} {A0} {g1′} ¬pq ns1′ ch1′)))))
      go (no′ _) (yes′ refl) =
        ~ᴸ-trans (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (placeR-recv {p} {q} {ℓ0} {A0} {g1} ¬pq ns1 ch1)))
          (~ᴸ-trans (wrap-recv (simO q ¬ra ¬rb))
            (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym (placeR-recv {p} {q} {ℓ0} {A0} {g1′} ¬pq ns1′ ch1′)))))
      go (no′ ¬rp) (no′ ¬rq) =
        ~ᴸ-trans (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (placeR-skip {p} {q} {ℓ0} {A0} {g1} {r} ¬pq ¬rp ¬rq)))
          (~ᴸ-trans (simO r ¬ra ¬rb)
            (eq-obs-~ᴸ (cong (λ K → obsL (denoteL K)) (sym (placeR-skip {p} {q} {ℓ0} {A0} {g1′} {r} ¬pq ¬rp ¬rq)))))

  recv≢send : ∀ {p′ ℓ1 A1 L1 q′ ℓ2 A2 L2} →
    l-recv {∞Local} {ArmsL∞} p′ ℓ1 A1 L1 ≡ l-send q′ ℓ2 A2 L2 → ⊥
  recv≢send ()

  onHead : (dap : DecEq (a ≡ p)) (daq : DecEq (a ≡ q)) (m : ℕ) →
    (if ok dap ∨ ok daq then zero else suc (firstActDepth a g1)) ≤ m →
    ¬ (p ≡ q) → WellFormedR g1 rs → no-selfR? g1 ≡ true → choicesR? g1 ≡ true →
    FireOut (rcomm p q ℓ0 A0 g1) rs a b ℓ A La′ Lb′
  onHead (yes′ refl) _ _ _ ¬pq w1 ns1 ch1 =
    let ps = placeR-send {a} {q} {ℓ0} {A0} {g1} ¬pq ns1 ch1
        qeq , ℓeq , Aeq , eqLa = l-send-inj (trans (sym (cong (λ K → obsL (denoteL K)) ps)) oa)
    in onMatch qeq ℓeq Aeq eqLa ¬pq w1 ns1 ch1 ob
  onHead (no′ _) (yes′ refl) _ _ ¬pq _ ns1 ch1 =
    ⊥-elim (recv≢send (trans (sym (cong (λ K → obsL (denoteL K)) (placeR-recv {p} {a} {ℓ0} {A0} {g1} ¬pq ns1 ch1))) oa))
  onHead (no′ _) (no′ _) zero () _ _ _ _
  onHead (no′ ¬ap) (no′ ¬aq) (suc m) (s≤s le1) ¬pq w1 ns1 ch1 =
    stepUnder m le1 ¬pq ¬ap ¬aq w1 ns1 ch1

proj-unstep∞ : ∀ {g e rs S′} (w : WellFormedR g rs) →
  sys-of∞ g rs w ─[ e ]→ˢ∞ S′ →
  Σ RGType (λ g′ → Σ (WellFormedR g′ rs) (λ w′ →
    (g ─[ e ]→ᵍʳ g′) × (S′ ≈ˢ sys-of∞ g′ rs w′)))
proj-unstep∞ {g} {msg a b ℓ A} {rs} w
  (s-msg∞ {La′ = La′} {Lb′ = Lb′} ¬ab lka oa lkb ob) =
  let eqA = lookup∞-place lka
      eqB = lookup∞-place lkb
      ha  = lookup∞-has lka
      hb  = lookup∞-has lkb
      oa′ = trans (cong obsL eqA) oa
      ob′ = trans (cong obsL eqB) ob
      g′ , w′ , st , simA , simB , simO =
        fireR (firstActDepth a g) ≤-refl ¬ab w oa′ ob′
  in g′ , w′ , st ,
     set∞-two-bisim (place∞ g) (place∞ g′) a b La′ Lb′ rs
       ¬ab (wfR-dist w) ha hb simA simB simO
proj-unstep∞ {g} {pick _ _} w (s-pick∞ rd) =
  unstep-pickN (muDepth g) ≤-refl w rd

------------------------------------------------------------------------
-- One-step progress on `sys-of∞ g rs w`, and guarded coinductive
-- progress `ChoreoProgress∞` for every `WellFormedR` choreography.
------------------------------------------------------------------------

head-armR : ∀ {bs} → long? bs ≡ true →
  Σ String (λ ℓ → Σ RGType (λ g → ArmR ℓ bs g))
head-armR {[]} ()
head-armR {_ ∷ []} ()
head-armR {(ℓ , g) ∷ _ ∷ _} _ = ℓ , g , hereR

progress-atN : ∀ (n : ℕ) {g rs} → muDepth g ≤ n → (w : WellFormedR g rs) →
  AllEnd∞ (sys-of∞ g rs w) ⊎
  Σ Ev (λ e → Σ System∞ (λ S′ → sys-of∞ g rs w ─[ e ]→ˢ∞ S′))
progress-atN _ {rendG} {rs} _ _ = inj₁ (ends-of∞ rs)
progress-atN _ {rvarG _} _ w = ⊥-elim (false≢true (wfR-gua w))
progress-atN _ {rcomm a b ℓ A g1} _ w =
  let ¬ab , _ = nsR-open {a} {b} {ℓ} {A} {g1} (wfR-ns w)
      _ , S′ , stS , _ = proj-step∞ w (g-msg ¬ab)
  in inj₂ (msg a b ℓ A , S′ , stS)
progress-atN _ {rchoice p bs} _ w =
  let ℓ , _ , arm = head-armR {bs} (chR-long {p} {bs} (wfR-ch w))
      _ , S′ , stS , _ = proj-step∞ w (g-pick arm)
  in inj₂ (pick p ℓ , S′ , stS)
progress-atN zero {rmuG _ _} () _
progress-atN (suc n) {rmuG x g0} (s≤s le) w =
  let wUnf = wfR-unfold w
      leUnf = subst (_≤ n) (sym (muDepth-unfold (wfR-gua w))) le
      simBack = ≈ˢ-sym (unfold-sys-bisim w)
  in onUnf (progress-atN n leUnf wUnf) simBack
  where
  onUnf : ∀ {S T} →
    (AllEnd∞ T ⊎ Σ Ev (λ e → Σ System∞ (λ T′ → T ─[ e ]→ˢ∞ T′))) →
    T ≈ˢ S →
    AllEnd∞ S ⊎ Σ Ev (λ e → Σ System∞ (λ S′ → S ─[ e ]→ˢ∞ S′))
  onUnf (inj₁ ae) simTS = inj₁ (allEnd∞-bisim ae simTS)
  onUnf (inj₂ (e , _ , stT)) simTS =
    let S′ , stS , _ = step∞-bisim stT simTS
    in inj₂ (e , S′ , stS)

progress-at∞ : ∀ {g rs} (w : WellFormedR g rs) →
  AllEnd∞ (sys-of∞ g rs w) ⊎
  Σ Ev (λ e → Σ System∞ (λ S′ → sys-of∞ g rs w ─[ e ]→ˢ∞ S′))
progress-at∞ {g} w = progress-atN (muDepth g) ≤-refl w

data ChoreoStepOrFin (P : System∞ → Set) (S : System∞) : Set where
  cfin∞ : AllEnd∞ S → ChoreoStepOrFin P S
  cgo∞  : Σ Ev (λ e → Σ System∞ (λ S′ → S ─[ e ]→ˢ∞ S′)) →
          (∀ {e S′} → S ─[ e ]→ˢ∞ S′ → P S′) →
          ChoreoStepOrFin P S

record ChoreoProgress∞ (S : System∞) : Set where
  coinductive
  field cout∞ : ChoreoStepOrFin ChoreoProgress∞ S

open ChoreoProgress∞

record ChoreoInv (rs : List Role) (S : System∞) : Set where
  constructor cinv
  field
    inv-g   : RGType
    inv-wf  : WellFormedR inv-g rs
    inv-sim : S ≈ˢ sys-of∞ inv-g rs inv-wf

inv-now : ∀ {rs S} → ChoreoInv rs S →
  AllEnd∞ S ⊎ Σ Ev (λ e → Σ System∞ (λ S′ → S ─[ e ]→ˢ∞ S′))
inv-now {rs} {S} (cinv g w sim) = go (progress-at∞ w)
  where
  go : (AllEnd∞ (sys-of∞ g rs w) ⊎
        Σ Ev (λ e → Σ System∞ (λ T′ → sys-of∞ g rs w ─[ e ]→ˢ∞ T′))) →
       AllEnd∞ S ⊎ Σ Ev (λ e → Σ System∞ (λ S′ → S ─[ e ]→ˢ∞ S′))
  go (inj₁ ae) = inj₁ (allEnd∞-bisim ae (≈ˢ-sym sim))
  go (inj₂ (e , _ , stT)) =
    let S′ , stS , _ = step∞-bisim stT (≈ˢ-sym sim)
    in inj₂ (e , S′ , stS)

inv-step : ∀ {rs S S′ e} → ChoreoInv rs S → S ─[ e ]→ˢ∞ S′ → ChoreoInv rs S′
inv-step (cinv _ w sim) stS =
  let _ , stT , simST′ = step∞-bisim stS sim
      g′ , w′ , _ , simT′ = proj-unstep∞ w stT
  in cinv g′ w′ (≈ˢ-trans simST′ simT′)

choreo-progress-from : ∀ {rs S} → ChoreoInv rs S → ChoreoProgress∞ S
cout∞ (choreo-progress-from inv) with inv-now inv
... | inj₁ ae = cfin∞ ae
... | inj₂ pr = cgo∞ pr (λ st → choreo-progress-from (inv-step inv st))

choreo-progress∞ : ∀ {g rs} (w : WellFormedR g rs) →
  ChoreoProgress∞ (sys-of∞ g rs w)
choreo-progress∞ {g} {rs} w =
  choreo-progress-from (cinv g w (≈ˢ-refl (sys-of∞ g rs w)))

choreo-progress-now∞ : ∀ {S} → ChoreoProgress∞ S →
  AllEnd∞ S ⊎ Σ Ev (λ e → Σ System∞ (λ S′ → S ─[ e ]→ˢ∞ S′))
choreo-progress-now∞ pr with cout∞ pr
... | cfin∞ ae = inj₁ ae
... | cgo∞ step _ = inj₂ step

choreo-progress-step∞ : ∀ {S S′ e} → ChoreoProgress∞ S →
  S ─[ e ]→ˢ∞ S′ → ChoreoProgress∞ S′
choreo-progress-step∞ pr st with cout∞ pr
... | cfin∞ ae = ⊥-elim (allEnd∞-no-step ae st)
... | cgo∞ _ next = next st

choreo-progress-reach∞ : ∀ {S S′} → ChoreoProgress∞ S → Reachˢ∞ S S′ →
  AllEnd∞ S′ ⊎ Σ Ev (λ e → Σ System∞ (λ S″ → S′ ─[ e ]→ˢ∞ S″))
choreo-progress-reach∞ pr rnil∞ = choreo-progress-now∞ pr
choreo-progress-reach∞ pr (rstep∞ st more) =
  choreo-progress-reach∞ (choreo-progress-step∞ pr st) more

choreo-progressR : ∀ {g rs S′} (w : WellFormedR g rs) →
  Reachˢ∞ (sys-of∞ g rs w) S′ →
  AllEnd∞ S′ ⊎ Σ Ev (λ e → Σ System∞ (λ S″ → S′ ─[ e ]→ˢ∞ S″))
choreo-progressR w reach = choreo-progress-reach∞ (choreo-progress∞ w) reach

-- Finite `WellFormed` choreographies (`Muro.ChoreoLive`) embed into
-- `WellFormedR`, with an exact system-step isomorphism between
-- `Muro.ChoreoLive._─[_]→ˢ_` and `_─[_]→ˢ∞_`, and inherit guarded
-- coinductive progress.

denoteLocal : Local → ∞Local
denoteLocal L = denoteL (embedLocal L)

embedSys : System → System∞
embedSys [] = []
embedSys ((r , L) ∷ S) = (r , denoteLocal L) ∷ embedSys S

placeR-embedG : ∀ g r → placeR (embedG g) r ≡ embedLocal (place g r)
placeR-embedG g r rewrite localR-embedG g r with local g r
... | just _ = refl
... | nothing = refl

embedSys-build : ∀ g rs → embedSys (build g rs) ≡ build∞ (embedG g) rs
embedSys-build _ [] = refl
embedSys-build g (r ∷ rs) =
  cong₂ _∷_ (cong (λ L → (r , denoteL L)) (sym (placeR-embedG g r)))
    (embedSys-build g rs)

embedSys-set : ∀ r L S → embedSys (set r L S) ≡ set∞ r (denoteLocal L) (embedSys S)
embedSys-set _ _ [] = refl
embedSys-set r L ((q , M) ∷ S) with role-eq r q
... | yes′ _ = refl
... | no′ _ = cong ((q , denoteLocal M) ∷_) (embedSys-set r L S)

embedSys-lookup : ∀ {r L S} → Lookup r L S → Lookup∞ r (denoteLocal L) (embedSys S)
embedSys-lookup fhere = here∞
embedSys-lookup (flater ¬rq lk) = later∞ ¬rq (embedSys-lookup lk)

unembedSys-lookup : ∀ {r L∞ S} → Lookup∞ r L∞ (embedSys S) →
  Σ Local (λ L → L∞ ≡ denoteLocal L × Lookup r L S)
unembedSys-lookup {S = (_ , L) ∷ _} here∞ = L , refl , fhere
unembedSys-lookup {S = (_ , _) ∷ _} (later∞ ¬rq lk) =
  let L , eq , flk = unembedSys-lookup lk
  in L , eq , flater ¬rq flk

embed-armL : ∀ {ℓ as M} → ArmL ℓ as M →
  ArmL∞ ℓ (denoteArmsL (embedArmsL as)) (denoteLocal M)
embed-armL fat = at∞ refl
embed-armL (fskip ¬k aw) = skip∞ refl ¬k (embed-armL aw)

unembed-armL : ∀ {ℓ as M∞} → ArmL∞ ℓ (denoteArmsL (embedArmsL as)) M∞ →
  Σ Local (λ M → M∞ ≡ denoteLocal M × ArmL ℓ as M)
unembed-armL {as = []} (at∞ ())
unembed-armL {as = []} (skip∞ () _ _)
unembed-armL {as = (_ , M) ∷ _} (at∞ eq) =
  let keq , meq , _ = al-cons-inj eq
  in M , sym meq , subst (λ z → ArmL z _ M) keq fat
unembed-armL {as = (_ , _) ∷ _} (skip∞ eq ¬k rest) =
  let keq , _ , req = al-cons-inj eq
      M , meq , aw = unembed-armL (subst (λ a → ArmL∞ _ a _) (sym req) rest)
  in M , meq , fskip (λ e → ¬k (trans (sym keq) e)) aw

embed-rest : ∀ {p ℓ S} → Rest p ℓ S →
  Rest∞ p ℓ (embedSys S) (embedSys (apply p ℓ S))
embed-rest frz = rz∞
embed-rest {p} {ℓ} (fr-cons {r} {as} {M} ¬rp aw rest) =
  r-cons∞ ¬rp refl
    (subst (ArmL∞ ℓ (denoteArmsL (embedArmsL as)))
      (cong denoteLocal (sym (trans (cut-bra p ℓ as) (armL-agrees aw))))
      (embed-armL aw))
    (embed-rest rest)

embed-ready : ∀ {p ℓ S} → Ready p ℓ S →
  Ready∞ p ℓ (embedSys S) (embedSys (apply p ℓ S))
embed-ready {p} {ℓ} (fr-here {as} {M} aw rest) =
  r-here∞ refl
    (subst (ArmL∞ ℓ (denoteArmsL (embedArmsL as)))
      (cong denoteLocal (sym (armL-agrees aw)))
      (embed-armL aw))
    (embed-rest rest)
embed-ready {p} {ℓ} (fr-later {r} {as} {M} ¬rp aw rd) =
  r-later∞ ¬rp refl
    (subst (ArmL∞ ℓ (denoteArmsL (embedArmsL as)))
      (cong denoteLocal (sym (trans (cut-bra p ℓ as) (armL-agrees aw))))
      (embed-armL aw))
    (embed-ready rd)

unembed-bra : ∀ L {p as∞} → obsL (denoteLocal L) ≡ l-bra p as∞ →
  Σ (List (String × Local)) (λ as → L ≡ fbraL p as × denoteArmsL (embedArmsL as) ≡ as∞)
unembed-bra fendL ()
unembed-bra (fsendL _ _ _ _) ()
unembed-bra (frecvL _ _ _ _) ()
unembed-bra (fselL _) ()
unembed-bra (fbraL _ as) eq =
  let peq , aeq = l-bra-inj eq
  in as , cong (λ q → fbraL q as) peq , aeq

unembed-sel : ∀ L {as∞} → obsL (denoteLocal L) ≡ l-sel as∞ →
  Σ (List (String × Local)) (λ as → L ≡ fselL as × denoteArmsL (embedArmsL as) ≡ as∞)
unembed-sel fendL ()
unembed-sel (fsendL _ _ _ _) ()
unembed-sel (frecvL _ _ _ _) ()
unembed-sel (fbraL _ _) ()
unembed-sel (fselL as) eq = as , refl , l-sel-inj eq

unembed-rest : ∀ {p ℓ S T′} → Rest∞ p ℓ (embedSys S) T′ →
  T′ ≡ embedSys (apply p ℓ S) × Rest p ℓ S
unembed-rest {S = []} rz∞ = refl , frz
unembed-rest {p} {ℓ} {S = (r , L) ∷ S} (r-cons∞ ¬rp oeq aw rest)
  with unembed-bra L oeq
... | as , refl , aeq
  with unembed-armL (subst (λ a → ArmL∞ ℓ a _) (sym aeq) aw)
     | unembed-rest rest
... | M , meq , faw | teq , frest =
  cong₂ _∷_
    (cong (r ,_) (trans meq (cong denoteLocal (sym (trans (cut-bra p ℓ as) (armL-agrees faw))))))
    teq ,
  fr-cons ¬rp faw frest

unembed-ready : ∀ {p ℓ S T′} → Ready∞ p ℓ (embedSys S) T′ →
  T′ ≡ embedSys (apply p ℓ S) × Ready p ℓ S
unembed-ready {S = []} ()
unembed-ready {p} {ℓ} {S = (_ , L) ∷ S} (r-here∞ oeq aw rest)
  with unembed-sel L oeq
... | as , refl , aeq
  with unembed-armL (subst (λ a → ArmL∞ ℓ a _) (sym aeq) aw)
     | unembed-rest rest
... | M , meq , faw | teq , frest =
  cong₂ _∷_
    (cong (p ,_) (trans meq (cong denoteLocal (sym (armL-agrees faw)))))
    teq ,
  fr-here faw frest
unembed-ready {p} {ℓ} {S = (r , L) ∷ S} (r-later∞ ¬rp oeq aw rd)
  with unembed-bra L oeq
... | as , refl , aeq
  with unembed-armL (subst (λ a → ArmL∞ ℓ a _) (sym aeq) aw)
     | unembed-ready rd
... | M , meq , faw | teq , frd =
  cong₂ _∷_
    (cong (r ,_) (trans meq (cong denoteLocal (sym (trans (cut-bra p ℓ as) (armL-agrees faw))))))
    teq ,
  fr-later ¬rp faw frd

embedSys-allEnd : ∀ {S} → AllEnd S → AllEnd∞ (embedSys S)
embedSys-allEnd ae[] = ae[]∞
embedSys-allEnd (ae∷ rest) = ae∷∞ refl (embedSys-allEnd rest)

unembedSys-allEnd : ∀ {S} → AllEnd∞ (embedSys S) → AllEnd S
unembedSys-allEnd {[]} ae[]∞ = ae[]
unembedSys-allEnd {(_ , fendL) ∷ _} (ae∷∞ _ rest) = ae∷ (unembedSys-allEnd rest)
unembedSys-allEnd {(_ , fsendL _ _ _ _) ∷ _} (ae∷∞ () _)
unembedSys-allEnd {(_ , frecvL _ _ _ _) ∷ _} (ae∷∞ () _)
unembedSys-allEnd {(_ , fselL _) ∷ _} (ae∷∞ () _)
unembedSys-allEnd {(_ , fbraL _ _) ∷ _} (ae∷∞ () _)

embedSys-step : ∀ {S S′ e} → S ─[ e ]→ˢ S′ → embedSys S ─[ e ]→ˢ∞ embedSys S′
embedSys-step {S} (fs-msg {a} {b} {La = La} {Lb = Lb} ¬ab lka lkb) =
  subst (embedSys S ─[ _ ]→ˢ∞_)
    (sym (trans (embedSys-set a La (set b Lb S))
      (cong (set∞ a (denoteLocal La)) (embedSys-set b Lb S))))
    (s-msg∞ ¬ab (embedSys-lookup lka) refl (embedSys-lookup lkb) refl)
embedSys-step (fs-pick rd) = s-pick∞ (embed-ready rd)

unembed-send : ∀ L {b ℓ A La′} → obsL (denoteLocal L) ≡ l-send b ℓ A La′ →
  Σ Local (λ k → L ≡ fsendL b ℓ A k × La′ ≡ denoteLocal k)
unembed-send fendL ()
unembed-send (frecvL _ _ _ _) ()
unembed-send (fselL _) ()
unembed-send (fbraL _ _) ()
unembed-send (fsendL _ _ _ k) eq with l-send-inj eq
... | refl , refl , refl , keq = k , refl , sym keq

unembed-recv : ∀ L {a ℓ A Lb′} → obsL (denoteLocal L) ≡ l-recv a ℓ A Lb′ →
  Σ Local (λ k → L ≡ frecvL a ℓ A k × Lb′ ≡ denoteLocal k)
unembed-recv fendL ()
unembed-recv (fsendL _ _ _ _) ()
unembed-recv (fselL _) ()
unembed-recv (fbraL _ _) ()
unembed-recv (frecvL _ _ _ k) eq with l-recv-inj eq
... | refl , refl , refl , keq = k , refl , sym keq

embedSys-unstep : ∀ {S T e} → embedSys S ─[ e ]→ˢ∞ T →
  Σ System (λ S′ → T ≡ embedSys S′ × (S ─[ e ]→ˢ S′))
embedSys-unstep {S} (s-msg∞ {a} {b} ¬ab lka oa lkb ob)
  with unembedSys-lookup lka | unembedSys-lookup lkb
... | La , eqA , flka | Lb , eqB , flkb
  with unembed-send La (trans (sym (cong obsL eqA)) oa)
     | unembed-recv Lb (trans (sym (cong obsL eqB)) ob)
... | ka , refl , refl | kb , refl , refl =
  set a ka (set b kb S) ,
  sym (trans (embedSys-set a ka (set b kb S))
    (cong (set∞ a (denoteLocal ka)) (embedSys-set b kb S))) ,
  fs-msg ¬ab flka flkb
embedSys-unstep {S} (s-pick∞ {p} {ℓ} rd) =
  let teq , frd = unembed-ready rd
  in apply p ℓ S , teq , fs-pick frd

embedG-progress∞ : ∀ {g rs} (w : WellFormed g rs) →
  ChoreoProgress∞ (sys-of∞ (embedG g) rs (wf-to-wfR {g} {rs} w))
embedG-progress∞ {g} {rs} w = choreo-progress∞ (wf-to-wfR {g} {rs} w)

------------------------------------------------------------------------
-- Concrete recursive choreographies.
------------------------------------------------------------------------

aR bR cR dR : Role
aR = role "a"
bR = role "b"
cR = role "c"
dR = role "d"

rs2R : List Role
rs2R = aR ∷ bR ∷ []

rs3R : List Role
rs3R = aR ∷ bR ∷ cR ∷ []

rs4R : List Role
rs4R = aR ∷ bR ∷ cR ∷ dR ∷ []

apart-of : ∀ {r s} → ok (role-eq r s) ≡ false → ¬ (r ≡ s)
apart-of {r} {s} eq with role-eq r s
... | yes′ _ = ⊥-elim (true≢false eq)
... | no′ ¬rs = ¬rs

-- Infinite ping-pong loop, with and without an idle bystander `cR`.
ex-pingpong : RGType
ex-pingpong =
  rmuG "X"
    (rcomm aR bR "ping" unit
      (rcomm bR aR "pong" unit
        (rvarG "X")))

ex-pingpong-wf : WellFormedR ex-pingpong rs2R
ex-pingpong-wf = wfR refl

ex-pingpong-wf3 : WellFormedR ex-pingpong rs3R
ex-pingpong-wf3 = wfR refl

ex-pingpong-idle-c : localR ex-pingpong cR ≡ just endL
ex-pingpong-idle-c = refl

ex-pingpong-ab : projectSExp ex-pingpong aR bR ≡
  just (mu "X" (send unit (recv unit (svar "X"))))
ex-pingpong-ab = refl

ex-pingpong-ba : projectSExp ex-pingpong bR aR ≡
  just (mu "X" (recv unit (send unit (svar "X"))))
ex-pingpong-ba = refl

ex-pingpong-ac : projectSExp ex-pingpong aR cR ≡ just end
ex-pingpong-ac = refl

ex-pingpong-dual-∞Proto :
  Σ CExp (λ cS → Σ CExp (λ cT →
    elabC [] (mu "X" (send unit (recv unit (svar "X")))) ≡ good cS ×
    elabC [] (mu "X" (recv unit (send unit (svar "X")))) ≡ good cT ×
    dual∞ (unfoldC cS) ~ unfoldC cT))
ex-pingpong-dual-∞Proto =
  pairwise-dual-∞Proto {r = aR} {s = bR} ex-pingpong-wf (apart-of refl) ex-pingpong-ab ex-pingpong-ba

ex-pingpong-progress : ChoreoProgress∞ (sys-of∞ ex-pingpong rs2R ex-pingpong-wf)
ex-pingpong-progress = choreo-progress∞ ex-pingpong-wf

ex-pingpong-steps :
  Σ Ev (λ e → Σ System∞ (λ S′ → sys-of∞ ex-pingpong rs2R ex-pingpong-wf ─[ e ]→ˢ∞ S′))
ex-pingpong-steps with choreo-progress-now∞ ex-pingpong-progress
... | inj₁ (ae∷∞ () _)
... | inj₂ pr = pr

-- Two-role retry-or-finish loop.
ex-retry : RGType
ex-retry =
  rmuG "X"
    (rcomm aR bR "req" nat
      (rchoice bR
        (("again" , rcomm bR aR "wait" unit (rvarG "X")) ∷
         ("done"  , rcomm bR aR "ok"   nat  rendG) ∷ [])))

ex-retry-wf : WellFormedR ex-retry rs2R
ex-retry-wf = wfR refl

ex-retry-progress : ChoreoProgress∞ (sys-of∞ ex-retry rs2R ex-retry-wf)
ex-retry-progress = choreo-progress∞ ex-retry-wf

-- Three-role continuous two-phase commit loop; `(bR, cR)` plain-merges
-- across both arms and `make-bmu` collapses `μX. X` to `rbend`.
ex-2pc-loop : RGType
ex-2pc-loop =
  rmuG "X"
    (rcomm aR bR "prepare" unit
      (rcomm aR cR "prepare" unit
        (rchoice aR
          (("commit" , rcomm aR bR "commit" unit (rcomm aR cR "commit" unit (rvarG "X"))) ∷
           ("abort"  , rcomm aR bR "abort"  unit (rcomm aR cR "abort"  unit (rvarG "X"))) ∷ []))))

ex-2pc-bc : projectBinR ex-2pc-loop bR cR ≡ just rbend
ex-2pc-bc = refl

ex-2pc-wf : WellFormedR ex-2pc-loop rs3R
ex-2pc-wf = wfR refl

ex-2pc-progress : ChoreoProgress∞ (sys-of∞ ex-2pc-loop rs3R ex-2pc-wf)
ex-2pc-progress = choreo-progress∞ ex-2pc-wf

-- Four-role independent loop: `(cR, dR)` can fire out of order first via
-- `g-mu` and `g-under`, leaving `aR` at its folded local type on the
-- system side while the global residual unfolds once (related by `_≈ˢ_`).
ex-indep-loop : RGType
ex-indep-loop =
  rmuG "X"
    (rcomm aR bR "m" unit
      (rcomm cR dR "n" unit
        (rvarG "X")))

ex-indep-loop-wf : WellFormedR ex-indep-loop rs4R
ex-indep-loop-wf = wfR refl

ex-indep-out-of-order :
  ex-indep-loop ─[ msg cR dR "n" unit ]→ᵍʳ
  rcomm aR bR "m" unit ex-indep-loop
ex-indep-out-of-order =
  g-mu
    (g-under
      (g-msg (apart-of refl))
      (apart-of refl)
      (apart-of refl) (apart-of refl)
      (apart-of refl) (apart-of refl))

ex-indep-loop-progress : ChoreoProgress∞ (sys-of∞ ex-indep-loop rs4R ex-indep-loop-wf)
ex-indep-loop-progress = choreo-progress∞ ex-indep-loop-wf

-- Unguarded recursion and free recursion variables are rejected.
ex-unguarded-bad : wfR-ok (rmuG "X" (rvarG "X")) rs2R ≡ false
ex-unguarded-bad = refl

ex-free-bad : wfR-ok (rvarG "X") rs2R ≡ false
ex-free-bad = refl
