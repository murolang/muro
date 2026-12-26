---
title: Denotational Design
slug: denotational-design
order: 5
summary: spec is the denotation, run is the representation, and evidence is the checked bridge between them, erased before code generation.
---

# Denotational Design, built into the language

Denotational Design ([Conal Elliott, 2009](https://conal.net/papers/type-class-morphisms/)) separates a program's simple mathematical meaning, its denotation, from the fast representation that computes it, and joins the two with a homomorphism proof. In most languages that separation is a convention. Muro makes it syntax and type checking. Every definition carries one of three tags:

- `spec` is the denotation: the meaning, stated as a type, a family, or a signature.
- `run` is the representation: the program that is emitted and executed.
- `evidence` is the homomorphism or refinement proof that links the two.

The checker verifies the evidence statically, and `spec` and `evidence` are erased completely before code generation. The checker's own verdict states the rule: **evidence never becomes a run.**

## One book, three tags

This is `half_ok.muro`, from the Muro getting-started tour:

```muro
def plus : run Π (n : Nat) → Π (m : Nat) → Nat :=
  λ (n : Nat) → λ (m : Nat) →
    match n motive (λ _ → Nat)
      | 0 => m
      | suc np => suc(plus np m)

def IsEven : spec Π (n : Nat) → Type :=
  λ (n : Nat) →
    match n motive (λ _ → Type)
      | 0 => Unit
      | suc n1 =>
        match n1 motive (λ _ → Type)
          | 0 => Empty
          | suc p => IsEven p

def half : run Π (n : Nat) → Nat :=
  λ (n : Nat) →
    match n motive (λ _ → Nat)
      | 0 => 0
      | suc n1 =>
        match n1 motive (λ _ → Nat)
          | 0 => 0
          | suc p => suc(half p)

def plus_suc : evidence Π (n : Nat) → Π (m : Nat) →
                          {plus n suc(m) ≡ suc(plus n m) : Nat} :=
  λ (n : Nat) → λ (m : Nat) →
    match n motive (λ np → {plus np suc(m) ≡ suc(plus np m) : Nat})
      | 0 => refl
      | suc np =>
        rewrite plus_suc np m motive (λ z → {suc(z) ≡ suc(suc(plus np m)) : Nat}) in
        refl

def half_ok : evidence Π (n : Nat) → Π (e : IsEven n) →
                          {plus (half n) (half n) ≡ n : Nat} :=
  λ (n : Nat) → λ (e : IsEven n) →
    (match n motive (λ x → Π (ep : IsEven x) → {plus (half x) (half x) ≡ x : Nat})
      | 0 => λ (_ : IsEven 0) → refl
      | suc n1 =>
        match n1 motive (λ y → Π (ep : IsEven suc(y)) → {plus (half suc(y)) (half suc(y)) ≡ suc(y) : Nat})
          | 0 => λ (e1 : IsEven suc(0)) →
            matchEmpty e1 motive (λ _ → {plus (half suc(0)) (half suc(0)) ≡ suc(0) : Nat})
          | suc p => λ (e2 : IsEven suc(suc(p))) →
            rewrite plus_suc (half p) (half p) motive (λ z → {suc(z) ≡ suc(suc(p)) : Nat}) in
            rewrite half_ok p e2 motive (λ z → {suc(suc(z)) ≡ suc(suc(p)) : Nat}) in
            refl)
    e
```

`IsEven` names the domain of even numbers as a `spec`. `half` is the `run`, halving by dropping two successors at a time. `half_ok` is the `evidence`: for every `n` with `IsEven n`, doubling `half n` returns `n`, proved by induction with `plus_suc` and `matchEmpty` on the impossible odd case.

When emitted, only `plus` and `half` exist in the output. `IsEven`, `plus_suc`, and `half_ok` are omitted completely, so the proof costs nothing at runtime.

## Homomorphisms, and what generalizes them

In Denotational Design, the meaning function `μ` from a representation to its denotation is an algebra homomorphism: for each operation, `μ (op_R x) = op_M (μ x)`. Muro's `evidence` states exact algebraic homomorphisms and correctness laws like `half_ok` when the bridge is an equality.

The same slot also holds bridges that are relations rather than equalities. In `examples/real_proj.muro`, an evidence Cauchy real (`spec`) is related to an `F32` value (`run`) through `AbsLe`, an absolute error bound stated in the limit. `proj_ok` proves that bound from the Cauchy modulus and a nearness witness; the emitted `hold` function takes the real and witness only as erased arguments and returns the float.

Muro keeps the three-part architecture (denotation, representation, structure-preserving bridge) and widens the bridge from strict homomorphisms to erased refinement relations.

## Derived or written, then checked

Denotational Design often calculates the representation from the homomorphism equation. Muro supports calculating a `run` from its `spec` (or searching for one with `muro synth`), and also supports writing a fast `run` by hand and proving the bridge afterward as `evidence`. Either way, the checker enforces the contract.

## Phase separation is enforced, not assumed

The type checker enforces a wall between the three tags: a `spec` may not be used as evidence or as a run, and `evidence` may not be used as a run. A proof can reach a program only as an erased argument, which is checked and omitted at emit time. The separation between meaning, implementation, and proof becomes a property of every checked book, with zero runtime overhead.
