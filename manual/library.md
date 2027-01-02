---
title: Library
slug: library
order: 16
summary: The ordinary library, imported as std:. Bool, excluded middle, formally proved Clifford algebras over commutative rings and diagonal quadratic forms (with Rat and computable Cauchy Real instances), branch-free compare-exchange and odd-even networks, finite vectors and GPU combinators, kernel spaces and those combinators, Le, List, Maybe, comparison, dependent paths and walled set-quotients, a proved priority queue, computable Cauchy reals and dyadic/real quotients, classical reals with completeness and an erased bridge, a binary successor, and unsigned word arithmetic.
---

# Library

In brief: seventeen ordinary `.muro` books ship inside the compiler. `import "std:list.muro"` loads that copy. The bytes are the same from a Hex package, from the self-contained executable, and from a checkout of this repository. `muro check` of a book that imports one of these files uses that copy. The executable runs the check and skips Mix startup. Several books can be named in one `muro check`, and `--fuel` applies to every book. See [The executable](binary.md).

```
import "std:list.muro"
```

The name after `std:` is a file in the library: `bool.muro`, `classical.muro`, `clifford-reals.muro`, `clifford.muro`, `ct.muro`, `gpu.muro`, `kernel.muro`, `le.muro`, `list.muro`, `maybe.muro`, `ord.muro`, `path.muro`, `pq.muro`, `real-class.muro`, `real-comp.muro`, `suc_bin.muro`, or `word.muro`. A name that is not one of those is an error at the import, and the message lists the books:

```
unknown standard library book "nope.muro"
available books: bool.muro, classical.muro, clifford-reals.muro, clifford.muro, ct.muro, gpu.muro, kernel.muro, le.muro, list.muro, maybe.muro, ord.muro, path.muro, pq.muro, real-class.muro, real-comp.muro, suc_bin.muro, word.muro
```

`..`, a leading `/`, a backslash, or any other path that leaves the library is refused: `import "std:../le.muro" leaves the standard library`. A relative import written inside a library book stays in the library. `ct.muro` imports nothing. `clifford.muro` imports `bool.muro`, `le.muro`, and `path.muro`, `clifford-reals.muro` imports `clifford.muro` and `real-comp.muro`, `pq.muro` imports `list.muro` and `ord.muro`, `real-comp.muro` imports `le.muro` and `path.muro`, `real-class.muro` imports `classical.muro` and `real-comp.muro`, `suc_bin.muro` imports `list.muro`, `list.muro` imports `maybe.muro`, `maybe.muro` imports `bool.muro`, `ord.muro` imports `le.muro`, `word.muro` imports `le.muro`, and `kernel.muro` imports `gpu.muro`. A book reached by two imports, directly or through another book, joins once.

The id of a loaded book is `std:list.muro`, not a path on disk. An error inside a library book is reported at that id. `mix muro.gen` hashes an imported library book as `std/<file>`. The prelude is not in that hash. The version pin covers the checker, the emitter, the prelude, and this library. Changing a library book changes the hash of every book that imports it.

These books are not the prelude. The prelude stays `pred`, `plus`, `inj-suc`, `plus_suc`, `sym`, and `cong`, in scope behind every file, including a library book. None of these books defines those names. `std:` is not a package: there is no manifest entry, no lock line, and `muro deps.get` does not fetch it. See [Packages](packages.md).

`examples/cshrl` keeps its own Nat lemmas. It does not import these books.

Agda does not model `import` or file loading. What it checks is the book after the imports have been joined. See [Limits](limits.md).

A `run` in this library, other than `std:gpu.muro`, `std:kernel.muro`, `std:real-comp.muro`, and `std:clifford-reals.muro`, is first-order. `std:real-class.muro` has no `run` definitions. A function argument or a constructor storing a function is outside the closed run image that C, Rust, Zig, Go, V, and assembly emit. `std:gpu.muro` and `std:kernel.muro` pass functions to combinators emitted by WGSL, and `Real` in `std:real-comp.muro` (together with `RealVec3`, `RealDiag`, and `RealMV` in `std:clifford-reals.muro`) stores its approximation sequence and modulus as functions emitted by Elixir, Python, JavaScript, Lean, and Haskell.

## bool.muro

`Bool`, with `true` declared before `false`. `not`, `and`, and `or` are `run`. `and true b` is `b`, and `or false b` is `b`.

Evidence: `not-not`, `and-true`, `and-false`, `or-true`, `or-false`, `and-comm`, `or-comm`, and `not-and` (`not (and a b)` is `or (not a) (not b)`).

## clifford.muro

Formally proved 3-generator Clifford algebras `Cl(R, Q)` over any commutative ring setoid `(R, REq)` and any diagonal quadratic form `Q(x, y, z) = d1 * x^2 + d2 * y^2 + d3 * z^2` (covering Euclidean `Cl(3,0)`, Lorentz/Minkowski `Cl(2,1)` and `Cl(1,2)`, negative-definite `Cl(0,3)`, and degenerate signatures such as `Cl(2,0,1)`), together with the full exact rational `Rat` instance, pairing a walled set-quotient specification with an unrolled 8-blade multivector implementation and proving the two equivalent, with zero axioms and zero holes. It imports `bool.muro`, `le.muro`, and `path.muro`. Every `run` definition in `std:clifford.muro` stays first-order over pure `Data` and `Nat` (`CommRingOps` and `RMV` live in `spec` and `evidence` and erase before code generation), so `std:clifford.muro` and `examples/clifford.muro` emit cleanly across Elixir, C, Rust, Zig, Go, JavaScript, Python, Lean, Haskell, V, Bend, COBOL, Rattle, and Cortex-M assembly.

- **Commutative rings, ring quotients, and diagonal quadratic forms (`CommRingOps`, `CommRingLaws`, `RQ`, `RVec3`, `DiagForm`):** `CommRingOps R` packages `0`, `1`, `+`, `*`, and negation over any carrier `R`, and `CommRingLaws R REq ops` packages equivalence of `REq`, congruence of `+`, `*`, and negation, and all commutative-ring axioms modulo `REq`, with derived subtraction, cancellation, sign, and distribution lemmas and the walled ring quotient `RQ R REq := Quot (RScalBox R) (RScalBoxEq R REq)` (`RQCommRingSpec` / `rqCommRingSpec`). `RVec3 R` and `DiagForm R` define the free 3-dimensional `R`-module and the diagonal bilinear/quadratic forms `rvecBilin` (`B(u, v) = d1 * ux * vx + d2 * uy * vy + d3 * uz * vz`) and `rvecQuadForm` (`Q(v) = B(v, v)`), with formally proved quadratic scaling, polarization `Q(u + v) = Q(u) + Q(v) + 2 * B(u, v)`, and the diagonal GF(2) 2-cocycle `rbladeWeight-cocycle` (`w(a, b) * w(a XOR b, c) = w(b, c) * w(a, b XOR c)`).
- **Generalized bitmask blade implementation (`Blade`, `RMV`, `RMVQ`):** `Blade` indexes the 8 basis blades `b0..b7` (bitmasks `000..111`) with `bladeXor` (`a XOR b`), `bladeSwapCount`, `bladeNeg` (swap-count parity), `bladeXor-assoc`, and `bladeNeg-cocycle`. `RMV R` stores 8 scalar coefficients with `rmvAdd`, `rmvNeg`, `rmvSub`, `rmvScale`, `rmvMul` (weighted unrolled blade product), `rmvGradeInv`, `rmvRev`, and `rmvVecNormSq`, and `RMVQ := Quot (RMVBox R) (RMVBoxEq R REq)` quotients modulo componentwise `REq`. Checked evidence formally proves all 64 basis products against `bladeXor`, `bladeNeg`, and `rbladeWeight` (`rmvMul-basis`), full associativity (`rmvMul-assoc`), bilinearity, unit and scalar laws, and the Clifford defining relation `rmv-sq` / `rmvqSq` (`iota(v) * iota(v) = Q(v) * 1`).
- **Generalized walled set-quotient specification, equivalence, and sanity lemmas (`RCl3`, `rcl3Universal`, `rcl3Equiv`):** Current Muro has walled set-quotients (`Quot A R` via `qcls`, `qeq`, `qsquash`, `qind`) rather than user-declared general higher inductive types with primitive path constructors. `RCl3 R REq ops qf := Quot (RClExpr R) (RClRel R REq ops qf)` realizes the free associative unital `R`-algebra on `RVec3 R` modulo `REq` congruence and `rclIota v * rclIota v = rclScal (rvecQuadForm ops qf v)`, with point constructors `rclIota`, `rclScal`, `rclAdd`, `rclMul`, cubical paths for all algebra laws and `rclSq`, set truncation `rcl3IsSet`, dependent induction `rcl3Ind`, eliminator `rcl3Rec` with computation rules and pointwise/funext uniqueness (`rcl3Rec-unique`, `rcl3Rec-unique-funext`, `rcl3-univ-pw-to-ext`, `rcl3-univ-ext-to-pw`), and the stacked universal property `RCl3UniversalSpec` / `rcl3Universal`. `rclToBlade : RCl3 → RMVQ` (via `rcl3Rec`) and `rbladeToCl : RMVQ → RCl3` are formally proved two-sided inverses (`rclToBlade-bladeToCl`, `rbladeToCl-clToBlade`, funext forms, injectivity, and stacked `RCl3EquivSpec` / `rcl3Equiv`), together with predicate and equation transport theorems, quotient-tower agreement (`rcl3AddAgree`, `rcl3MulAgree`, `rcl3ScaleAgree`), grade involution (`RCl3GradeInvSpec`), reversion (`RCl3RevSpec`), general polarization and orthogonal basis anticommutation `e_i * e_j = -e_j * e_i` (`rclPolarization`, `rclBasis-anticomm`, `rmvqPolarization`, `rmvqBasis-anticomm`), and quadratic vector norm (`RCl3VecNormSpec`: `v^2 = Q(v)`, `rev(v) * v = Q(v)`, `gradeInv(v) * v = -Q(v)`).
- **Exact rational instances (`Rat`, `RatQ`, `Vec3`, `MV`, `MVQ`, `Cl3`, `RatQCl3`, `RatDiag`, `mvMulDiag`, `Cl3Diag`):** Instantiates the commutative-ring theory on `(Rat, RatEq)` (`ratCommRingOps`, `ratCommRingLaws`), the walled rational quotient `RatQ := RQ Rat RatEq` (`ratqCommRingSpec`, scalar embeddings `clScalQ` and `mvqScalQ`, and cubical path instance `(RatQ, RatQPathEq)` with `ratqPathCommRingOps`, `ratqPathCommRingLaws`, `RatQCl3`, and `ratqCl3Equiv`), Euclidean `Cl(3,0)` (`Cl3`, `MV`, `MVQ`), and arbitrary rational diagonal signatures (`RatDiag`, `mvMulDiag`, `mvVecNormSqDiag`, `Cl3Diag`, `ratDiagCl30`, `ratDiagCl21`, `ratDiagCl12`, `ratDiagCl03`, `ratDiagDeg201`), preserving every `Rat` theorem, `run` operation, nonnegativity/positive-definiteness proof (`vecQuadForm-zero-to-vecZero`, `mvVecNormSq-nonneg`), and closed `refl` regression equation alongside diagonal signature `refl` checks (such as `e3^2 = -1` and null lightcone vectors `(e1 + e3)^2 = 0` in `Cl(2,1)` and `e3^2 = 0` in `Cl(2,0,1)`).

`examples/clifford.muro` imports `std:clifford.muro` (which provides the rational `Cl(3,0)` and diagonal `RatDiag`, `mvMulDiag`, `mvVecNormSqDiag`, and related signature `run` operations), demonstrates the quotient-tower pattern (`certifiedCl3Mul` accepting an erased `Cl3` proof across the wall), and emits cleanly across CPU and proof backends. `examples/clifford_wgsl.muro` pairs `std:clifford.muro` with `std:gpu.muro` to emit 8 WGSL compute shaders (`bladeXorTable`, `bladeNegTable`, `cl3MulF32`, `cl3GradeInvF32`, `cl3RevF32`, `cl3AddF32`, `cl3ScaleF32`, `cl3MulU32`) with formal proofs (`bladeXorMask-agrees`, `bladeNegMask-agrees`, `cl3MulU32-basis-agrees`) linking the GPU bitmask formulas and 8-lane product to `std:clifford.muro` on all 64 basis pairs. Check on disk with `mix muro.check lib/muro/std/clifford.muro`. Import it with `import "std:clifford.muro"`.

## clifford-reals.muro

Instantiates `std:clifford.muro` on the computable Cauchy reals and dyadic/real quotients of `std:real-comp.muro`, with zero axioms and zero holes. Keeping the std reals instance in its own book keeps `std:clifford.muro` pure first-order for C, Rust, Zig, Go, V, Bend, COBOL, Rattle, Assembly, and WGSL while providing full `run` and quotient Clifford algebras over `Real`. It imports `clifford.muro` and `real-comp.muro`.

- **Real setoid and quotient instances (`DyadicCl3`, `QDyadCl3`, `RealCl3`, `RealCl3Diag`, `RealQ`, `RealQCl3`):** Instantiates `CommRingOps` and `CommRingLaws` on `(Dyadic, EqDyad)` (`dyadCommRingOps`, `dyadCommRingLaws`, `DyadicCl3`), `(QDyad, QDyadPathEq)` (`qdyadCommRingOps`, `qdyadCommRingLaws`, `QDyadCl3`), the total Cauchy real setoid `(Real, EqCauchy)` (`realCommRingOps`, `realCommRingLaws`, Euclidean `RealCl3`, blade quotient `RealMVQ`, and arbitrary diagonal signature `RealCl3Diag`), and the walled quotient `(RealQ, RealQPathEq)` (`RealQ := RQ Real EqCauchy`, `realqCommRingSpec`, `realqPathCommRingOps`, `realqPathCommRingLaws`, `RealQCl3`, `realqCl3Equiv`), together with the homomorphic quotient bridge `realQToQReal : RealQ → QReal` (`RealCauchyRingBridgeSpec`, `realCauchyBridge-cls-to-units`, `realCauchyRingBridge`).
- **Computable `Real` multivector `run` layer (`RealVec3`, `RealDiag`, `RealMV`):** Exports pure-`run` 3D real vectors, diagonal signatures (`realDiagCl30`, `realDiagCl21`, `realDiagCl12`, `realDiagCl03`, `realDiagDeg201`), and 8-blade real multivectors (`realMvAdd`, `realMvNeg`, `realMvSub`, `realMvScale`, `realMvMul`, `realMvMulDiag`, `realMvGradeInv`, `realMvRev`, `realMvVecNormSq`, `realMvVecNormSqDiag`, `realMvApproxBlade`, `realMvSeqBlade`), with formally proved `Cauchy` preservation (`realMvMulDiag-cauchy`, `realMvMul-cauchy`, `realMvVecNormSqDiag-cauchy`) and associativity modulo `EqReal` on `RealMVCauchy` multivectors (`realMvMul-assoc-eqReal`).
- **Universal property, equivalence, quotient-tower `run` agreement, and sanity specs:** Formally proves `realCl3Rec` and the stacked universal property `RealCl3UniversalSpec` / `realCl3Universal` (with algebra-homomorphism hypotheses restricted to `Cauchy` scalars and `RealVec3Cauchy` vectors), two-sided equivalence `realClToBlade : RealCl3 → RealMVQ` and `realBladeToCl : RealMVQ → RealCl3` (`RealCl3EquivSpec` / `realCl3Equiv`), predicate and equation transport theorems, quotient-tower agreement between quotient operations and concrete `run` operations `realMvAdd`, `realMvScale`, `realMvMul`, and `realMvMulDiag` on `RealMVCauchy` inputs (`realCl3RunAddAgree`, `realCl3RunScaleAgree`, `realCl3RunMulAgree`, `realCl3DiagRunMulAgree`), and stacked sanity specs (`RealCl3GradeInvSpec`, `RealCl3RevSpec`, `realClPolarization`, `realClBasis-anticomm`, `RealCl3VecNormSpec`).

`examples/clifford_reals.muro` imports `std:clifford-reals.muro`, demonstrates `certifiedRealCl3Mul` across the wall, and evaluates irrational `sqrt(2)` vectors in Euclidean `Cl(3,0)` (`(sqrt(2) * e1 + e2)^2` bracketed around `3`) and Minkowski `Cl(2,1)` (`(e1 + e2 + sqrt(2) * e3)^2` null lightcone vector bracketed around `0`), emitting cleanly across Elixir, Python, JavaScript, Lean, Haskell, and the equation backends. Check on disk with `mix muro.check lib/muro/std/clifford-reals.muro`. Import it with `import "std:clifford-reals.muro"`. See [Reals](reals.md).

## le.muro

`Le` is ≤ on `Nat`. It is `spec`, and it computes: `Unit` when the inequality holds, `Empty` when it does not. A closed inequality is `tt`. A false one is eliminated with `matchEmpty`.

`le-refl` and `le-trans` are evidence. `max`, `min`, and `minus` are `run`. `minus m n` is truncated subtraction: `0` when `n` is larger. `le-max-left` is `m ≤ max m n`. `le-max-right` is `n ≤ max m n`. `max-mono-left` and `max-mono-right` are monotonicity in each argument. `le-min-left` is `min m n ≤ m`. `le-min-right` is `min m n ≤ n`. `minus-le-zero` is `minus m n ≡ 0` when `m ≤ n`. `le-plus-left` is `a ≤ plus a b`. `le-plus-right` is `b ≤ plus a b`. `plus-mono-left` is `plus a c ≤ plus b c` when `a ≤ b`. `plus-mono-right` is `plus c a ≤ plus c b` when `a ≤ b`.

In emitted Elixir, `max`, `min`, and `minus` are the integer operations they compute, and so is `compare` from `ord.muro` ([Emit](emit.md#how-values-look)). A closed application of each of them reduces as that integer in the checker.

## list.muro

`List`, with `nil` and `cons`. It imports `maybe.muro`.

`Elem` is a `spec` predicate, not an indexed family. At `nil` it is `Empty`. At `cons` it is `Or` of head-equality and tail membership. `Or` is the sum in this book, with `yes` and `no`.

`length` and `lookup` are `run`. `lookup` returns `Maybe`: `nothing` past the end, `just` the element at a numeral index. Recursion is on the list. `ones2` is two successors.

Evidence: `length-ones2`, `length-nil`, `length-cons`, `lookup-nil`, `lookup-zero`, `lookup-suc`, `elem-here`, `elem-there`, `elem-nil`, and `elem-length`. `elem-nil` is the `Empty` that `Elem` computes at `nil`. `elem-length` says a list that has an element has length at least one, by the local `spec` `Le-list`, so this book does not import `le.muro`.

## maybe.muro

`Maybe`, with `nothing` and `just`. It imports `bool.muro`.

`fromMaybe`, `isJust`, and `isNothing` are `run`. `isNothing` is `not (isJust A m)`. The type argument is erased.

Evidence: `fromMaybe-nothing`, `fromMaybe-just`, `isJust-nothing`, `isJust-just`, and `fromJust1`.

## ord.muro

`Ordering`, with `lt`, `eq`, and `gt`. It imports `le.muro`.

`compare` is `run` on `Nat`. `CompareAt m n o` says what that result means: `lt` is `Le (suc m) n`, `eq` is `{m ≡ n : Nat}`, and `gt` is `Le (suc n) m`. `compare-sound` inhabits `CompareAt m n (compare m n)`. `lift-compare` carries a result at `p` and `q` to their successors, and the `eq` arm uses `cong` from the prelude.

`compare-lex` is `run` on `Nat × Nat`. The first components are compared first. The second components are compared only when that ordering is `eq`. `lex-step` is evidence: the first ordering wins, unless it is `eq`, in which case the second decides. `compare-lex` inlines that match, so the second comparison is not an argument of a call. `LexAt` says what that pair result means, given the ordering of the first components, and `lex-sound` inhabits it. `LexSide` and `LexGt` are the two sides of that statement. Each of them matches the ordering already in hand.

## path.muro

Dependent paths `{a ≡ b : (i : I) → A}` over the interval `I`, constructive function extensionality, propositional truncation `Trunc A`, discrete `isSet` / Kraus-Hedberg theorems, and walled set-quotients `Quot A R`, with no axioms. `isProp`, `isContr`, `isSet`, `hasPropPaths`, and `NatCode` are `spec`; everything else in the book is `evidence`, and emit drops all of it.

`reflP` is the constant path `λ (_ : I) → x`. `congP` applies an affine function `f : A → B` along a path with `λ (i : I) → f (p @ i)`. `idToPath` turns a propositional identity `{x ≡ y : A}` into a path `{x ≡ y : (_ : I) → A}` by `rewrite`.

`funext` and `funextD` turn a pointwise family of paths `Π (x : A) → {f x ≡ g x : (_ : I) → B x}` into a path `{(λ (x : A) → f x) ≡ (λ (x : A) → g x) : (_ : I) → Π (x : A) → B x}` by `λ (i : I) → λ (x : A) → h x @ i`. The endpoints are η-expanded because `Π` has no judgmental η rule. `happly` and `happlyD` evaluate a path `{f ≡ g : (_ : I) → Π (x : A) → B x}` at an argument `x` (`λ (i : I) → (p @ i) x`). `symP` and `transP` invert and compose paths over any small type `A : Type` via connection-free Cartesian `hcom`; `symP_refl`, `transP_refl_r`, and `transP_sym_r` build the reflexivity-inversion, right-unit, and right-inverse 2-paths; `shiftP`, `singlPath`, and `shiftP_inv` give left-refl shifting, dependent singleton contraction, and shift involution; `pairPath` and `pairPath2` lift paths and 2-paths across `A × B`; and `congP2`, `funext2`, `symP2`, and `transP2` operate on 2-paths (`{p ≡ q : (_ : I) → {x ≡ y : (_ : I) → A}}`). `isProp B` is `Π (x : B) → Π (y : B) → {x ≡ y : (_ : I) → B}`, `isContr B` is `B × isProp B`, and `isSet B` is `Π (x : B) → Π (y : B) → Π (p : {x ≡ y : (_ : I) → B}) → Π (q : {x ≡ y : (_ : I) → B}) → {(λ (i : I) → p @ i) ≡ (λ (i : I) → q @ i) : (_ : I) → {x ≡ y : (_ : I) → B}}`. `emptyIsProp`, `unitIsProp`, and `truncIsProp` witness propositionality of `Empty`, `Unit`, and `Trunc A` (via `tsquash`), `truncEmpty` eliminates `Trunc Empty → Empty`, `truncMap`, `truncBind`, `truncJoin`, and `truncPair` provide functoriality, monadic bind/join, and product pairing on `Trunc` via `trec`, `propIsSet`, `emptyIsSet`, `unitIsSet`, and `truncIsSet` show that propositions, `Empty`, `Unit`, and `Trunc A` are sets, `constPathAt`, `constPathIsSet`, `truncPathIsSet`, and `liveDecodeIsSet` (`applyEncode`, `applyCProp`, `applyDecode`) prove Kraus's constant path endomorphism theorem, `Trunc`-factorized set characterization, and live-argument encode-decode `isSet` polymorphically for any `-A : Type`, `natZeroNeqSuc` and `natSucNeqZero` witness `0 ≠ suc b` and `suc b ≠ 0` along paths via `pdiscr` and Cartesian `hcom` reversal, `natPred`, `natInjSucPath`, `NatCode`, `natCodeIsProp`, `natEncode`, `natDecode`, and `natIsSet` prove that `Nat` is a cubical set, and `retractPath`, `retractPathConst`, and `retractIsSet` transport `isSet` across retractions with path sections; and for walled set-quotients `Quot A R`, `quotEqPath`, `quotPathIsProp`, and `quotIsSet` wrap `qeq` and `qsquash`, `qrec`, `qrec_path`, and `qrec_qeq` provide non-dependent elimination into any set `C` together with its propositional computation 2-path on `qeq`, `quotMap` and `quotMap2` lift unary and binary relation-respecting maps across quotients, `quotIdMap` and `quotComposeMap` prove functorial identity and composition laws for `quotMap`, `quotActionMap`, `iterStep`, `quotIterComm`, `quotSpanIterStep`, `quotSpanIterAgree`, and `quotSpanObsAgree` lift action-indexed and iterated transitions across `Quot A R` and prove `n`-step quotient and `isSet`-valued observable agreement between two concrete implementations sharing a quotient specification, and `quotIndPath` and `quotIndPath2` eliminate one or two quotients into path equations `{g z ≡ k z : (_ : I) → D}` for any `hasPropPaths D` (including `Quot B S`) via dependent `qind` and Cartesian `hcom` without requiring `coe` on `Quot`. Propositional identity `{a ≡ b : A}` and `rewrite` remain unchanged (`rewrite` eliminates `{a ≡ b : A}`, not a path).

`examples/path_funext.muro` imports `std:path.muro` and derives an axiom-free extensional path (plus symmetry, round-trip composition, judgmental `coe` computations across functions, pairs, dependent paths, and `Trunc`, and `Trunc` functoriality, squashing, and set-level 2-paths) between two `run` implementations of doubling on `Nat`. `examples/path_quot_bag.muro` imports `std:pq.muro` and `std:path.muro`, defines finite multisets `Bag B := Quot (List B) (Perm B)` with `bagCons`, `bagTruncLength`, untruncated `bagLength` and `bagCountKey` (eliminating directly into `Nat` via `qrec` and `natIsSet`, with `bagLength-beta` and `bagCountKey-beta` holding by `refl`), and `bagAppend`, proves `bagAppend-nil-r`, `bagAppend-assoc`, and `bagAppend-comm` by dependent `qind`, lifts priority-queue permutation theorems (`insert-perm`, `merge-perm`, `insert-deleteMin-perm`) to multiset and untruncated `Nat` equations (`pq-insert-bag`, `pq-merge-bag`, `pq-merge-bag-comm`, `pq-merge-bagLength`, `pq-insert-bagCountKey`, `InsertDeleteMinBagCount`, `pq-insert-deleteMin-bagCountKey`), and derives discrete `isSet` proofs for algebraic data types (`boolIsSet` via `retractIsSet` onto `Nat`, and `listNatIsSet` via inductive encode-decode and `liveDecodeIsSet`). `examples/path_quot_tower.muro` imports `std:list.muro` and `std:path.muro`, factors two first-order `run` implementations (an unsorted work queue with adjacent-swap reordering `runWorkQueue` and a compacted `Nat` accumulator `runAcc`) through one shared walled quotient specification `LoadQuot := Quot (List Nat) SameLoad` with untruncated observable `qLoad : LoadQuot → Nat`, proves `qStep-id-law`, `qStep-comp-law`, `workQueue-acc-quot-agree`, and `workQueue-acc-load-agree` via `quotIdMap`, `quotComposeMap`, `quotSpanIterAgree`, and `quotSpanObsAgree`, and passes the erased proof across the wall into `migratedTotalLoad` (emitting cleanly across runtime backends with zero proof residue). `examples/quotient_algebra.muro` imports `std:path.muro` and demonstrates both surface `quotient` declarations ([Grammar](grammar.md#surface-quotients)): Form A (`quotient Mod2 := Nat / SameParity`) and Form B (`quotient BagH (B : Type) : Type where ...` and `quotient CMon : Type where ...`), with definitional `refl` beta on `Mod2-rec`, `BagH-rec`, and `CMon-rec`, algebraic path induction via `CMon-elimPath`, and an erased `CMon` reordering proof consumed by `batchSum`. Check on disk with `mix muro.check lib/muro/std/path.muro`. Import it with `import "std:path.muro"`.

## pq.muro

A proved min-priority queue, represented as a left-child right-sibling pairing heap. It imports `list.muro` and `ord.muro`. Priority keys are `Nat`, ordered by `Le` and `compare`, paired with a polymorphic payload `A`. Every `run` definition is first-order and structurally recursive, with no axioms.

`Entry A` has `entry`, pairing a reusable `Nat` key with a payload `A`. `PQ A` has `pqEmpty` and `pqNode` (key, payload, child forest, right sibling). `empty`, `isEmpty`, `merge`, `insert`, `findMin`, `deleteMin`, `popMin`, `size`, `toList`, `entryKey`, and `entryVal` are `run`. `pq-append`, `linkNodes`, and `mergePairs` are `run internal`. `findMin` returns `Maybe (Entry A)` (`nothing` on an empty queue), `deleteMin` returns `PQ A` (`pqEmpty` on an empty queue), and `popMin` returns `Maybe (Entry A × PQ A)`.

`AllGe`, `ForestInv`, and `PQInv` are the `spec` heap invariants: a valid queue (`PQInv`) is either `pqEmpty` or a single root tree whose right sibling is `pqEmpty`, whose child forest has every key at least the root key (`AllGe`), and whose children satisfy `ForestInv`. `Perm` is an impredicative `spec` permutation relation on `List B` (closed under `perm-nil`, `perm-skip`, `perm-swap`, and `perm-trans`) that works for any payload type `B`. `countKey` is proof-only key multiplicity on `List (Entry A)`.

Evidence checked by `muro check`:

- Heap invariant preservation: `empty-inv`, `linkNodes-inv`, `merge-inv`, `insert-inv`, `mergePairs-inv`, and `deleteMin-inv`.
- Minimum property (for a queue satisfying `PQInv`): `findMin-min` (on `nothing`, `toList A q ≡ nil`; on `just minE`, `minE` is an `Elem` of `toList A q` and `Le (entryKey A minE) (entryKey A e)` for every `e` in `toList A q`), `findMin-le`, `findMin-insert-le` (after `insert`, `findMin` is `just minE` with key `Le` the inserted key and every key already in `q`), and `findMin-le-deleteMin` (every entry remaining after `deleteMin` has key at least the removed minimum).
- Permutation and multiset preservation: `perm-refl`, `perm-sym`, `perm-elem`, `perm-length`, `perm-countKey`, `linkNodes-perm`, `merge-perm`, `insert-perm`, `mergePairs-perm`, `deleteMin-perm`, `insert-deleteMin-perm` (after `insert`, `findMin` is `just minE` and `cons minE (toList A (deleteMin A (insert A k v q)))` is a `Perm` of `cons (entry k v) (toList A q)`), `insert-deleteMin-countKey` (key-multiplicity equality for every probed key `x`), and `popMin-spec` (combining `PQInv`, `Perm`, `Elem`, and minimum `Le` for `popMin`).
- Size and emptiness: `size-toList`, `insert-size`, `merge-size`, `deleteMin-size`, `insert-deleteMin-size`, `isEmpty-empty`, `isEmpty-insert`, `isEmpty-spec`, `entryKey-entry`, and `entryVal-entry`.
- Closed equations on `pq-sample` (containing duplicate keys with distinct payloads): `pq-empty-findMin`, `pq-empty-deleteMin`, `pq-sample-size`, `pq-sample-countKey1`, `pq-sample-min1` through `pq-sample-min4`, `pq-sample-done`, `pq-sample-isEmpty-false`, `pq-sample-isEmpty-true`, and `pq-sample-merge`.

Amortized running time is not proved; only the heap invariant, minimum, permutation, key-count, size, and emptiness properties above are proved.

Check on disk with `mix muro.check lib/muro/std/pq.muro`. Import it with `import "std:pq.muro"`.

## suc_bin.muro

A binary successor beside inductive `Nat`. It imports `list.muro`. Machine integers (`U8`, `U32`, `U64`, `I64`) are fixed-width residues and do not replace this book ([Machine numbers](machine.md)).

`Bit` is `O` and `I`. A `List Bit` is a numeral, least significant bit first. Leading zeros are allowed. The empty list is zero.

`sucBit`, `sucBits`, and `sucBin` are a Mealy machine: the carry is the state, and `sucBin` starts at `I`. `fromBits` reads a bit list as a `Nat`. `toBits n` is `n` applications of `sucBin` from `nil`. `double` is `run internal`, the place-value shift `fromBits` needs. No host integer is used, and there is no fixed width.

Evidence: `sucBits-id`, `sucBin-step`, `fromBits-toBits`, `sucBin-corresp` (`fromBits (sucBin (toBits n)) ≡ suc n`), `suc-11` (the bits of 11 step to the bits of 12), `bits11-nat`, and `suc-11-nat`.

Check on disk with `mix muro.check lib/muro/std/suc_bin.muro`. Import it with `import "std:suc_bin.muro"`.

## word.muro

Unsigned checked arithmetic agrees with Nat. It imports `le.muro`, and `minus` is that book's truncated subtraction. `times`, `quot`, `rem`, `quotGo`, and `remGo` are `run internal` here. `times` is the product. `quot n 0` and `rem n 0` are `0`. On `suc d` they are the quotient and the remainder, and `quotGo` and `remGo` are the steps. `wlink` accepts `plus`, `minus`, `times`, and `Le` only as these definitions. A different binding is refused. `I64` is outside this book: `toNat` of −1 is 2^64−1. A closed application of `times`, `quot`, and `rem` reduces as an integer in the checker, by the same pins as the emitted operation, and only when `plus`, `quotGo`, and `remGo` are those pinned definitions ([Emit](emit.md#how-values-look)).

For `U8`, `U32`, and `U64`, and for `addc`, `subc`, and `mulc`, the book gives three lemmas. The body of each is `wlink`.

- `addc-val-u64`, and the `u8` and `u32` twins, with `subc-val-*` and `mulc-val-*`, say `toNat` of the payload is `plus`, `minus`, or `times` of the two `toNat`s.
- `addc-fit-*` and `mulc-fit-*` say that `wsome` gives `Le` of the successor of that Nat result below the modulus. `subc-fit-*` says `Le (toNat b) (toNat a)`.
- `addc-some-*` and `mulc-some-*` turn that bound into `wsome` of `toU8`, `toU32`, or `toU64` of the Nat result. `subc-some-*` turns `Le (toNat b) (toNat a)` into `wsome` of `toUk` of `minus`.

A closed equation is still `refl`. `boundary-u64` is `addc` of `toU64 4294967295` and 1, `wsome` of `toU64 4294967296`. `boundary-u32` is that pair at `U32`, and it is `wnone`. `boundary-mul` is `mulc` of `toU64 4294967296` with itself, and it is `wnone`.

`wlaw` is the evidence that wrapping `addi`, `muli`, `andi`, `ori`, and `xori` are associative, commutative, and unital at `U8`, `U32`, `U64`, and `I64`. It takes no argument. The goal is the equation, matched as written. `std:gpu.muro` builds the `U32` monoids `add32`, `mul32`, `and32`, `or32`, and `xor32`, and the `U8` monoids `add8`, `mul8`, `and8`, `or8`, and `xor8`, from it.

`cup` and `lid` are `run internal` `U8` amounts, 200 and 50. `cup-bound` is the fit of their sum, and `cup-sum` cites `addc-some-u8`. `coffee`, `tip`, and `tax` are `run internal` `U64` amounts, 100, 25, and 10. `line` is evidence: the checked sum of coffee and tip. `line-nat` cites `addc-val-u64` for that Nat total. `subtotal` is the `run internal` closed word 125. `bill` is evidence: it adds tax under the fit, and `bill-nat` cites `addc-val-u64` again. A generated module does not export these amounts. `times`, `quot`, and `rem` stay `run internal`.

Check on disk with `mix muro.check lib/muro/std/word.muro`. Import it with `import "std:word.muro"`. See [Machine numbers](machine.md).

## ct.muro

Branch-free compare-exchange on `U8`, `U32`, `U64`, and `I64`, and Batcher odd-even mergesort of 2, 4, and 8 `U32` lanes. It imports nothing. Every `run` is first-order. There are no axioms.

The language has no `I16`, `U16`, `I32`, or `F64`. `fmin` and `fmax` exist for `F32`. This book does not wrap them. The C, Rust, Zig, and assembly emitters refuse an `F32` operator, and a wrapper here would refuse the whole book on those backends. `F32` has no float laws in the checker, and NaN is not specified.

`ctGtBitU8`, `ctGtBitU32`, and `ctGtBitU64` return 1 when the first word is greater and 0 otherwise, including when the words are equal. `ctGtBitI64` flips the sign bit of each `I64` and uses `ctGtBitU64`, so the arithmetic right shift of `I64` is not used. `ctMaskU8`, `ctMaskU32`, and `ctMaskU64` are `subi` of zero and the condition. `ctMaskI64` reads that `U64` pattern as `I64`. Of 0 the mask is 0. Of 1 it is the all-ones word. `ctSelect` returns the first value when the condition is 1 and the second when it is 0. `ctMin` and `ctMax` are that select on the greater-than bit. `ctCswap` returns an unboxed pair ordered `(min, max)`. The condition is a boolean only when it is 0 or 1. Another word is not that mask.

These runs are arithmetic and bitwise operations. They do not `match` on `WBool`. Each shift amount in the book is a closed numeral below the width. C, Rust, and Zig emit that shift as the host operator and do not emit a width test ([Machine numbers](machine.md)). Assembly already lowers a closed shift with no conditional branch. The test suite inspects the emitted text and compares values with ordinary host ordering on every `U8` pair, on boundary pairs of the wider words, and on these networks. It also runs a sample of those values from the assembly image. That inspection is not a theorem. The comparison is not a proof of the 0-1 principle. CPU time is not measured. The Elixir image calls the same word operations and is not claimed to be branch-free. There is no secret-tracking rule and no SIMD lowering.

`SwapU8`, `SwapU32`, `SwapU64`, and `SwapI64` are the unboxed pairs. `V4` and `V8` are the unboxed lanes. `sort2` is `ctCswapU32`. `sort4` and `sort8` are 5 and 19 compare-exchanges. The steps are `run internal`. Each step swaps two named fields. There is no index expression, so there is no separate in-bounds lemma.

`sort2-is-cswap` is `{sort2 a b ≡ ctCswapU32 a b}` for every `U32`. That equation is definitional. It does not say the result is sorted. `sort2-01-*`, `sort4-01-*`, and `sort8-01-*` are every input whose lanes are 0 or 1. The suffix lists the lanes from the left. Each equation is the sorted vector of those same bits, so for that input it is both sortedness and multiset preservation. `ctMinU32-3-1`, `ctMaxU32-3-1`, `ctMinU8-255-1`, `ctMinU64-hi`, `ctMinI64-neg`, `ctMinI64-min`, `ctMaxI64-min`, `ctCswapU32-3-1`, `ctCswapI64-1-neg`, and the mask, select, and greater-than equations beside them are closed examples. `sort4-rev`, `sort4-dup`, `sort8-rev`, and `sort8-bounds` are closed non-boolean vectors, including `U32` 0 and `U32` 4294967295.

Not proved: the 0-1 principle, an open equation such as `ctMin a b` equals the mathematical minimum for every `a` and `b`, any other width or length, secret flow, and CPU timing. Word laws do not rewrite a variable under `shri`, so those open equations do not reduce.

Check on disk with `mix muro.check lib/muro/std/ct.muro`. Import it with `import "std:ct.muro"`. See [Machine numbers](machine.md).

## gpu.muro

`Fin n` and `Vec A n`. `fzero` and `fsuc` build a `Fin`. `vnil` and `vcons` build a `Vec`. `vlookup` reads a lane. `fin32` is that lane as a `U32`, which the WGSL backend reads as the dispatch id.

`gmap`, `gzip`, `ggen`, and `greduce` are structural recursion and stay polymorphic. `ggather` and `gscan` copy a `U32`. `ggatherf` copies an `F32`. `gscan8` copies a `U8`. `gfold2` copies an `F32` and folds both vectors once per output lane, in order. `--backend wgsl` lowers `gfold2` to a WGSL compute loop, and the C, Rust, Zig, JavaScript, Go, and Elixir backends lower it to nested CPU loops with the same `j` order and `Muro.F32` bit semantics. An abstract element is not copyable, so those five name the element. `gscatter` is not in the book: an injective write does not fill every slot. `Monoid A` carries an operation, an identity, and erased associativity and identity evidence. `add32`, `mul32`, `and32`, `or32`, and `xor32` are the `U32` monoids. `add8`, `mul8`, `and8`, `or8`, and `xor8` are the `U8` monoids. Each cites `wlaw`. The device session is `device`: send a length, send a length, send launch, receive the wait, receive the read, send free.

Check on disk with `mix muro.check lib/muro/std/gpu.muro`. Import it with `import "std:gpu.muro"`. See [GPU](gpu.md).

## kernel.muro

Memory spaces, execution ranks, tile divisibility, and the kernel combinators. It imports `gpu.muro`. The combinators in this file are the `std:gpu.muro` combinators other than `gfold2`. `gfold2` stays in `gpu.muro`.

`Space` is `global`, `shared`, and `reg`. `Rank` is `grid`, `block`, `subgroup`, and `lane`. `Below inner outer` is `Unit` when `inner` is strictly inside `outer`, along `lane` inside `subgroup` inside `block` inside `grid`, and `Empty` otherwise. `block-below-grid`, `subgroup-below-block`, `subgroup-below-grid`, `lane-below-subgroup`, `lane-below-block`, and `lane-below-grid` are `tt`. `rank-irrefl` says a rank is not below itself.

`Resident s r` is `Unit` for `global` at `grid`, `shared` at `block`, and `reg` at `lane`, and `Empty` for every other pair. `global-at-grid`, `shared-at-block`, and `reg-at-lane` are `tt`. `subgroup-unplaced` says a subgroup is resident in none of the three spaces.

`View A s n` is `as-view` of a `Vec A n`. `Place A s` is `in-global` of a vector, `in-shared` of a vector, or `in-reg` of one value. The emitter refuses both as `not a combinator kernel`. `as-view-of`, `view-vec`, `as-global`, `as-shared`, and `as-reg` are those runs. `global` is the storage buffer the fragment already writes. `shared` and `reg` are not allocated from a `Place`. Reduce and scan already use workgroup memory. This book does not send a `Place` there.

`Div w n` says `n` is a whole number of tiles of width `w`. `dzero` is the empty length. `dstep` adds one tile. `block-lanes` is `64`, and `block-lanes-64` is `{block-lanes ≡ 64 : Nat}`. `div-block-0`, `div-block-1`, `div-block-2`, and `div-block-4` are `Div 64` of `0`, `64`, `128`, and `256`. The shaders print `@workgroup_size(64)`. That is the numeral and the shader text. It is not a proof about WGSL syntax.

`Cell w q` is `cell` of a tile `Fin q` and an offset `Fin w`. `cell-offset` and `cell-tile` are those fields. `cell-offset-inj` and `cell-tile-inj` say equal cells have the same offset and the same tile. The book does not give a bijection with `Fin` of `times w q`.

`writes n i` is `i`. `writes-covers` is that equation. `writes-at-most-one` reduces to `{i ≡ j}`. Lane `i` writes slot `i`. That is the write map an element kernel and a scan use. It is checker evidence. `agda/Muro/Gpu.agda` is unchanged.

`kmap`, `kzip`, `kgen`, `kgather`, `kgatherf`, `kreduce`, `kscan`, and `kscan8` apply the combinators of the same names in `gpu.muro`. `kmap-is-gmap` is `refl` at `U32` with `addi x 1`, and `ksum-is-greduce` and `kprefixes-is-gscan` are `refl` at `U32` and `add32`. `fin-zero` and `fin-suc` are `refl`: `fin32` of `fzero` is `toU32 0`, and `fin32` of `fsuc` is `addi` of `toU32 1` and `fin32` of the tail.

`kpipe` is one map of `f (g x)`. Both functions stay parameters, so the run is `non-scalar body is outside the U32 fragment`. `kreduce-aligned` takes a live width and an erased `Div w n` and reduces. The monoid stays abstract, so that run is the same refusal. The erased witness is not a premise of a shader.

`ksum` is `kreduce` on `add32`. `kprod` is `kzip` of `muli`. `kdot` is `ksum` of `kprod`, and `kdot-split` is `refl`. The nested call is `non-scalar body is outside the U32 fragment`. `kmatvec2` is one zip: each lane is `addi` of `muli a x0` and `muli b x1`. `kmatvec2-zip` is `refl`. It is a width-2 zip. `sq32` is `muli x x` on a reusable `U32`. `ksq` maps an affine call of `sq32`. The mapped arrow takes its element once, so the square is the helper. `sq32` is `not a combinator kernel`, and a kernel that calls it inlines the multiply. `kscale` maps `muli x inv`. `krms` is `kscale` of `ksq`. Those are two maps, so `krms` is `non-scalar body is outside the U32 fragment`. `kswiglu` is `kzip` of `muli`, and `kswiglu-zip` is `refl`. `kprefixes` is `kscan` on `add32`.

Check on disk with `mix muro.check lib/muro/std/kernel.muro`. Import it with `import "std:kernel.muro"`. See [GPU](gpu.md).

## classical.muro

Excluded middle at `Type`, as an evidence axiom. `LEM` has no body:

```
axiom LEM : evidence Π (P : Type) → (P ⊎ (P → Empty))
```

`dne` is proved from `LEM`: match on `LEM P`, return the witness from `left`, and `matchEmpty` the contradiction in `right`. The book declares `Either`, `left`, and `right`, because the sum is not in the prelude. A book that imports it uses those names and does not declare them again. Choice and Markov's principle are not declared. `LEM` is not a proof of excluded middle. Agda does not postulate it.

```
import "std:classical.muro"
```

That import is the id `std:classical.muro`. It is the same book from a Hex package, from the self-contained executable, and from a checkout. There is no relative path and no manifest entry.

A `spec` or an `evidence` definition may depend on `LEM`. A `run` or a `run internal` that reaches an axiom is refused and is not emitted. The lines `mix muro.check` prints, and the refusal, are in [The wall](wall.md#axioms).

Check the embedded book on disk with `mix muro.check lib/muro/std/classical.muro`. That check prints `dne: depends on classical.LEM`, because `dne` is declared in the file being checked. A file that imports `std:classical.muro` and does not mention `LEM` or `dne` prints no such line.

`examples/classical.muro` imports the book. `excluded` is `LEM`, `from_neg` is `dne`, and `zero` is a `run` that mentions neither. `examples/drinker.muro` is the drinker paradox on that import. `D` is a domain, `Drinks` a predicate, and `someone` an inhabitant of `D`. `All` is the proposition that everyone drinks. `from_all` and `to_all` identify `All` with `Π (y : D) → Drinks y`. Those binders are hypotheses, not axioms: a written `Π` is not an evidence term, so `LEM` cannot take the quantifier itself. A predicate family `Π (_ : A) → Type` is not a valid data parameter, so a polymorphic dependent pair over an arbitrary predicate cannot be declared. A witness type on a closed domain does check. The existence here is the elimination form, every consequence of such an element, so the theorem is for an arbitrary `D` and `Drinks`. `LEM` is the only axiom. The proof matches `LEM` at `All` and does not choose the element. Checking the file prints `counterexample`, `drinker`, and `dne`, each `depends on classical.LEM`. `zero` does not mention the theorem. It is silent, and it is emitted.

The computable `Real` and classical `CReal` books are [`real-comp.muro`](#real-compmuro) and [`real-class.muro`](#real-classmuro); see [Reals](reals.md). `examples/real_hybrid.muro` imports both books. `examples/real_proj.muro` and `examples/exact_reals.muro` are standalone evidence and interval-enclosure examples.

## real-comp.muro

Signed integers `Int` (`mkInt pos neg`), signed dyadics `Dyadic` (`dyadic num exp`, denoting `(pos - neg) / 2^exp`), computable Cauchy reals `Real` (`mk seq mod`), precision-parameterized comparison `compare` returning `Near` (`lt`, `gt`, `close`), total `sqrt` taking an erased constructive `Nonneg` witness, and the walled set-quotients `QDyad := Quot Dyadic EqDyad` and `QReal := Quot Real EqReal`. It imports `le.muro` and `path.muro` and has zero axioms.

`ofDyadic`, `zeroR`, `oneR`, `regReal`, `neg`, `add`, `sub`, `doubleReal`, `boundExp`, `mul`, `compare`, and `sqrt` are `run`. `Cauchy`, `EqReal`, `EqCauchy`, and `Nonneg` are `spec`. Constructive `evidence` formally proves `ofDyadic-cauchy`, `neg-cauchy`, `add-cauchy`, `sub-cauchy`, `dyadCeilExp-bound`, `mul-cauchy`, `eqReal-refl`, `eqReal-sym`, `eqReal-trans` (requiring `Cauchy` hypotheses, via `dAbsDiff-tri` and `leDyad-from-slack`), all Cauchy real commutative-ring laws under `EqReal`, canonical Cauchy regularization `canonReal` (`canonReal-cauchy`, `canonReal-id-eqReal`) and the total commutative-ring setoid `(Real, EqCauchy)` agreeing with `(Real, EqReal)` and `(neg, add, mul)` on all `Cauchy` reals, `compare-lt-sound`, `compare-gt-sound` (sample separation at index `e + 2`, not a limit theorem), the full commutative-ring laws on `Dyadic` (`dMul-assoc`, `dMul-dist-l`, `dMul-dist-r`) and path laws on `QDyad` (`qdNeg-invol`, `qdAdd-comm`, `qdAdd-assoc`, `qdAdd-zero-l`, `qdAdd-neg-l`, `qdMul-comm`, `qdMul-assoc`, `qdMul-one-l`, `qdMul-dist-l`, `qdMul-dist-r`), and the quotient laws on `QReal` (`qrReg-eq`, `qrNeg-invol`, `qrAdd-comm`, `qrAdd-neg-l`, `qrAdd-agree`, `qrAdd-cong-cls`). `mul` and `sqrt` store moduli. `sqrt-cauchy` is not proved.

Check on disk with `mix muro.check lib/muro/std/real-comp.muro`. Import it with `import "std:real-comp.muro"`. See [Reals](reals.md#computable-layer).

## real-class.muro

Classical Dedekind/Cauchy-complete reals `CReal` in `evidence` and `spec`, the classical irrational-power theorem, and the erased bridge from computable `Real` and `QReal` into `CReal`. It imports `classical.muro` and `real-comp.muro`.

`CReal`, `czero`, `cone`, `cadd`, `cmul`, `cneg`, `cinv`, `cle`, the ordered-field laws, elimination-form least-upper-bound completeness (`lub`, `lub_upper`, `lub_least`), `cpow` (`cpow_two`, `cpow_mul`), `RatProp` (`rat_to`, `rat_from`), and the bridge axioms (`embed`, `embed_ofDyadic_zero`, `embed_ofDyadic_one`, `add-agree`, `mul-agree`, `neg-agree`, `embed_eqReal`, `cRealHasPropPaths`) are `evidence` axioms. `csqrt2` is defined via `lub` (with `sqrt2_bnd`, `csqrt2_nonneg`, `csqrt2_sq`, `cint_sq_abs`, and `cnat_times_two_sq` proved directly from the ordered-field and `lub` axioms), `no_sqrt2_nat` and `csqrt2_irrational` prove the irrationality of `csqrt2` without postulating it, `irrational_power` proves `IrrationalPower` via `LEM`, and `cRealIsSet`, `sub-agree`, `double-agree`, and `embedQReal` (`embedQReal-beta`, `embedQReal-neg`) are derived in `evidence`. Every `run` that reaches any of these axioms is refused by the wall.

Check on disk with `mix muro.check lib/muro/std/real-class.muro`. Import it with `import "std:real-class.muro"`. See [Reals](reals.md#classical-layer).

## Examples

`examples/list.muro` and `examples/maybe.muro` import the library books and declare nothing of their own. `examples/sort.muro`, `examples/higher_order.muro`, and `examples/second_field.muro` import `std:list.muro`. Check a library book on disk with `mix muro.check lib/muro/std/le.muro`, or check an import from any directory:

```
import "std:bool.muro"

def n : run Bool := not false
```
