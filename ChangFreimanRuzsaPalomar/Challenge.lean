/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Chang's theorem

Chang's polynomial form of Freiman's theorem for finite sets of integers and for subsets of
`ZMod q` with `q` prime: for every `2 ≤ t`, a set with small doubling lies in a `t`-proper
generalized arithmetic progression of comparable size. Also the Bogolyubov–Ruzsa lemma, the first
step of its proof: for such a set `X`, the set `2 • X - 2 • X` contains a large proper generalized
arithmetic progression.

A convex progression in an abelian group `G` with lattice `M` has an `origin : G`, a homomorphism
`hom : M →+ G` and a compact convex set `body` containing `0` in the ambient space of `M`. Its
points are `origin + hom ℓ` with `ℓ : M` in `body`, and it is `t`-proper when `hom` is injective on
the lattice points of `t • body`. A generalized arithmetic progression `P : GAP ι G` has an origin,
steps `step i` and bounds `bound i` for `i : ι`. It is the convex progression with lattice `ι → ℤ`
in `ι → ℝ` whose homomorphism is `v ↦ ∑ i, v i • step i` and whose body is the box `0 ≤ x ≤ bound`.
Its points are `origin + ∑ i, w i • step i` with `w ≤ bound`, and it is `t`-proper when the points
of its multiple with origin `t • origin` and bound `t • bound` are distinct. The dimension of
`P : GAP (Fin d) G` is `d`.

The size of a progression `P` is `(P : Set G).ncard`, which is `0` for an infinite set. The upper
bounds on it are therefore stated together with `(P : Set G).ncard ≠ 0`, which says that `P` has
finitely many points and at least one.

The proofs are in `Solution.lean`.
-/

public section

open Finset Submodule
open scoped Pointwise

/-- A convex progression with lattice `M`: the set of the elements `origin + hom ℓ`, where `ℓ : M`
lies in the compact `K`-convex set `body` containing `0`. -/
structure ConvexProgression (K : Type*) {R V : Type*} [Semiring K] [PartialOrder K] [Semiring R]
    [AddCommMonoid V] [Module R V] [SMul K V] [TopologicalSpace V] (M : Submodule R V)
    (G : Type*) [AddCommGroup G] where
  /-- The base point. -/
  origin : G
  /-- The homomorphism from the lattice to `G`. -/
  hom : M →+ G
  /-- The compact convex set whose lattice points parametrize the progression. -/
  body : Set V
  /-- The body is convex. -/
  convex_body : Convex K body
  /-- The body is compact. -/
  isCompact_body : IsCompact body
  /-- The body contains `0`. -/
  zero_mem_body : 0 ∈ body

namespace ConvexProgression

variable {K R V G : Type*} [Semiring K] [PartialOrder K] [Semiring R] [AddCommMonoid V]
  [Module R V] [SMul K V] [TopologicalSpace V] {M : Submodule R V} [AddCommGroup G]

/-- The coefficients of `P`: the lattice points of its body, that is the `ℓ : M` in `P.body`. -/
@[expose]
def coeffs (P : ConvexProgression K M G) : Set M := {ℓ | (ℓ : V) ∈ P.body}

/-- An element `x` belongs to a convex progression `P` if `x = P.origin + P.hom ℓ` for some lattice
point `ℓ` of `P.body`. -/
instance : Membership G (ConvexProgression K M G) where
  mem P x := ∃ ℓ ∈ P.coeffs, P.origin + P.hom ℓ = x

/-- A convex progression is `t`-proper if `hom` is injective on the lattice points of
`t • body`. -/
@[expose]
def IsProper (t : K) (P : ConvexProgression K M G) : Prop :=
  Set.InjOn P.hom {ℓ : M | (ℓ : V) ∈ t • P.body}

end ConvexProgression

/-- A generalized arithmetic progression. Its points are the `origin + ∑ i, w i • step i` with
`w ≤ bound`. -/
structure GAP (ι G : Type*) where
  /-- The base point. -/
  origin : G
  /-- The steps. -/
  step : ι → G
  /-- The largest coefficient of each step. The length of the step `i` is `bound i + 1`. -/
  bound : ι → ℕ

namespace GAP

variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [AddCommGroup G]

/-- The homomorphism `(ι → ℤ) →+ G` that sends `v` to the integer linear combination
`∑ i, v i • P.step i` of the steps of `P`. -/
def stepsHom (P : GAP ι G) : (ι → ℤ) →+ G :=
  (Fintype.linearCombination ℤ P.step).toAddMonoidHom

/-- The convex progression of a GAP. Its homomorphism is `P.stepsHom` in the integer coordinates of
the standard lattice and its body is the box `Set.Icc 0 P.bound`. -/
@[expose]
noncomputable def toConvexProgression (P : GAP ι G) :
    ConvexProgression ℝ (span ℤ (Set.range (Pi.basisFun ℝ ι))) G where
  origin := P.origin
  hom := P.stepsHom.comp
    ((Pi.basisFun ℝ ι).restrictScalars ℤ).equivFun.toLinearMap.toAddMonoidHom
  body := Set.Icc 0 fun i ↦ (P.bound i : ℝ)
  convex_body := convex_Icc ..
  isCompact_body := isCompact_Icc
  zero_mem_body := Set.left_mem_Icc.2 fun _ ↦ Nat.cast_nonneg _

/-- The points of a progression are those of its convex progression. -/
instance : Membership G (GAP ι G) where
  mem P x := x ∈ P.toConvexProgression

/-- A GAP is `t`-proper if its convex progression is. -/
abbrev IsProper (t : ℝ) (P : GAP ι G) : Prop := P.toConvexProgression.IsProper t

/-- The set of points of a GAP. -/
@[expose, coe]
def pointSet (P : GAP ι G) : Set G := {x | x ∈ P}

instance : CoeTC (GAP ι G) (Set G) := ⟨pointSet⟩

end GAP

namespace ChangFreimanRuzsa

/-- **Bogolyubov–Ruzsa lemma** for sets of integers, with the bounds of Chang. If a finite nonempty
set `X` of integers satisfies `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, then `2 • X - 2 • X` contains a
proper generalized arithmetic progression `Q` of dimension at most
`3 * 10 ^ 5 * κ * (1 + Real.log κ)` with
`#X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set ℤ).ncard`. -/
theorem exists_proper_gap_subset_nsmul_sub_nsmul_dim_le_card_le' {κ : ℝ} (X : Finset ℤ)
    (hX : X.Nonempty) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) :
    ∃ (d : ℕ) (Q : GAP (Fin d) ℤ), Q.IsProper 1 ∧ (Q : Set ℤ) ⊆ (2 • X - 2 • X : Finset ℤ) ∧
      d ≤ 3 * 10 ^ 5 * κ * (1 + Real.log κ) ∧
      #X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set ℤ).ncard :=
  sorry

/-- **Bogolyubov–Ruzsa lemma** in `ZMod q` for a prime `q`, with the bounds of Chang. If a nonempty
set `X` satisfies `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, then `2 • X - 2 • X` contains a proper
generalized arithmetic progression `Q` of dimension at most `3 * 10 ^ 5 * κ * (1 + Real.log κ)`
with `#X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set (ZMod q)).ncard`. -/
theorem exists_proper_gap_zmod_subset_nsmul_sub_nsmul_dim_le_card_le' {q : ℕ} {κ : ℝ}
    (X : Finset (ZMod q)) (hq : q.Prime) (hX : X.Nonempty) (hκ : 2 ≤ κ)
    (hXX : #(X + X) ≤ κ * #X) :
    ∃ (d : ℕ) (Q : GAP (Fin d) (ZMod q)), Q.IsProper 1 ∧
      (Q : Set (ZMod q)) ⊆ (2 • X - 2 • X : Finset (ZMod q)) ∧
      d ≤ 3 * 10 ^ 5 * κ * (1 + Real.log κ) ∧
      #X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set (ZMod q)).ncard :=
  sorry

/-- **Chang's theorem** for sets of integers. Let `2 ≤ t`. A finite nonempty set `X` of integers
with `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, is contained in a `t`-proper generalized arithmetic
progression of dimension at most `2 * κ - 1` with at most
`Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_subset_dim_le_card_le' {t : ℕ} {κ : ℝ} (X : Finset ℤ) (hX : X.Nonempty)
    (ht : 2 ≤ t) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) :
    ∃ (d : ℕ) (P : GAP (Fin d) ℤ), P.IsProper t ∧ (X : Set ℤ) ⊆ P ∧
      d ≤ 2 * κ - 1 ∧ (P : Set ℤ).ncard ≠ 0 ∧
      (P : Set ℤ).ncard ≤
        Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X :=
  sorry

/-- **Chang's theorem** in `ZMod q` for a prime `q`. Let `2 ≤ t`. A set `X` with
`#(X + X) ≤ κ * #X`, where `2 ≤ κ`, with at least `7 * 10 ^ 7 * κ ^ 2` elements and with
`Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q`, is contained in a
`t`-proper generalized arithmetic progression of dimension at most `2 * κ - 1` with at most
`Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_zmod_subset_dim_le_card_le' {q t : ℕ} {κ : ℝ} (X : Finset (ZMod q))
    (hq : q.Prime) (ht : 2 ≤ t) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X)
    (hXlower : 7 * 10 ^ 7 * κ ^ 2 ≤ #X)
    (hXupper : Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q) :
    ∃ (d : ℕ) (Q : GAP (Fin d) (ZMod q)), Q.IsProper t ∧ (X : Set (ZMod q)) ⊆ Q ∧
      d ≤ 2 * κ - 1 ∧ (Q : Set (ZMod q)).ncard ≠ 0 ∧
      (Q : Set (ZMod q)).ncard ≤
        Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X :=
  sorry

/-- **Chang's theorem** for sets of integers, with the dimension bound of Green and Tao. Let
`2 ≤ t`. A finite set `X` of integers with `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, and with
`κ * (2 * κ - 1) ≤ ε * #X` is contained in a `t`-proper generalized arithmetic progression of
dimension at most `⌊κ - 1 + ε⌋₊` with at most
`Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_subset_dim_le_floor_card_le' {t : ℕ} {κ ε : ℝ} (X : Finset ℤ) (ht : 2 ≤ t)
    (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) (hXε : κ * (2 * κ - 1) ≤ ε * #X) :
    ∃ (d : ℕ) (P : GAP (Fin d) ℤ), P.IsProper t ∧ (X : Set ℤ) ⊆ P ∧
      d ≤ ⌊κ - 1 + ε⌋₊ ∧ (P : Set ℤ).ncard ≠ 0 ∧
      (P : Set ℤ).ncard ≤
        Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X :=
  sorry

/-- **Chang's theorem** in `ZMod q` for a prime `q`, with the dimension bound of Green and Tao. Let
`2 ≤ t`. A set `X` with `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, with at least `7 * 10 ^ 7 * κ ^ 2`
elements, with `Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q`
and with `κ * (2 * κ - 1) ≤ ε * #X` is contained in a `t`-proper generalized arithmetic progression
of dimension at most `⌊κ - 1 + ε⌋₊` with at most
`Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_zmod_subset_dim_le_floor_card_le' {q t : ℕ} {κ ε : ℝ}
    (X : Finset (ZMod q)) (hq : q.Prime) (ht : 2 ≤ t) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X)
    (hXlower : 7 * 10 ^ 7 * κ ^ 2 ≤ #X)
    (hXupper : Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q)
    (hXε : κ * (2 * κ - 1) ≤ ε * #X) :
    ∃ (d : ℕ) (Q : GAP (Fin d) (ZMod q)), Q.IsProper t ∧ (X : Set (ZMod q)) ⊆ Q ∧
      d ≤ ⌊κ - 1 + ε⌋₊ ∧ (Q : Set (ZMod q)).ncard ≠ 0 ∧
      (Q : Set (ZMod q)).ncard ≤
        Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X :=
  sorry

end ChangFreimanRuzsa
