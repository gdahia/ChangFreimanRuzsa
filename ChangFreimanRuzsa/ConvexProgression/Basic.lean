/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.ConvexProgression.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import AddCombi.Mathlib.Analysis.Convex.Star
import ChangFreimanRuzsa.GeometryOfNumbers.BalancedConvex

/-!
# Convex progressions with a balanced body

Let `P` be a convex progression whose lattice `M` is a finitely generated subgroup of a real vector
space. The properization of a progression keeps track of the number of points of `M` in the dilates
`a • P.body`. This file defines the set of these points and, for a balanced body, compares their
number with the number of points in `P.body`. It also defines the image of `P` under a linear map
of the ambient space whose kernel contains only relations of `P`, and the convex progression on a
smaller lattice with a dilated body.

## Main definitions

* `ConvexProgression.dilateCoeffs a P`: the lattice points of `a • P.body`.
* `ConvexProgression.map p P`: the convex progression with lattice `M.map p` and body `p '' P.body`
  and with the origin of `P`, for a linear map `p` that sends to `0` only relations of `P`.
* `ConvexProgression.restrict c g P`: the convex progression with origin `g` on a lattice `M' ≤ M`,
  with the homomorphism of `P` and the body `c • P.body`.

## Main statements

* `ConvexProgression.ncard_dilateCoeffs_le`: for a balanced body, `a • P.body` has at most
  `k ^ finrank ℤ M` times as many lattice points as `P.body` when `2 * a ≤ k`.
-/

public section

open Module
open scoped Pointwise

namespace ConvexProgression

open ChangFreimanRuzsa

variable {V W G : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {M : Submodule ℤ V}
  [AddCommGroup G] {P : ConvexProgression ℝ M G} {a b : ℝ}

/-! ### Lattice points of the dilates of the body -/

/-- The lattice points of `a • P.body`. -/
@[expose]
def dilateCoeffs (a : ℝ) (P : ConvexProgression ℝ M G) : Set M := {ℓ | (ℓ : V) ∈ a • P.body}

@[simp]
lemma mem_dilateCoeffs {ℓ : M} : ℓ ∈ P.dilateCoeffs a ↔ (ℓ : V) ∈ a • P.body := .rfl

@[simp]
lemma dilateCoeffs_one (P : ConvexProgression ℝ M G) : P.dilateCoeffs 1 = P.coeffs := by
  ext
  simp

lemma dilateCoeffs_mono (ha : 0 ≤ a) (hab : a ≤ b) : P.dilateCoeffs a ⊆ P.dilateCoeffs b :=
  fun _ hℓ ↦ (P.convex_body.starConvex P.zero_mem_body).smul_subset_smul ha hab hℓ

section Balanced

variable [Module.Finite ℤ M] (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite)
include hP hfin

lemma finite_dilateCoeffs (a : ℝ) : (P.dilateCoeffs a).Finite :=
  finite_setOf_mem_smul P.convex_body hP hfin a

/-- The dilate `a • P.body` has at most `k ^ finrank ℤ M` times as many lattice points as `P.body`
when `2 * a ≤ k`. -/
lemma ncard_dilateCoeffs_le {k : ℕ} (hk : k ≠ 0) (ha : 0 ≤ a) (hak : 2 * a ≤ k) :
    (P.dilateCoeffs a).ncard ≤ k ^ finrank ℤ M * P.coeffs.ncard :=
  ncard_setOf_mem_smul_le P.convex_body hP hfin hk ha hak

lemma ncard_dilateCoeffs_mono (ha : 0 ≤ a) (hab : a ≤ b) :
    (P.dilateCoeffs a).ncard ≤ (P.dilateCoeffs b).ncard :=
  Set.ncard_le_ncard (dilateCoeffs_mono ha hab) (finite_dilateCoeffs hP hfin b)

end Balanced

/-! ### Images -/

section Map

variable [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]

/-- The convex progression with lattice `M.map p`, body `p '' P.body` and the origin of `P`, where
`p` is a continuous linear map that sends to `0` only relations of `P`. Its homomorphism sends
`p ℓ` to `P.hom ℓ`. -/
@[expose, simps origin body]
noncomputable def map (p : V →ₗ[ℝ] W) (hp : Continuous p) (P : ConvexProgression ℝ M G)
    (h : ∀ ℓ : M, p ℓ = 0 → P.hom ℓ = 0) :
    ConvexProgression ℝ (M.map (p.restrictScalars ℤ)) G where
  origin := P.origin
  hom := ((p.restrictScalars ℤ).submoduleMap M).toAddMonoidHom.liftOfSurjective
    ((p.restrictScalars ℤ).submoduleMap_surjective M)
    ⟨P.hom, fun ℓ hℓ ↦ h ℓ (congr_arg Subtype.val hℓ)⟩
  body := p '' P.body
  convex_body := P.convex_body.linear_image p
  isCompact_body := P.isCompact_body.image hp
  zero_mem_body := ⟨0, P.zero_mem_body, map_zero p⟩

variable {p : V →ₗ[ℝ] W} (hp : Continuous p) (h : ∀ ℓ : M, p ℓ = 0 → P.hom ℓ = 0)

lemma map_hom_apply (ℓ : M) :
    (P.map p hp h).hom ((p.restrictScalars ℤ).submoduleMap M ℓ) = P.hom ℓ :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ ℓ

/-- The points of `P` are points of `P.map p`. -/
lemma mem_map_of_mem {x : G} (hx : x ∈ P) : x ∈ P.map p hp h := by
  obtain ⟨ℓ, hℓ, rfl⟩ := mem_def.1 hx
  exact mem_def.2 ⟨(p.restrictScalars ℤ).submoduleMap M ℓ, ⟨ℓ, hℓ, rfl⟩,
    congr_arg (P.origin + ·) (map_hom_apply hp h ℓ)⟩

end Map

/-! ### Smaller lattices -/

/-- The convex progression with origin `g`, lattice `M' ≤ M`, the homomorphism of `P` and body
`c • P.body`. -/
@[expose, simps]
def restrict [ContinuousConstSMul ℝ V] {M' : Submodule ℤ V} (hM : M' ≤ M) (c : ℝ) (g : G)
    (P : ConvexProgression ℝ M G) : ConvexProgression ℝ M' G where
  origin := g
  hom := P.hom.comp (Submodule.inclusion hM).toAddMonoidHom
  body := c • P.body
  convex_body := P.convex_body.smul c
  isCompact_body := P.isCompact_body.smul c
  zero_mem_body := Set.zero_mem_smul_set P.zero_mem_body

end ConvexProgression
