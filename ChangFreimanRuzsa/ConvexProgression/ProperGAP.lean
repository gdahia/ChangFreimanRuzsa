/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.GAP.Basic
public import ChangFreimanRuzsa.ConvexProgression.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ChangFreimanRuzsa.GAP.Symmetric
import ChangFreimanRuzsa.GeometryOfNumbers.BalancedConvex
import ChangFreimanRuzsa.GeometryOfNumbers.DiscreteJohn

/-!
# A proper progression from a convex progression

Let `P` be a convex progression with balanced body `K` on a lattice `M` of rank `r`, and let `t` be
a natural number. If `P` is `(2 * t * r * r! ^ 2)`-proper, then `P` lies in a `t`-proper progression
with `r` steps, of size at most the number of lattice points of `(r * r! ^ 2) • K`. This is a form
of Lemma 1.5 of Green's notes *Progressions and convex geometry*.

The discrete form of John's theorem gives linearly independent `w i ∈ M` and half-widths `L i` with
`L i • w i ∈ r! ^ 2 • K` such that every lattice point of `K` is a combination `∑ i, n i • w i` with
`|n i| ≤ L i`. The progression has the steps `P.hom (w i)` and the coefficients `|n i| ≤ L i`. The
combinations with these coefficients lie in `(r * r! ^ 2) • K` and are distinct, which bounds the
size. A relation among the steps with coefficients `|n i| ≤ 2 * t * L i` is a relation of `P` in
`(2 * t * r * r! ^ 2) • K`, so it is zero.

## Main statements

* `ConvexProgression.exists_isProper_gap_superset`: a `t`-proper progression containing `P`.
-/

public section

open Module
open scoped Nat Pointwise

namespace ConvexProgression

open ChangFreimanRuzsa

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V]
  {M : Submodule ℤ V} [Module.Finite ℤ M] [AddCommGroup G] {P : ConvexProgression ℝ M G}

/-- There are `∏ i, (2 * L i + 1)` integer vectors `n` with `|n i| ≤ L i`. -/
private lemma ncard_setOf_abs_le {ι : Type*} [Fintype ι] (L : ι → ℕ) :
    {n : ι → ℤ | ∀ i, |n i| ≤ L i}.ncard = ∏ i, (2 * L i + 1) := by
  classical
  have h : {n : ι → ℤ | ∀ i, |n i| ≤ L i} =
      (Finset.Icc (fun i ↦ -(L i : ℤ)) fun i ↦ (L i : ℤ) : Finset (ι → ℤ)) := by
    ext n
    simp [abs_le, Pi.le_def, forall_and]
  rw [h, Set.ncard_coe_finset, Pi.card_Icc]
  congr with i
  grind [Int.card_Icc]

/-- **A proper progression from a convex progression.** Let `P` be a convex progression with
balanced body on a lattice of rank `r`. If `P` is `(2 * t * r * r! ^ 2)`-proper, then it lies in a
`t`-proper progression with `r` steps, of size at most the number of lattice points of
`(r * r! ^ 2) • P.body`. -/
lemma exists_isProper_gap_superset (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite) {r : ℕ}
    (hr : finrank ℤ M = r) {t : ℕ} (hPt : P.IsProper (2 * t * r * r ! ^ 2 : ℝ)) :
    ∃ Q : GAP (Fin r) G, Q.IsProper t ∧ (∀ x ∈ P, x ∈ Q) ∧
      Q.size ≤ (P.dilateCoeffs (r * r ! ^ 2)).ncard := by
  obtain ⟨w, L, hwM, hw, hL, hcover⟩ := exists_linearIndependent_mem_smul_forall_exists_sum_eq hr
    P.convex_body hP P.isCompact_body ⟨0, P.zero_mem_body⟩ hfin
  set u : Fin r → M := fun i ↦ ⟨w i, hwM i⟩
  have hu : LinearIndependent ℤ u := .of_comp M.subtype hw
  have hbox (s : ℕ) (n : Fin r → ℤ) (hn : ∀ i, |n i| ≤ s * L i) :
      ∑ i, n i • u i ∈ P.dilateCoeffs (s * r * r ! ^ 2) := by
    have h := sum_zsmul_mem_smul P.convex_body hP ⟨0, P.zero_mem_body⟩ (by positivity) hL
      (Nat.cast_nonneg s) (n := n) fun i ↦ by exact_mod_cast hn i
    rw [Fintype.card_fin, (by ring : (r * (s * r ! ^ 2) : ℝ) = s * r * r ! ^ 2)] at h
    simpa [u] using h
  have hinj : Function.Injective fun n : Fin r → ℤ ↦ ∑ i, n i • u i := by
    simp_rw [← Fintype.linearCombination_apply]
    exact hu.fintypeLinearCombination_injective
  refine ⟨P.origin +ᵥ GAP.symmetric (fun i ↦ P.hom (u i)) L, GAP.isProper_vadd_iff.2
    (GAP.isProper_symmetric fun n hn hn₀ ↦ ?_), fun x hx ↦ ?_, ?_⟩
  · have hmem (m : Fin r → ℤ) (hm : ∀ i, |m i| ≤ 2 * (t * L i)) :
        ∑ i, m i • u i ∈ P.dilateCoeffs (2 * t * r * r ! ^ 2) := by
      have h := hbox (2 * t) m fun i ↦ (hm i).trans_eq (by push_cast; ring)
      rwa [Nat.cast_mul, Nat.cast_ofNat] at h
    refine congr_fun (hinj (hPt (hmem n hn) (hmem 0 fun i ↦ ?_) ?_))
    · rw [Pi.zero_apply, abs_zero]
      positivity
    · simpa [map_sum] using hn₀
  · obtain ⟨ℓ, hℓ, rfl⟩ := mem_def.1 hx
    obtain ⟨n, hn, hnℓ⟩ := hcover ℓ ℓ.property hℓ
    refine GAP.mem_vadd.2 ⟨_, GAP.mem_symmetric.2 ⟨n, hn, rfl⟩, ?_⟩
    obtain rfl : ∑ i, n i • u i = ℓ := Subtype.ext (by simpa [u] using hnℓ)
    simp [map_sum]
  · refine (ncard_setOf_abs_le L).symm.trans_le (Set.ncard_le_ncard_of_injOn _ (fun n hn ↦ ?_)
      hinj.injOn (finite_dilateCoeffs hP hfin _))
    simpa using hbox 1 n (by simpa using hn)

end ConvexProgression
