/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.ConvexProgression.Basic
public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ChangFreimanRuzsa.ConvexProgression.Basic
import ChangFreimanRuzsa.GeometryOfNumbers.BalancedConvex
import ChangFreimanRuzsa.GeometryOfNumbers.ShortestVector
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Quotients of a convex progression by short relations

Let `P` be a convex progression with balanced body in an abelian group in which the multiples
`n • a` with `n < N` of every nonzero `a` are distinct. If `P` is not `s`-proper, then it has a
nonzero relation in `(2 * s) • P.body`. If moreover this dilate has fewer than `N` lattice points,
then `P` has such a relation `w` whose only real multiples in the lattice are its integer multiples:
some multiple `n • w` is a relation, the points `j • w` with `0 ≤ j ≤ |n|` are distinct lattice
points of `(2 * s) • P.body`, so `|n| < N`, and then `w` itself is a relation.

A projection along `w` gives a convex progression with a lattice of rank one less that contains `P`.
A lattice point of `a • p '' P.body` has a preimage in `(a + s) • P.body`, so it has at most as many
lattice points in the dilate by `a` as `P` has in the dilate by `a + s`. After at most `finrank ℤ M`
quotients the progression is `s`-proper, and the dilates have grown by at most `finrank ℤ M * s`.
This is the argument of Section 2 of Green's notes *Progressions and convex geometry*, with the
number of lattice points in place of the volume.

## Main statements

* `ConvexProgression.exists_isProper_superset`: a convex progression with balanced body lies in an
  `s`-proper one whose lattice has at most the same rank.
-/

public section

open Module
open scoped Pointwise

namespace ConvexProgression

open ChangFreimanRuzsa

variable {V G : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [AddCommGroup G]

section Relation

variable {M : Submodule ℤ V} [Module.Finite ℤ M] {P : ConvexProgression ℝ M G} {s : ℝ} {N : ℕ}

/-- A nonzero lattice point `v` of `c • P.body` is a nonzero multiple `n • w` of a lattice point
`w` of `c • P.body` whose only real multiples in the lattice are its integer multiples. -/
private lemma exists_eq_zsmul (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite) {c : ℝ}
    (hc : 0 ≤ c) {v : M} (hv : v ∈ P.dilateCoeffs c) (hv₀ : v ≠ 0) :
    ∃ w ∈ P.dilateCoeffs c, w ≠ 0 ∧ (∀ t : ℝ, t • (w : V) ∈ M → ∃ n : ℤ, (n : ℝ) = t) ∧
      ∃ n : ℤ, v = n • w := by
  set M₀ : Submodule ℤ V := M ⊓ (Submodule.span ℝ {(v : V)}).restrictScalars ℤ
  have hM₀ : M₀ ≤ M := inf_le_left
  have : Module.Finite ℤ M₀ :=
    .of_injective (Submodule.inclusion hM₀) (Submodule.inclusion_injective hM₀)
  have hfin₀ : {x : M₀ | (x : V) ∈ P.body}.Finite :=
    hfin.preimage (f := Submodule.inclusion hM₀) (Submodule.inclusion_injective hM₀).injOn
  have hv₀' : (v : V) ≠ 0 := by simpa using hv₀
  obtain ⟨w, l, hw, hlc⟩ := exists_isShortest P.convex_body hP P.isCompact_body hfin₀
    ⟨v.property, Submodule.mem_span_singleton_self _⟩ hv₀' hc hv
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 hw.mem.2
  have ha₀ : a ≠ 0 := by
    rintro rfl
    exact hw.ne_zero (by simp [← ha])
  have hint (t : ℝ) (ht : t • w ∈ M) : ∃ n : ℤ, (n : ℝ) = t :=
    hw.exists_intCast_eq hP ⟨ht, Submodule.smul_mem _ t hw.mem.2⟩
  have hvw : a⁻¹ • w = v := by rw [← ha, inv_smul_smul₀ ha₀]
  obtain ⟨n, hn⟩ := hint a⁻¹ (hvw ▸ v.property)
  refine ⟨⟨w, hw.mem.1⟩, mem_smul_of_le hP hw.pos.le hlc hw.mem_smul, by simpa using hw.ne_zero,
    hint, n, Subtype.ext ?_⟩
  exact hvw.symm.trans (hn ▸ Int.cast_smul_eq_zsmul ℝ n w)

omit [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] in
/-- If `n • w` lies in `c • P.body` for a nonzero lattice point `w`, then `|n|` is smaller than the
number of lattice points of `c • P.body`. -/
private lemma natAbs_lt_ncard (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite) {c : ℝ}
    (hc : 0 ≤ c) {w : M} (hw : w ≠ 0) {n : ℤ} (hn : n • w ∈ P.dilateCoeffs c) :
    n.natAbs < (P.dilateCoeffs c).ncard := by
  rw [← Nat.add_one_le_iff, ← Finset.card_range (n.natAbs + 1), ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn (fun j : ℕ ↦ j • w) ?_ ?_ (finite_dilateCoeffs hP hfin c)
  · intro j hj
    have hj' : j ≤ n.natAbs := by simpa using hj
    rcases eq_or_ne n 0 with rfl | hn₀
    · obtain rfl : j = 0 := by simpa using hj'
      simpa using hn
    have hj'' : (j : ℝ) ≤ |(n : ℝ)| := by
      rw [← Int.cast_abs, Int.abs_eq_natAbs]
      exact_mod_cast hj'
    have h := smul_mem_smul_of_abs_mul_le hP hn (t := j / n) (b := c) (by
      rw [abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg hc]
      exact mul_le_of_le_one_left hc (div_le_one_of_le₀ hj'' (abs_nonneg _)))
    rwa [Submodule.coe_smul, ← Int.cast_smul_eq_zsmul ℝ, smul_smul,
      div_mul_cancel₀ _ (Int.cast_ne_zero.2 hn₀), Nat.cast_smul_eq_nsmul] at h
  · intro i _ j _ hij
    refine Nat.cast_injective (R := ℝ) (smul_left_injective ℝ (by simpa using hw : (w : V) ≠ 0) ?_)
    simpa [Nat.cast_smul_eq_nsmul] using congr_arg Subtype.val hij

/-- If `P` is not `s`-proper and `(2 * s) • P.body` has fewer than `N` lattice points, then `P` has
a nonzero relation in `(2 * s) • P.body` whose only real multiples in the lattice are its integer
multiples. -/
private lemma exists_relation (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite) (hs : 0 ≤ s)
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N))
    (hN : (P.dilateCoeffs (2 * s)).ncard < N) (hPs : ¬ P.IsProper s) :
    ∃ w ∈ P.dilateCoeffs (2 * s), w ≠ 0 ∧ (∀ t : ℝ, t • (w : V) ∈ M → ∃ n : ℤ, (n : ℝ) = t) ∧
      P.hom w = 0 := by
  rw [isProper_iff_relations] at hPs
  push Not at hPs
  obtain ⟨v, hv, ⟨x, hx, y, hy, rfl⟩, hv₀⟩ := hPs
  have hvs : x - y ∈ P.dilateCoeffs (2 * s) := by
    rw [two_mul]
    exact sub_mem_add_smul P.convex_body hP hs hs hx hy
  obtain ⟨w, hw, hw₀, hint, n, hn⟩ := exists_eq_zsmul hP hfin (by positivity) hvs hv₀
  refine ⟨w, hw, hw₀, hint, ?_⟩
  by_contra hw'
  have hnN := (natAbs_lt_ncard hP hfin (by positivity) hw₀ (hn ▸ hvs)).trans hN
  have hn₀ : n.natAbs • P.hom w = 0 := by
    rw [← natCast_zsmul, Int.natCast_natAbs, abs_zsmul_eq_zero, ← map_zsmul, ← hn]
    exact hv
  have := hG _ hw' hnN (hnN.pos) (by simpa using hn₀)
  simp_all

end Relation

variable [FiniteDimensional ℝ V] {s : ℝ} {N : ℕ}

/-- One quotient. A convex progression that is not `s`-proper lies in one whose lattice has rank one
less, with at most as many lattice points in the dilate by `a` as `P` has in the dilate by
`a + s`. -/
private lemma exists_quotient {M : Submodule ℤ V} [Module.Finite ℤ M] {P : ConvexProgression ℝ M G}
    (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite) (hs : 0 ≤ s)
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N))
    (hN : (P.dilateCoeffs (2 * s)).ncard < N) (hPs : ¬ P.IsProper s) :
    ∃ (M' : Submodule ℤ V) (Q : ConvexProgression ℝ M' G), Module.Finite ℤ M' ∧
      Balanced ℝ Q.body ∧ Q.coeffs.Finite ∧ finrank ℤ M' + 1 = finrank ℤ M ∧ (∀ x ∈ P, x ∈ Q) ∧
      ∀ a, 0 ≤ a → (Q.dilateCoeffs a).ncard ≤ (P.dilateCoeffs (a + s)).ncard := by
  obtain ⟨w, hw, hw₀, hint, hwP⟩ := exists_relation hP hfin hs hG hN hPs
  have hw₀' : (w : V) ≠ 0 := by simpa using hw₀
  obtain ⟨p, hp⟩ := exists_ker_eq_span_singleton (w : V)
  have hker (ℓ : M) (hℓ : p ℓ = 0) : P.hom ℓ = 0 := by
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hp ▸ LinearMap.mem_ker.2 hℓ :
      (ℓ : V) ∈ Submodule.span ℝ {(w : V)})
    obtain ⟨n, rfl⟩ := hint t (ht ▸ ℓ.property)
    obtain rfl : ℓ = n • w := Subtype.ext (by simp [← ht, Int.cast_smul_eq_zsmul])
    rw [map_zsmul, hwP, smul_zero]
  refine ⟨M.map (p.restrictScalars ℤ), P.map p p.continuous_of_finiteDimensional hker,
    inferInstance, hP.image p, finite_setOf_mem_image hp P.convex_body hP hfin w.property
      (by positivity) hw, finrank_map_add_one hp w.property hw₀' hint,
    fun x ↦ mem_map_of_mem _ hker, fun a ha ↦ ?_⟩
  refine (Set.ncard_le_ncard ?_ ((finite_dilateCoeffs hP hfin _).image
    ((p.restrictScalars ℤ).submoduleMap M))).trans
      (Set.ncard_image_le (finite_dilateCoeffs hP hfin _))
  intro y hy
  obtain ⟨x, hx, hxP, hxy⟩ := exists_mem_smul_of_mem_map hp P.convex_body hP w.property
    (by positivity) hw ha y.property hy
  rw [mul_div_cancel_left₀ s two_ne_zero] at hxP
  exact ⟨⟨x, hx⟩, hxP, Subtype.ext hxy⟩

/-- The iterated quotient, by induction on the rank of the lattice. -/
private lemma exists_isProper_superset_aux (hs : 0 ≤ s)
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N)) {r : ℕ} :
    ∀ {M : Submodule ℤ V} [Module.Finite ℤ M] {P : ConvexProgression ℝ M G}, finrank ℤ M = r →
      Balanced ℝ P.body → P.coeffs.Finite → (P.dilateCoeffs ((r + 2) * s)).ncard < N →
      ∃ (M' : Submodule ℤ V) (Q : ConvexProgression ℝ M' G), Module.Finite ℤ M' ∧
        Balanced ℝ Q.body ∧ Q.coeffs.Finite ∧ Q.IsProper s ∧ finrank ℤ M' ≤ r ∧
        (∀ x ∈ P, x ∈ Q) ∧
        ∀ a, 0 ≤ a → (Q.dilateCoeffs a).ncard ≤ (P.dilateCoeffs (a + r * s)).ncard := by
  induction r with
  | zero =>
    intro M _ P hr hP hfin hN
    by_cases hPs : P.IsProper s
    · exact ⟨M, P, ‹_›, hP, hfin, hPs, hr.le, fun _ ↦ id, fun a _ ↦ by simp⟩
    · obtain ⟨M', -, -, -, -, hr', -⟩ := exists_quotient hP hfin hs hG (by simpa using hN) hPs
      grind
  | succ r ih =>
    intro M _ P hr hP hfin hN
    by_cases hPs : P.IsProper s
    · exact ⟨M, P, ‹_›, hP, hfin, hPs, hr.le, fun _ ↦ id, fun a ha ↦
        ncard_dilateCoeffs_mono hP hfin ha (le_add_of_nonneg_right (by positivity))⟩
    push_cast at hN
    obtain ⟨M₁, P₁, _, hP₁, hfin₁, hr₁, hPP₁, hcard₁⟩ := exists_quotient hP hfin hs hG
      ((ncard_dilateCoeffs_mono hP hfin (by positivity) (by gcongr; linarith)).trans_lt hN) hPs
    obtain ⟨M', Q, hM', hQ, hfin', hQs, hr', hP₁Q, hcard'⟩ := ih (by grind) hP₁ hfin₁
      ((hcard₁ _ (by positivity)).trans_lt (by convert hN using 4; ring))
    refine ⟨M', Q, hM', hQ, hfin', hQs, by grind, fun x hx ↦ hP₁Q x (hPP₁ x hx), fun a ha ↦ ?_⟩
    refine ((hcard' a ha).trans (hcard₁ _ (by positivity))).trans_eq ?_
    push_cast
    ring_nf

/-- **Quotients by short relations.** Let `P` be a convex progression with balanced body on a
lattice of rank `r`, and let the multiples `n • a` with `n < N` of every nonzero `a` be distinct. If
`(2 * (r + 2) * s) ^ r * #P.coeffs < N` for a positive integer `s`, then `P` lies in an `s`-proper
convex progression with balanced body on a lattice of rank at most `r`, whose body has at most
`(2 * (r + 2) * s) ^ r * #P.coeffs` lattice points. -/
lemma exists_isProper_superset {M : Submodule ℤ V} [Module.Finite ℤ M]
    {P : ConvexProgression ℝ M G} (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite)
    (hG : ∀ a : G, a ≠ 0 → Set.InjOn (fun n : ℕ ↦ n • a) (Set.Iio N)) {s : ℕ} (hs : 1 ≤ s)
    (hN : (2 * (finrank ℤ M + 2) * s) ^ finrank ℤ M * P.coeffs.ncard < N) :
    ∃ (M' : Submodule ℤ V) (Q : ConvexProgression ℝ M' G), Module.Finite ℤ M' ∧
      Balanced ℝ Q.body ∧ Q.coeffs.Finite ∧ Q.IsProper (s : ℝ) ∧ finrank ℤ M' ≤ finrank ℤ M ∧
      (∀ x ∈ P, x ∈ Q) ∧
      Q.coeffs.ncard ≤ (2 * (finrank ℤ M + 2) * s) ^ finrank ℤ M * P.coeffs.ncard := by
  have hs' : (1 : ℝ) ≤ s := Nat.one_le_cast.2 hs
  have hle : (P.dilateCoeffs ((finrank ℤ M + 2) * s)).ncard ≤
      (2 * (finrank ℤ M + 2) * s) ^ finrank ℤ M * P.coeffs.ncard :=
    ncard_dilateCoeffs_le hP hfin (by positivity) (by positivity) (by push_cast; linarith)
  obtain ⟨M', Q, hM', hQ, hfin', hQs, hr, hPQ, hcard⟩ :=
    exists_isProper_superset_aux (Nat.cast_nonneg s) hG rfl hP hfin (hle.trans_lt hN)
  refine ⟨M', Q, hM', hQ, hfin', hQs, hr, hPQ, ?_⟩
  rw [← dilateCoeffs_one]
  exact ((hcard 1 zero_le_one).trans (ncard_dilateCoeffs_mono hP hfin (by positivity)
    (by linarith))).trans hle

end ConvexProgression
