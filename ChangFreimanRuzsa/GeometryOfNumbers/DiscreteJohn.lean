/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import ChangFreimanRuzsa.GeometryOfNumbers.BalancedConvex
import ChangFreimanRuzsa.GeometryOfNumbers.ShortestVector
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The lattice points of a balanced convex body lie in a box

Let `K` be a compact balanced convex set in a finite-dimensional real vector space `V`, and let `M`
be a subgroup of `V` of rank `r` with finitely many points in `K`. This file finds linearly
independent `w i ∈ M` and half-widths `L i` such that every point of `M` in `K` is a combination
`∑ i, n i • w i` with integers `|n i| ≤ L i`, and such that `L i • w i` lies in `r! ^ 2 • K`. So the
box is not much larger than `K`. This is a discrete form of John's theorem, due to Tao and Vu.

The proof is by induction on `r`. Let `w` be a shortest nonzero point of `M`, in `l • K`, and let
`p` be a projection along `w`. The induction hypothesis for `p '' M` and `p '' K` gives vectors
`w' i` and half-widths `L' i`. Since `w` is shortest, `w' i` has a preimage `u i ∈ M` with
`L' i • u i ∈ (2 * (r - 1)! ^ 2) • K`. A point of `M` in `K` is then `m • w + ∑ i, n i • u i` with
`|n i| ≤ L' i`, so `m • w ∈ r! ^ 2 • K` and `|m| ≤ r! ^ 2 / l`.

## Main statements

* `exists_linearIndependent_mem_smul_forall_exists_sum_eq`: the box.
-/

public section

open Module
open scoped Nat Pointwise

namespace ChangFreimanRuzsa

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {M : Submodule ℤ V}

/-- If `m • w ∈ c • K` for a shortest point `w ∈ l • K` of `M`, then `|m| ≤ ⌊c / l⌋₊`. -/
private lemma IsShortest.abs_le_floor {w : V} {l : ℝ} (hw : IsShortest K M w l)
    (hK' : Balanced ℝ K) {c : ℝ} (hc : 0 ≤ c) {m : ℤ} (hm : m • w ∈ c • K) :
    |m| ≤ ⌊c / l⌋₊ := by
  rcases eq_or_ne m 0 with rfl | hm₀
  · simp
  have hm' : (0 : ℝ) < |(m : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hm₀)
  have h := hw.le_of_mem_smul w hw.mem hw.ne_zero (c / |(m : ℝ)|) (by positivity) (by
    convert smul_mem_smul_of_abs_mul_le hK' hm (t := (m : ℝ)⁻¹) (b := c / |(m : ℝ)|) ?_ using 1
    · rw [← Int.cast_smul_eq_zsmul ℝ, inv_smul_smul₀ (Int.cast_ne_zero.2 hm₀)]
    · rw [abs_mul, abs_inv, abs_of_nonneg hc, inv_mul_eq_div])
  rw [Int.abs_eq_natAbs, Nat.cast_le, Nat.le_floor_iff (div_nonneg hc hw.pos.le), Nat.cast_natAbs,
    Int.cast_abs, le_div_iff₀ hw.pos]
  rwa [le_div_iff₀ hm', mul_comm] at h

/-- Let the kernel of `p` be spanned by a shortest point of `M`. If `y` is a nonzero point of
`M.map p` with `L • y ∈ c • p '' K`, then it has a preimage `u ∈ M` with `L • u ∈ (2 * c) • K`. -/
private lemma IsShortest.exists_smul_mem_smul {W : Type*} [AddCommGroup W] [Module ℝ W]
    {p : V →ₗ[ℝ] W} {w : V} {l : ℝ} (hw : IsShortest K M w l)
    (hp : LinearMap.ker p = Submodule.span ℝ {w}) (hK : Convex ℝ K) (hK' : Balanced ℝ K)
    (hne : K.Nonempty) {y : W} (hy : y ∈ M.map (p.restrictScalars ℤ)) (hy₀ : y ≠ 0) {c : ℝ}
    (hc : 0 ≤ c) {L : ℕ} (hyK : (L : ℝ) • y ∈ c • p '' K) :
    ∃ u ∈ M, p u = y ∧ (L : ℝ) • u ∈ (2 * c) • K := by
  rcases L.eq_zero_or_pos with rfl | hL
  · obtain ⟨u, hu, rfl⟩ := hy
    refine ⟨u, hu, rfl, ?_⟩
    rw [Nat.cast_zero, zero_smul]
    exact Set.zero_mem_smul_set (hK'.zero_mem hne)
  have hL' : (0 : ℝ) < L := Nat.cast_pos.2 hL
  obtain ⟨u, hu, huK, rfl⟩ := exists_mem_smul_of_mem_map hp hK hK' hw.mem hw.pos.le hw.mem_smul
    (by positivity : 0 ≤ c / L) hy (by
      rwa [div_eq_inv_mul, mul_smul, Set.mem_inv_smul_set_iff₀ hL'.ne'])
  have hl := hw.le_of_mem_smul u hu (by rintro rfl; exact hy₀ (map_zero p)) _
    (by linarith [hw.pos, div_nonneg hc hL'.le]) huK
  refine ⟨u, hu, rfl, smul_mem_smul_of_abs_mul_le hK' huK ?_⟩
  rw [abs_of_nonneg (mul_nonneg hL'.le (by linarith [hw.pos, div_nonneg hc hL'.le])),
    (by field_simp : 2 * c = L * (2 * (c / L)))]
  exact mul_le_mul_of_nonneg_left (by linarith) hL'.le

variable [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
  [FiniteDimensional ℝ V]

/-- The constants of the induction step: `1 + n * (2 * n ! ^ 2) ≤ (n + 1)! ^ 2`. -/
private lemma one_add_mul_two_mul_factorial_sq_le (n : ℕ) :
    1 + n * (2 * n ! ^ 2 : ℝ) ≤ (n + 1)! ^ 2 := by
  have h : (1 : ℝ) ≤ n ! ^ 2 := one_le_pow₀ (Nat.one_le_cast.2 n.factorial_pos)
  rw [Nat.factorial_succ]
  push_cast
  nlinarith [mul_nonneg (sq_nonneg (n : ℝ)) (by linarith : (0 : ℝ) ≤ n ! ^ 2)]

/-- **Discrete John's theorem.** Let `K` be a compact balanced convex set and let `M` be a finitely
generated subgroup of `V` of rank `r` with finitely many points in `K`. There are linearly
independent `w i ∈ M` and half-widths `L i` with `L i • w i ∈ r! ^ 2 • K` such that every point of
`M` in `K` is a combination `∑ i, n i • w i` with `|n i| ≤ L i`. -/
theorem exists_linearIndependent_mem_smul_forall_exists_sum_eq {r : ℕ} [Module.Finite ℤ M]
    (hr : finrank ℤ M = r) (hK : Convex ℝ K) (hK' : Balanced ℝ K) (hKc : IsCompact K)
    (hne : K.Nonempty) (hfin : {x : M | (x : V) ∈ K}.Finite) :
    ∃ (w : Fin r → V) (L : Fin r → ℕ), (∀ i, w i ∈ M) ∧ LinearIndependent ℤ w ∧
      (∀ i, (L i : ℝ) • w i ∈ (r ! ^ 2 : ℝ) • K) ∧
      ∀ x ∈ M, x ∈ K → ∃ n : Fin r → ℤ, (∀ i, |n i| ≤ L i) ∧ ∑ i, n i • w i = x := by
  induction r generalizing M K with
  | zero =>
    have := Module.finrank_zero_iff.1 hr
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ i.elim0, linearIndependent_empty_type,
      fun i ↦ i.elim0, ?_⟩
    intro x hx _
    exact ⟨Fin.elim0, fun i ↦ i.elim0, by simpa using (congr_arg Subtype.val
      (Subsingleton.elim (⟨x, hx⟩ : M) 0)).symm⟩
  | succ n ih =>
    by_cases h : ∃ v ∈ M, v ≠ 0 ∧ v ∈ K
    swap
    · have b := finBasisOfFinrankEq ℤ M hr
      refine ⟨fun i ↦ b i, 0, fun i ↦ (b i).property,
        b.linearIndependent.map' M.subtype M.ker_subtype, fun i ↦ ?_, fun x hx hxK ↦ ?_⟩
      · simpa using Set.zero_mem_smul_set (hK'.zero_mem hne)
      · exact ⟨0, by simp, by simpa using (not_imp_comm.1 fun h₀ ↦ h ⟨x, hx, h₀, hxK⟩) id |>.symm⟩
    obtain ⟨v, hv, hv₀, hvK⟩ := h
    obtain ⟨w, l, hw, -⟩ := exists_isShortest hK hK' hKc hfin hv hv₀ zero_le_one (by rwa [one_smul])
    obtain ⟨p, hp⟩ := exists_ker_eq_span_singleton w
    obtain ⟨w', L', hw'M, hw', hL', hcover⟩ := ih (K := p '' K) (M := M.map (p.restrictScalars ℤ))
      (by grind [finrank_map_add_one hp hw.mem hw.ne_zero fun t ↦ hw.exists_intCast_eq hK'])
      (hK.linear_image p) (hK'.image p) (hKc.image p.continuous_of_finiteDimensional)
      (hne.image p) (finite_setOf_mem_image hp hK hK' hfin hw.mem hw.pos.le hw.mem_smul)
    choose u huM hup huK using fun i ↦ hw.exists_smul_mem_smul hp hK hK' hne (hw'M i)
      (hw'.ne_zero i) (by positivity) (hL' i)
    have hC := one_add_mul_two_mul_factorial_sq_le n
    refine ⟨Fin.cons w u, Fin.cons ⌊((n + 1)! ^ 2 : ℝ) / l⌋₊ L', Fin.cases hw.mem huM, ?_, ?_, ?_⟩
    · refine .finCons' w u (.of_comp (p.restrictScalars ℤ) (by simpa [Function.comp_def, hup])) ?_
      intro c y hy hcy
      have hcw : c • w = -y := eq_neg_of_add_eq_zero_left hcy
      obtain ⟨m, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).1 hy
      have hpy : ∑ i, m i • w' i = 0 := by
        have hpw : p w = 0 := LinearMap.mem_ker.1 (hp ▸ Submodule.mem_span_singleton_self w)
        simpa [hpw, hup] using (congr_arg p hcy)
      have hm := Fintype.linearIndependent_iff.1 hw' m hpy
      have := HasUniqueDiv.of_isTorsionFree ℝ V
      simpa [hm, hw.ne_zero] using hcy
    · refine Fin.cases (smul_mem_smul_of_abs_mul_le hK' hw.mem_smul ?_) fun i ↦ ?_
      · rw [Fin.cons_zero, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hw.pos.le)]
        exact (le_div_iff₀ hw.pos).1 (Nat.floor_le (div_nonneg (by positivity) hw.pos.le))
      · refine mem_smul_of_le hK' (by positivity) (hC.trans' ?_) (huK i)
        nlinarith [(Nat.one_le_cast.2 i.pos : (1 : ℝ) ≤ n), sq_nonneg (n ! : ℝ)]
    · intro x hx hxK
      obtain ⟨m, hm, hmx⟩ := hcover (p x) ⟨x, hx, rfl⟩ ⟨x, hxK, rfl⟩
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1 (hp ▸ LinearMap.mem_ker.2 (by
        simp [map_sum, map_zsmul, hup, hmx]) : x - ∑ i, m i • u i ∈ Submodule.span ℝ {w})
      obtain ⟨k, rfl⟩ := hw.exists_intCast_eq hK' (ht ▸ M.sub_mem hx
        (M.sum_mem fun i _ ↦ M.smul_mem _ (huM i)))
      rw [Int.cast_smul_eq_zsmul] at ht
      have hkw : k • w ∈ ((n + 1)! ^ 2 : ℝ) • K := by
        have hsum := sum_zsmul_mem_smul hK hK' hne (by positivity : (0 : ℝ) ≤ 2 * n ! ^ 2) huK
          zero_le_one (n := m) fun i ↦ by rw [one_mul]; exact_mod_cast hm i
        rw [Fintype.card_fin, one_mul] at hsum
        rw [ht]
        exact mem_smul_of_le hK' (by positivity) hC
          (sub_mem_add_smul hK hK' zero_le_one (by positivity) (by rwa [one_smul]) hsum)
      refine ⟨Fin.cons k m, Fin.cases (hw.abs_le_floor hK' (by positivity) hkw) hm, ?_⟩
      rw [Fin.sum_univ_succ]
      simp [ht]

end ChangFreimanRuzsa
