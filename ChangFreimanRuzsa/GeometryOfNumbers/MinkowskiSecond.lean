/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Algebra.Module.ZLattice.Covolume
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-!
# Minkowski's second theorem in a Euclidean space

Let `L` be a lattice in a Euclidean space `E` of dimension `n`. This file finds linearly independent
vectors `v i` of `L` with `(∏ i, ‖v i‖) * vol B ≤ 2 ^ n * covol L`, where `B` is the open unit ball.
This is the upper bound of Minkowski's second theorem for a Euclidean norm.

Take a family `v` of `n` linearly independent vectors of `L` that minimizes `∑ i, ‖v i‖`, ordered so
that `‖v i‖` is monotone. If the coefficient of `v i` in `x ∈ L` is not zero, then `v i` can be
replaced by `x`, so `‖v i‖ ≤ ‖x‖`. Let `e` be the orthonormal basis that the Gram–Schmidt process
gives for `v`. The ellipsoid `∑ i, (⟪e i, x⟫ / ‖v i‖) ^ 2 < 1` has volume `(∏ i, ‖v i‖) * vol B`. It
contains no nonzero `x ∈ L`: if `m` is the largest index with a nonzero coefficient in `x`, then
only the terms with `i ≤ m` are nonzero, and they sum to at least `‖x‖ ^ 2 / ‖v m‖ ^ 2 ≥ 1`. The
bound is then Minkowski's first theorem for the ellipsoid.

## Main statements

* `exists_linearIndependent_prod_norm_mul_volume_ball_le`: Minkowski's second theorem.
* `exists_linearIndependent_prod_weightedNorm_le`: its form for the lattice of integer combinations
  of the columns of a matrix and a weighted Euclidean norm.
-/

public section

open InnerProductSpace MeasureTheory Module
open scoped RealInnerProductSpace

namespace ChangFreimanRuzsa

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}

/-! ### Reduced families of lattice vectors -/

/-- The vectors `v i` form a basis of `E` contained in `L`, their norms are monotone, and
`‖v i‖ ≤ ‖x‖` for every `x ∈ L` with a nonzero coefficient at `v i`. -/
private structure IsReduced (L : Submodule ℤ E) (v : Basis (Fin n) ℝ E) : Prop where
  mem (i : Fin n) : v i ∈ L
  monotone : Monotone fun i ↦ ‖v i‖
  norm_le (x : E) (hx : x ∈ L) (i : Fin n) (hi : v.repr x i ≠ 0) : ‖v i‖ ≤ ‖x‖

variable [FiniteDimensional ℝ E] {L : Submodule ℤ E} [DiscreteTopology L]

/-- Among the bases of `E` contained in `L` one minimizes `∑ i, ‖v i‖`. -/
private lemma exists_basis_forall_sum_norm_le [IsZLattice ℝ L] (hn : finrank ℝ E = n) :
    ∃ v : Basis (Fin n) ℝ E, (∀ i, v i ∈ L) ∧
      ∀ u : Fin n → E, (∀ i, u i ∈ L) → LinearIndependent ℝ u → ∑ i, ‖v i‖ ≤ ∑ i, ‖u i‖ := by
  have hL : (finrank ℤ L) = n := (ZLattice.rank ℝ L).trans hn
  set v₀ := (finBasisOfFinrankEq ℤ L hL).ofZLatticeBasis ℝ L
  have hv₀ (i : Fin n) : v₀ i ∈ L := by
    rw [Basis.ofZLatticeBasis_apply]
    exact Subtype.property _
  set S : Set (Fin n → E) :=
    {v | (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧ ∑ i, ‖v i‖ ≤ ∑ i, ‖v₀ i‖}
  have hS : S.Finite := by
    refine (Set.Finite.pi' fun _ ↦ Metric.finite_isBounded_inter_isClosed
      (s := (L : Set E)) (K := Metric.closedBall 0 (∑ i, ‖v₀ i‖)) ⟨‹_›⟩
      Metric.isBounded_closedBall
      (AddSubgroup.isClosed_of_discreteTopology (U := L.toAddSubgroup))).subset
      fun v hv i ↦ ⟨?_, hv.1 i⟩
    rw [mem_closedBall_zero_iff]
    exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (v j)) (Finset.mem_univ i)).trans hv.2.2
  obtain ⟨v, hv, hmin⟩ := S.exists_min_image (fun v ↦ ∑ i, ‖v i‖) hS
    ⟨v₀, hv₀, v₀.linearIndependent, le_rfl⟩
  refine ⟨.mk hv.2.1 (hv.2.1.span_eq_top_of_card_eq_finrank' (by simp [hn])).ge,
    by simpa using hv.1, fun u hu hu' ↦ ?_⟩
  simp only [Basis.coe_mk]
  rcases le_total (∑ i, ‖u i‖) (∑ i, ‖v₀ i‖) with h | h
  · exact hmin u ⟨hu, hu', h⟩
  · exact hv.2.2.trans h

private lemma exists_isReduced [IsZLattice ℝ L] (hn : finrank ℝ E = n) :
    ∃ v : Basis (Fin n) ℝ E, IsReduced L v := by
  obtain ⟨v, hv, hmin⟩ := exists_basis_forall_sum_norm_le (L := L) hn
  set σ := Tuple.sort fun i ↦ ‖v i‖
  set b := v.reindex σ.symm
  have hb (i : Fin n) : b i = v (σ i) := by simp [b]
  refine ⟨b, fun i ↦ hb i ▸ hv _, ?_, ?_⟩
  · simp only [hb]
    exact Tuple.monotone_sort fun i ↦ ‖v i‖
  intro x hx i hi
  have hli' : LinearIndependent ℝ (Function.update b i x) :=
    b.linearIndependent.update i x ⟨1, one_mem _, b.repr x, by simpa using hi, by simp⟩
  have h := hmin (Function.update b i x) (fun j ↦ ?_) hli'
  · have hsum : ∑ j ∈ Finset.univ.erase i, ‖Function.update b i x j‖ =
        ∑ j ∈ Finset.univ.erase i, ‖b j‖ := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [← Equiv.sum_comp σ fun j ↦ ‖v j‖] at h
    simp only [← hb] at h
    rwa [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ (fun j ↦ ‖Function.update b i x j‖) (Finset.mem_univ i), hsum,
      Function.update_self, add_le_add_iff_right] at h
  · rcases eq_or_ne j i with rfl | hj
    · simpa using hx
    · simpa [hj, hb] using hv _

/-! ### The ellipsoid of a reduced family -/

variable {v : Basis (Fin n) ℝ E}

/-- The orthonormal basis that the Gram–Schmidt process gives for `v`. -/
private noncomputable def orthoBasis (v : Basis (Fin n) ℝ E) : OrthonormalBasis (Fin n) ℝ E :=
  gramSchmidtOrthonormalBasis (finrank_eq_card_basis v) v

/-- The linear map that divides the `i`-th coordinate in `orthoBasis v` by `‖v i‖`. -/
private noncomputable def rescale (v : Basis (Fin n) ℝ E) : E →ₗ[ℝ] E :=
  Matrix.toLin (orthoBasis v).toBasis (orthoBasis v).toBasis (Matrix.diagonal fun i ↦ ‖v i‖⁻¹)

private lemma det_rescale : LinearMap.det (rescale v) = (∏ i, ‖v i‖)⁻¹ := by
  rw [rescale, LinearMap.det_toLin, Matrix.det_diagonal, Finset.prod_inv_distrib]

private lemma inner_rescale (x : E) (i : Fin n) :
    ⟪orthoBasis v i, rescale v x⟫ = ‖v i‖⁻¹ * ⟪orthoBasis v i, x⟫ := by
  have h := LinearMap.toMatrix_mulVec_repr (orthoBasis v).toBasis (orthoBasis v).toBasis
    (rescale v) x
  nth_rw 1 [rescale] at h
  rw [LinearMap.toMatrix_toLin] at h
  simpa [Matrix.mulVec_diagonal, OrthonormalBasis.repr_apply_apply] using (congr_fun h i).symm

omit [DiscreteTopology L] in
/-- The image of a nonzero lattice point under `rescale v` has norm at least `1`. -/
private lemma IsReduced.one_le_norm_rescale (hv : IsReduced L v) {x : E} (hx : x ∈ L)
    (hx₀ : x ≠ 0) : 1 ≤ ‖rescale v x‖ := by
  obtain ⟨m, hm, hmax⟩ := (Finset.univ.filter fun i ↦ v.repr x i ≠ 0).exists_max_image id (by
    by_contra h
    simp only [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff, Finset.mem_univ,
      true_implies, not_not] at h
    exact hx₀ (v.repr.map_eq_zero_iff.1 (Finsupp.ext h)))
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, id] at hm hmax
  have hzero (j : Fin n) (hj : m < j) : ⟪orthoBasis v j, x⟫ = 0 := by
    rw [← v.sum_repr x, inner_sum]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_smul_right]
    rcases lt_or_ge m i with hi | hi
    · rw [not_not.1 fun h ↦ (hmax i h).not_gt hi, zero_mul]
    · rw [orthoBasis, gramSchmidtOrthonormalBasis_inv_triangular _ _ (hi.trans_lt hj), mul_zero]
  have hvm : 0 < ‖v m‖ := norm_pos_iff.2 (v.ne_zero m)
  have hle : (‖v m‖⁻¹ * ‖x‖) ^ 2 ≤ ‖rescale v x‖ ^ 2 := by
    rw [mul_pow, ← (orthoBasis v).sum_sq_inner_right x,
      ← (orthoBasis v).sum_sq_inner_right (rescale v x), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [inner_rescale, mul_pow]
    rcases lt_or_ge m i with hi | hi
    · simp [hzero i hi]
    · gcongr
      · exact norm_pos_iff.2 (v.ne_zero i)
      · exact hv.monotone hi
  refine le_trans ?_ (le_of_sq_le_sq hle (norm_nonneg _))
  rw [inv_mul_eq_div, one_le_div hvm]
  exact hv.norm_le x hx m hm

variable [MeasurableSpace E] [BorelSpace E]

/-- **Minkowski's second theorem** for a Euclidean norm. A lattice `L` in a Euclidean space of
dimension `n` contains `n` linearly independent vectors `v i` with
`(∏ i, ‖v i‖) * vol B ≤ 2 ^ n * covol L`, where `B` is the open unit ball. -/
theorem exists_linearIndependent_prod_norm_mul_volume_ball_le (L : Submodule ℤ E)
    [DiscreteTopology L] [IsZLattice ℝ L] (hn : finrank ℝ E = n) :
    ∃ v : Fin n → E, (∀ i, v i ∈ L) ∧ LinearIndependent ℝ v ∧
      (∏ i, ‖v i‖) * volume.real (Metric.ball (0 : E) 1) ≤ 2 ^ n * ZLattice.covolume L := by
  obtain ⟨v, hv⟩ := exists_isReduced (L := L) hn
  refine ⟨v, hv.mem, v.linearIndependent, ?_⟩
  have hprod : 0 < ∏ i, ‖v i‖ := Finset.prod_pos fun i _ ↦ norm_pos_iff.2 (v.ne_zero i)
  have hvol : volume (rescale v ⁻¹' Metric.ball 0 1) =
      ENNReal.ofReal (∏ i, ‖v i‖) * volume (Metric.ball (0 : E) 1) := by
    rw [Measure.addHaar_preimage_linearMap _ (by simp [det_rescale, hprod.ne']), det_rescale,
      inv_inv, abs_of_pos hprod]
  have hfund := ZLattice.isAddFundamentalDomain (Free.chooseBasis ℤ L) (volume : Measure E)
  have h : volume (rescale v ⁻¹' Metric.ball 0 1) ≤
      volume (ZSpan.fundamentalDomain ((Free.chooseBasis ℤ L).ofZLatticeBasis ℝ L)) * 2 ^ n := by
    by_contra! hlt
    have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
    obtain ⟨x, hx₀, hx⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
      (L := L.toAddSubgroup) hfund (s := rescale v ⁻¹' Metric.ball 0 1) (by simp)
      ((convex_ball 0 1).linear_preimage _) (hn ▸ hlt)
    rw [Set.mem_preimage, mem_ball_zero_iff] at hx
    exact hx.not_ge (hv.one_le_norm_rescale x.property (by simpa using hx₀))
  rw [ZLattice.covolume_eq_measure_fundamentalDomain L volume hfund, mul_comm (2 ^ n)]
  have := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne (by finiteness)) (hvol ▸ h)
  simpa [measureReal_def, hprod.le] using this

/-! ### The lattice of an integer matrix with a weighted norm -/

section WeightedNorm

open scoped Nat

variable {B : Matrix (Fin n) (Fin n) ℤ} {w : Fin n → ℕ}

/-- The vector with the coordinates `√(w j) * x j`, whose Euclidean norm is the square root of
`∑ j, w j * x j ^ 2`. -/
private noncomputable def weightedVec (w : Fin n → ℕ) :
    (Fin n → ℤ) →ₗ[ℤ] EuclideanSpace ℝ (Fin n) where
  toFun x := WithLp.toLp 2 fun j ↦ √(w j) * x j
  map_add' x y := by ext j; simp [mul_add]
  map_smul' c x := by ext j; simp [mul_left_comm]

private lemma norm_weightedVec_sq (x : Fin n → ℤ) :
    ‖weightedVec w x‖ ^ 2 = ∑ j, (w j : ℝ) * x j ^ 2 := by
  simp [weightedVec, EuclideanSpace.norm_sq_eq, mul_pow]

private lemma det_weightedVec (B : Matrix (Fin n) (Fin n) ℤ) (w : Fin n → ℕ) :
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det (fun j ↦ weightedVec w (B.col j)) =
      (∏ j, √(w j)) * B.det := by
  rw [Basis.det_apply, ← Matrix.det_diagonal, Int.cast_det, ← Matrix.det_mul]
  congr 1
  ext i j
  simp [Basis.toMatrix_apply, weightedVec, Matrix.diagonal_mul]

private lemma prod_sqrt_pos (hw : ∀ j, 0 < w j) : 0 < ∏ j, √(w j : ℝ) :=
  Finset.prod_pos fun j _ ↦ Real.sqrt_pos.2 (Nat.cast_pos.2 (hw j))

/-- The basis of the weighted columns of `B`. -/
private noncomputable def weightedBasis (hB : B.det ≠ 0) (hw : ∀ j, 0 < w j) :
    Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.is_basis_iff_det.2 (by
    rw [det_weightedVec]
    exact (mul_ne_zero (prod_sqrt_pos hw).ne' (Int.cast_ne_zero.2 hB)).isUnit)
  .mk h.1 h.2.ge

private lemma weightedBasis_apply (hB : B.det ≠ 0) (hw : ∀ j, 0 < w j) (j : Fin n) :
    weightedBasis hB hw j = weightedVec w (B.col j) := by
  simp [weightedBasis]

private lemma covolume_weightedBasis (hB : B.det ≠ 0) (hw : ∀ j, 0 < w j) :
    ZLattice.covolume (Submodule.span ℤ (Set.range (weightedBasis hB hw))) =
      (∏ j, √(w j)) * |(B.det : ℝ)| := by
  have hstd : volume.real (ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis) =
      1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped _ _), measureReal_def,
      OrthonormalBasis.coe_toBasis, OrthonormalBasis.volume_parallelepiped, ENNReal.toReal_one]
  rw [ZLattice.covolume_eq_measure_fundamentalDomain _ _ (ZSpan.isAddFundamentalDomain _ _),
    ZSpan.measureReal_fundamentalDomain _ _ (EuclideanSpace.basisFun (Fin n) ℝ).toBasis, hstd,
    funext (weightedBasis_apply hB hw), det_weightedVec, mul_one, abs_mul,
    abs_of_pos (prod_sqrt_pos hw)]

/-- `Gamma (n / 2 + 1) ^ 2 ≤ n !`, by the log-convexity of `Gamma` between `1` and `n + 1`. -/
private lemma gamma_sq_le_factorial (n : ℕ) : Real.Gamma (n / 2 + 1) ^ 2 ≤ n ! := by
  have h := Real.Gamma_mul_add_mul_le_rpow_Gamma_mul_rpow_Gamma (s := 1) (t := n + 1)
    (a := 1 / 2) (b := 1 / 2) one_pos (by positivity) (by norm_num) (by norm_num) (by norm_num)
  rw [(by ring : (1 : ℝ) / 2 * 1 + 1 / 2 * (n + 1) = n / 2 + 1), Real.Gamma_one, Real.one_rpow,
    one_mul, Real.Gamma_nat_eq_factorial, ← Real.sqrt_eq_rpow] at h
  exact (pow_le_pow_left₀ (Real.Gamma_pos_of_pos (by positivity)).le h 2).trans_eq
    (Real.sq_sqrt (Nat.cast_nonneg _))

/-- The constant `4 ^ n * Gamma (n / 2 + 1) ^ 2 / π ^ n` of Minkowski's second theorem is at most
`2 ^ n * n !`. -/
private lemma le_of_mul_pi_pow_le {P Δ : ℝ} (hP : 0 ≤ P) (hΔ : 0 ≤ Δ)
    (h : P * Real.pi ^ n ≤ 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * Δ) : P ≤ 2 ^ n * n ! * Δ := by
  refine le_of_mul_le_mul_left ?_ (pow_pos zero_lt_two n)
  calc 2 ^ n * P ≤ Real.pi ^ n * P := by gcongr; exact Real.two_le_pi
    _ ≤ 4 ^ n * Real.Gamma (n / 2 + 1) ^ 2 * Δ := by linarith
    _ ≤ 4 ^ n * n ! * Δ := by gcongr; exact gamma_sq_le_factorial n
    _ = 2 ^ n * (2 ^ n * n ! * Δ) := by rw [(by norm_num : (4 : ℝ) = 2 * 2), mul_pow]; ring

/-- **Minkowski's second theorem** for the lattice of the vectors `B *ᵥ c` with `c : Fin n → ℤ`
and the norm `x ↦ ∑ j, w j * x j ^ 2`. There are `n` linearly independent lattice vectors whose
norms have product at most `2 ^ n * n ! * (B.det ^ 2 * ∏ j, w j)`. -/
theorem exists_linearIndependent_prod_weightedNorm_le (hB : B.det ≠ 0) (hw : ∀ j, 0 < w j) :
    ∃ v : Fin n → Fin n → ℤ, LinearIndependent ℤ v ∧ (∀ i, ∃ c, B.mulVec c = v i) ∧
      ∏ i, ∑ j, (w j : ℝ) * v i j ^ 2 ≤ 2 ^ n * n ! * ((B.det : ℝ) ^ 2 * ∏ j, (w j : ℝ)) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, linearIndependent_empty_type, Fin.rec0, by simp⟩
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨u, hu, hli, hprod⟩ := exists_linearIndependent_prod_norm_mul_volume_ball_le
    (Submodule.span ℤ (Set.range (weightedBasis hB hw))) finrank_euclideanSpace_fin
  choose c hc using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hu i)
  have hcu (i : Fin n) : weightedVec w (B.mulVec (c i)) = u i := by
    rw [← hc, Matrix.mulVec_eq_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [weightedBasis_apply, ← map_smul]
    congr 1
    ext k
    simp [mul_comm]
  refine ⟨fun i ↦ B.mulVec (c i), .of_comp (weightedVec w) ?_, fun i ↦ ⟨_, rfl⟩, ?_⟩
  · simpa [Function.comp_def, hcu] using hli.restrict_scalars' ℤ
  · simp_rw [← norm_weightedVec_sq, hcu, Finset.prod_pow]
    refine le_of_mul_pi_pow_le (by positivity) (by positivity) ?_
    have hΓ : 0 < Real.Gamma (n / 2 + 1) := Real.Gamma_pos_of_pos (by positivity)
    rw [covolume_weightedBasis, measureReal_def, EuclideanSpace.volume_ball, Fintype.card_fin,
      ENNReal.ofReal_one, one_pow, one_mul, ENNReal.toReal_ofReal (by positivity),
      ← mul_div_assoc, div_le_iff₀ hΓ] at hprod
    have h := pow_le_pow_left₀ (by positivity) hprod 2
    have hπ : (√Real.pi ^ n) ^ 2 = Real.pi ^ n := by
      rw [← pow_mul, mul_comm, pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have hw' : (∏ j, √(w j : ℝ)) ^ 2 = ∏ j, (w j : ℝ) := by
      rw [← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ Real.sq_sqrt (Nat.cast_nonneg _)
    rw [mul_pow, hπ] at h
    refine h.trans_eq ?_
    rw [mul_pow, mul_pow, mul_pow, hw', sq_abs, ← pow_mul, mul_comm n 2, pow_mul]
    ring

end WeightedNorm

end ChangFreimanRuzsa
