/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.GAP.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import SumOfSetsInSeveralDimensions.FreimanDimension
import ChangFreimanRuzsa.ConvexProgression.FreimanDimension
import ChangFreimanRuzsa.ConvexProgression.ProperGAP
import ChangFreimanRuzsa.ConvexProgression.Quotient
import ChangFreimanRuzsa.GAP.Basic
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# From a progression to a `t`-proper progression of dimension at most the Freiman dimension

Let `G` be an abelian group in which the multiples `n • a` with `n < N` of every nonzero `a` are
distinct, let `1 ≤ t`, and let a finite nonempty set `X` lie in a progression `P` with `d` steps.
Write `R` for `freimanDim X`. If `exp (tProperExponent t R) * (32 * (d + 2)) ^ d * P.size < N`,
then `X` lies in a `t`-proper progression with at most `R` steps and with at most that many points.
This is the argument of Section 1 of Green's notes *Progressions and convex geometry*, with the
dimension reduction of Bilu.

1. `P` lies in the convex progression with the origin, the lattice and the homomorphism of `P` whose
   body is the symmetric box `Set.Icc (-P.bound) P.bound`. This box has at most `2 ^ d * P.size`
   lattice points.
2. `ConvexProgression.exists_isProper_superset` with `s = 2` gives a `2`-proper convex progression
   on a lattice of rank `m ≤ d` containing it.
3. `ConvexProgression.exists_superset_finrank_le_freimanDim` passes to a convex progression on a
   lattice of rank `r ≤ R` containing `X`.
4. `ConvexProgression.exists_isProper_superset` with `s = 2 * t * (r + 1) * r! ^ 2` and
   `ConvexProgression.exists_isProper_gap_superset` give the `t`-proper progression.

## Main definitions

* `tProperExponent t r`: the logarithm of the loss of the last stage for a lattice of rank `r`.

## Main statements

* `exists_tProperGAP_subset_dim_le_freimanDim_of_subset_gap`: the passage from `P` to a
  `t`-proper progression of dimension at most `freimanDim X`.
-/

public section

namespace ChangFreimanRuzsa

open Module Set SumOfSetsInSeveralDimensions
open scoped Finset Nat Pointwise

/-- The logarithm of `(t * (r + 2) ^ 5 * r! ^ 4) ^ r`, which bounds the factor lost when a convex
progression on a lattice of rank `r` is turned into a `t`-proper progression. -/
@[expose] noncomputable def tProperExponent (t r : ℕ) : ℝ :=
  Real.log (((t * (r + 2) ^ 5 * r ! ^ 4) ^ r : ℕ) : ℝ)

variable {t : ℕ}

private lemma one_le_mul_pow_mul_factorial_pow (ht : 1 ≤ t) (r : ℕ) :
    1 ≤ t * (r + 2) ^ 5 * r ! ^ 4 :=
  Nat.one_le_iff_ne_zero.2 (by simp [Nat.factorial_ne_zero]; grind)

lemma tProperExponent_nonneg (ht : 1 ≤ t) (r : ℕ) : 0 ≤ tProperExponent t r :=
  Real.log_nonneg (Nat.one_le_cast.2 (one_le_pow₀ (one_le_mul_pow_mul_factorial_pow ht r)))

lemma tProperExponent_mono (ht : 1 ≤ t) {r R : ℕ} (hrR : r ≤ R) :
    tProperExponent t r ≤ tProperExponent t R := by
  refine Real.log_le_log
    (Nat.cast_pos.2 (pow_pos (one_le_mul_pow_mul_factorial_pow ht r) r)) (Nat.cast_le.2 ?_)
  exact (Nat.pow_le_pow_left (by gcongr) r).trans
    (Nat.pow_le_pow_right (one_le_mul_pow_mul_factorial_pow ht R) hrR)

private lemma exp_tProperExponent (ht : 1 ≤ t) (r : ℕ) :
    Real.exp (tProperExponent t r) = ((t * (r + 2) ^ 5 * r ! ^ 4) ^ r : ℕ) :=
  Real.exp_log (Nat.cast_pos.2 (pow_pos (one_le_mul_pow_mul_factorial_pow ht r) r))

/-- The loss `(2 * (r + 1) * r! ^ 2) ^ r` of `ConvexProgression.exists_isProper_gap_superset` for a
lattice of rank `r ≤ R` and the loss `(2 * (R + 2) * s) ^ R` of the quotients with
`s = 2 * t * (R + 1) * R! ^ 2` for a lattice of rank `R` are together at most
`(t * (R + 2) ^ 5 * R! ^ 4) ^ R`. -/
private lemma pow_mul_pow_le {r R : ℕ} (hrR : r ≤ R) :
    (2 * (r + 1) * r ! ^ 2) ^ r * (2 * (R + 2) * (2 * t * (R + 1) * R ! ^ 2)) ^ R ≤
      (t * (R + 2) ^ 5 * R ! ^ 4) ^ R := by
  have hmono : (2 * (r + 1) * r ! ^ 2) ^ r ≤ (2 * (R + 1) * R ! ^ 2) ^ R :=
    (Nat.pow_le_pow_left (by gcongr) r).trans
      (Nat.pow_le_pow_right (Nat.pos_of_ne_zero (by simp [Nat.factorial_ne_zero])) hrR)
  grw [hmono]
  rw [← mul_pow]
  refine Nat.pow_le_pow_left ?_ R
  calc 2 * (R + 1) * R ! ^ 2 * (2 * (R + 2) * (2 * t * (R + 1) * R ! ^ 2))
    _ = t * (8 * (R + 1) ^ 2 * (R + 2)) * R ! ^ 4 := by ring
    _ ≤ t * (R + 2) ^ 5 * R ! ^ 4 := by
      gcongr
      nlinarith [sq_nonneg R, Nat.zero_le (R ^ 3), Nat.zero_le (R ^ 4), Nat.zero_le (R ^ 5)]

variable {G : Type*} [AddCommGroup G] {N : ℕ}

/-! ## The symmetric box of a progression -/

section SymmetricBox

variable {ι : Type*} [Fintype ι]

/-- The convex progression with the origin, the lattice and the homomorphism of `P` and the box of
half-widths `P.bound`. -/
private noncomputable def symmetricBox (P : GAP ι G) :
    ConvexProgression ℝ (Submodule.span ℤ (range (Pi.basisFun ℝ ι))) G where
  origin := P.origin
  hom := P.toConvexProgression.hom
  body := Icc (fun i ↦ -(P.bound i : ℝ)) fun i ↦ (P.bound i : ℝ)
  convex_body := convex_Icc ..
  isCompact_body := isCompact_Icc
  zero_mem_body := by simp [Pi.le_def]

private lemma mem_symmetricBox {P : GAP ι G} {x : G} (hx : x ∈ P) : x ∈ symmetricBox P := by
  obtain ⟨ℓ, ⟨hℓ₀, hℓ⟩, rfl⟩ := hx
  exact ⟨ℓ, ⟨fun i ↦ (neg_nonpos.2 (Nat.cast_nonneg _)).trans (hℓ₀ i), hℓ⟩, rfl⟩

private lemma balanced_symmetricBox (P : GAP ι G) : Balanced ℝ (symmetricBox P).body := by
  rintro c hc _ ⟨x, hx, rfl⟩
  simp only [symmetricBox, mem_Icc, Pi.le_def, ← forall_and, ← abs_le] at hx ⊢
  intro i
  rw [Pi.smul_apply, smul_eq_mul, abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hx i)

/-- The symmetric box has as many lattice points as the box of `P.subSelf`, its translate by
`P.bound`. -/
private lemma ncard_coeffs_symmetricBox_le (P : GAP ι G) :
    (symmetricBox P).coeffs.ncard ≤ 2 ^ Fintype.card ι * P.size := by
  have hb : (fun i ↦ (P.bound i : ℝ)) ∈ Submodule.span ℤ (range (Pi.basisFun ℝ ι)) := by
    classical
    refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun i ↦ P.bound i, ?_⟩
    ext j
    simp [Pi.single_apply]
  refine le_trans ?_ P.size_subSelf_le
  rw [← GAP.ncard_coeffs]
  refine ncard_le_ncard_of_injOn (· + ⟨_, hb⟩) ?_ (add_left_injective _).injOn
    P.subSelf.toConvexProgression.finite_coeffs
  rintro ℓ ⟨hℓ₀, hℓ⟩
  refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
  · simpa [neg_le_iff_add_nonneg] using hℓ₀ i
  · simpa [two_mul] using hℓ i

private lemma finrank_span_range_basisFun :
    finrank ℤ (Submodule.span ℤ (range (Pi.basisFun ℝ ι))) = Fintype.card ι :=
  finrank_eq_card_basis ((Pi.basisFun ℝ ι).restrictScalars ℤ)

/-- **The first stages.** Let a finite nonempty set `X` lie in a progression `P` with `d` steps,
and let the multiples `n • a` with `n < N` of every nonzero `a` be distinct. If
`(32 * (d + 2)) ^ d * P.size < N`, then `X` lies in a convex progression with balanced body on a
lattice of rank at most `freimanDim X`, whose body has at most `(32 * (d + 2)) ^ d * P.size` lattice
points. -/
private lemma exists_convexProgression_of_subset_gap [DecidableEq G]
    (hG : ∀ a : G, a ≠ 0 → InjOn (fun n : ℕ ↦ n • a) (Iio N)) {X : Finset G} {P : GAP ι G}
    (hX : X.Nonempty) (hXP : X ⊆ P.pointFinset)
    (hN : (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size < N) :
    ∃ (M : Submodule ℤ (ι → ℝ)) (Q : ConvexProgression ℝ M G), Module.Finite ℤ M ∧
      Balanced ℝ Q.body ∧ Q.coeffs.Finite ∧ finrank ℤ M ≤ freimanDim X ∧ (∀ x ∈ X, x ∈ Q) ∧
        Q.coeffs.ncard ≤ (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size := by
  have hcard := ncard_coeffs_symmetricBox_le P
  have hloss : 4 ^ Fintype.card ι * ((2 * (Fintype.card ι + 2) * 2) ^ Fintype.card ι *
      (symmetricBox P).coeffs.ncard) ≤ (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size := by
    grw [hcard]
    simp_rw [← mul_assoc, ← mul_pow]
    apply le_of_eq
    ring_nf
  obtain ⟨M₁, Q₁, _, hQ₁, hfin₁, hQ₁₂, hr₁, hPQ₁, hcard₁⟩ :=
    (symmetricBox P).exists_isProper_superset (balanced_symmetricBox P)
      (ConvexProgression.finite_coeffs _) hG one_le_two (by
        rw [finrank_span_range_basisFun]
        exact ((Nat.le_mul_of_pos_left _ (by positivity)).trans hloss).trans_lt hN)
  rw [finrank_span_range_basisFun] at hr₁ hcard₁
  obtain ⟨M, Q, hM, hQ, hfin, hr, hXQ, hcard₂⟩ :=
    ConvexProgression.exists_superset_finrank_le_freimanDim hQ₁ hfin₁ (by exact_mod_cast hQ₁₂) hX
      fun x hx ↦ hPQ₁ x (mem_symmetricBox (GAP.mem_pointFinset.1 (hXP hx)))
  refine ⟨M, Q, hM, hQ, hfin, hr, hXQ, hcard₂.trans (le_trans ?_ hloss)⟩
  gcongr

end SymmetricBox

/-! ## The last stage -/

/-- **The last stage.** Let `P` be a convex progression with balanced body on a lattice of rank `r`,
and let `C` be `(t * (r + 2) ^ 5 * r! ^ 4) ^ r * #P.coeffs`. If `C < N`, then `P` lies in a
`t`-proper progression with at most `r` steps and of size at most `C`. -/
private lemma exists_tProperGAP_superset {V : Type*} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V]
    [FiniteDimensional ℝ V] {M : Submodule ℤ V} [Module.Finite ℤ M] (ht : 1 ≤ t)
    (hG : ∀ a : G, a ≠ 0 → InjOn (fun n : ℕ ↦ n • a) (Iio N)) {P : ConvexProgression ℝ M G}
    (hP : Balanced ℝ P.body) (hfin : P.coeffs.Finite) {r : ℕ} (hr : finrank ℤ M = r)
    (hN : (t * (r + 2) ^ 5 * r ! ^ 4) ^ r * P.coeffs.ncard < N) :
    ∃ (d : ℕ) (Q : GAP (Fin d) G), Q.IsProper t ∧ (∀ x ∈ P, x ∈ Q) ∧ d ≤ r ∧
      Q.size ≤ (t * (r + 2) ^ 5 * r ! ^ 4) ^ r * P.coeffs.ncard := by
  subst hr
  set r := finrank ℤ M
  have hs : 1 ≤ 2 * t * (r + 1) * r ! ^ 2 :=
    Nat.one_le_iff_ne_zero.2 (by simp [Nat.factorial_ne_zero]; grind)
  have hloss {d : ℕ} (hd : d ≤ r) :=
    Nat.mul_le_mul_right P.coeffs.ncard (pow_mul_pow_le (t := t) hd)
  obtain ⟨M', P', _, hP', hfin', hPs, hd, hPP', hcard⟩ := P.exists_isProper_superset hP hfin hG hs
    (lt_of_le_of_lt (by simpa using hloss (Nat.zero_le r)) hN)
  set d := finrank ℤ M'
  have hle : 2 * t * d * d ! ^ 2 ≤ 2 * t * (r + 1) * r ! ^ 2 := by
    gcongr
    grind
  obtain ⟨Q, hQ, hP'Q, hQsize⟩ := P'.exists_isProper_gap_superset hP' hfin' rfl (t := t)
    (hPs.mono (by positivity) (by exact_mod_cast hle))
  refine ⟨d, Q, hQ, fun x hx ↦ hP'Q x (hPP' x hx), hd, ?_⟩
  grw [hQsize, ConvexProgression.ncard_dilateCoeffs_le hP' hfin' (k := 2 * (d + 1) * d ! ^ 2)
    (by simp [Nat.factorial_ne_zero]) (by positivity)
    (by push_cast; nlinarith [sq_nonneg (d ! : ℝ)]),
    hcard, ← mul_assoc]
  exact hloss hd

/-! ## The passage to a `t`-proper progression -/

variable {ι : Type*} [Fintype ι]

/-- **From a progression to a `t`-proper progression.** Let `1 ≤ t` and let the multiples `n • a`
with `n < N` of every nonzero `a` be distinct. Let a finite nonempty set `X` lie in a progression
`P` with `d` steps, and write `B` for
`exp (tProperExponent t (freimanDim X)) * (32 * (d + 2)) ^ d * P.size`. If `B < N`, then `X` lies in
a `t`-proper progression with at most `freimanDim X` steps and with at most `B` points. -/
lemma exists_tProperGAP_subset_dim_le_freimanDim_of_subset_gap [DecidableEq G] (ht : 1 ≤ t)
    (hG : ∀ a : G, a ≠ 0 → InjOn (fun n : ℕ ↦ n • a) (Iio N)) {X : Finset G} {P : GAP ι G}
    (hX : X.Nonempty) (hXP : X ⊆ P.pointFinset)
    (hN : Real.exp (tProperExponent t (freimanDim X)) *
      (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size < N) :
    ∃ (d : ℕ) (Q : GAP (Fin d) G), Q.IsProper t ∧ X ⊆ Q.pointFinset ∧ d ≤ freimanDim X ∧
      #Q.pointFinset ≤ Real.exp (tProperExponent t (freimanDim X)) *
        (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size := by
  set B := (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size
  have hB : Real.exp (tProperExponent t (freimanDim X)) *
      (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size =
        Real.exp (tProperExponent t (freimanDim X)) * B := by
    simp only [B]
    push_cast
    ring
  rw [hB] at hN ⊢
  obtain ⟨M, R, _, hR, hfin, hr, hXR, hcard⟩ := exists_convexProgression_of_subset_gap hG hX hXP
    (Nat.cast_lt.1 ((le_mul_of_one_le_left (Nat.cast_nonneg B)
      (Real.one_le_exp (tProperExponent_nonneg ht _))).trans_lt hN))
  have hT : (((t * (finrank ℤ M + 2) ^ 5 * (finrank ℤ M)! ^ 4) ^ finrank ℤ M * R.coeffs.ncard : ℕ) :
      ℝ) ≤ Real.exp (tProperExponent t (freimanDim X)) * B := by
    rw [Nat.cast_mul, ← exp_tProperExponent ht]
    grw [hcard, tProperExponent_mono ht hr]
  obtain ⟨d, Q, hQ, hRQ, hd, hQsize⟩ :=
    exists_tProperGAP_superset ht hG hR hfin rfl (Nat.cast_lt.1 (hT.trans_lt hN))
  exact ⟨d, Q, hQ, fun x hx ↦ GAP.mem_pointFinset.2 (hRQ x (hXR x hx)), hd.trans hr,
    (Nat.cast_le.2 (Q.card_pointFinset_le_size.trans hQsize)).trans hT⟩

/-- For `d ≤ c`, `(32 * (d + 2)) ^ d ≤ exp (c * log (32 * (c + 2)))`. -/
private lemma pow_le_exp_mul_log {d : ℕ} {c : ℝ} (hdc : d ≤ c) :
    (32 * ((d : ℝ) + 2)) ^ d ≤ Real.exp (c * Real.log (32 * (c + 2))) := by
  have hd := Nat.cast_nonneg (α := ℝ) d
  rw [← Real.exp_log (by positivity : (0 : ℝ) < (32 * ((d : ℝ) + 2)) ^ d), Real.log_pow]
  gcongr
  · exact Real.log_nonneg (by linarith)
  · linarith

/-- **From a progression to a `t`-proper progression**, with the loss written as an exponential.
Let `1 ≤ t`, let the multiples `n • a` with `n < N` of every nonzero `a` be distinct, and let a
finite nonempty set `X` lie in a progression `P` with at most `c` steps. Write `E` for
`c * log (32 * (c + 2)) + tProperExponent t (freimanDim X)`. If `exp (E + 1) * P.size ≤ N`, then
`X` lies in a `t`-proper progression with at most `freimanDim X` steps and with at most
`exp E * P.size` points. -/
lemma exists_tProperGAP_subset_dim_le_freimanDim_card_le_exp [DecidableEq G] (ht : 1 ≤ t)
    (hG : ∀ a : G, a ≠ 0 → InjOn (fun n : ℕ ↦ n • a) (Iio N)) {X : Finset G} {P : GAP ι G}
    (hX : X.Nonempty) (hXP : X ⊆ P.pointFinset) {c : ℝ} (hc : Fintype.card ι ≤ c)
    (hN : Real.exp (c * Real.log (32 * (c + 2)) + tProperExponent t (freimanDim X) + 1) *
      P.size ≤ N) :
    ∃ (d : ℕ) (Q : GAP (Fin d) G), Q.IsProper t ∧ X ⊆ Q.pointFinset ∧ d ≤ freimanDim X ∧
      #Q.pointFinset ≤
        Real.exp (c * Real.log (32 * (c + 2)) + tProperExponent t (freimanDim X)) * P.size := by
  have hB : Real.exp (tProperExponent t (freimanDim X)) *
      (32 * (Fintype.card ι + 2)) ^ Fintype.card ι * P.size ≤
        Real.exp (c * Real.log (32 * (c + 2)) + tProperExponent t (freimanDim X)) * P.size := by
    grw [pow_le_exp_mul_log hc, ← Real.exp_add, add_comm (tProperExponent _ _)]
  obtain ⟨d, Q, hQ, hXQ, hd, hQcard⟩ := exists_tProperGAP_subset_dim_le_freimanDim_of_subset_gap ht
    hG hX hXP (hB.trans_lt (lt_of_lt_of_le (mul_lt_mul_of_pos_right
      (Real.exp_lt_exp.2 (lt_add_one _))
      (Nat.cast_pos.2 (P.nonempty_pointFinset.card_pos.trans_le P.card_pointFinset_le_size))) hN))
  exact ⟨d, Q, hQ, hXQ, hd, hQcard.trans hB⟩

end ChangFreimanRuzsa
