/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import ChangFreimanRuzsa.GAP.Basic
public import ChangFreimanRuzsa.GeometryOfNumbers.SymmetricBody
import ChangFreimanRuzsa.GAP.Symmetric
import ChangFreimanRuzsa.GeometryOfNumbers.BalancedConvex
import ChangFreimanRuzsa.GeometryOfNumbers.DiscreteJohn
import Mathlib.Algebra.Group.Action.Pointwise.Finset

/-!
# Proper progressions from convex progressions

Let `P` be a convex progression with homomorphism `ψ : (Fin r → ℤ) →+ G` and body a full symmetric
body `K ⊆ ℝ ^ r`, and let `1 ≤ t`. If `P` is `(2 * t * r * r! ^ 2)`-proper, then `P` lies in a
`t`-proper progression of dimension at most `r` with at most
`(r * (r + 2) / 2 * r! ^ 2) ^ r * vol K` elements. This is a form of Lemma 1.5 of Green's notes
*Progressions and convex geometry*.

The discrete form of John's theorem gives linearly independent integer vectors `w i` and half-widths
`L i` with `L i • w i ∈ r! ^ 2 • K` such that every integer point of `K` is a combination
`∑ i, n i • w i` with `|n i| ≤ L i`. The progression is the symmetric progression with steps
`ψ (w i)` and half-lengths `L i`. Its size is the number of these combinations, which are integer
points of `(r * r! ^ 2) • K`.

## Main statements

* `ConvexProgression.exists_tProperGAP_superset`: the progression.
-/

public section

namespace ChangFreimanRuzsa

open MeasureTheory Module Set
open scoped Finset Nat Pointwise

noncomputable section

variable {r : ℕ} {K : Set (Fin r → ℝ)}

private instance : IsZLattice ℝ (standardIntegerLattice r) := by
  unfold standardIntegerLattice
  infer_instance

/-- Discrete John's theorem for the integer points of a full symmetric body. -/
private lemma exists_linearIndependent_intVectorToReal (hK : IsFullSymmetricBody K) :
    ∃ (w : Fin r → Fin r → ℤ) (L : Fin r → ℕ), LinearIndependent ℤ w ∧
      (∀ i, (L i : ℝ) • intVectorToReal (w i) ∈ (r ! ^ 2 : ℝ) • K) ∧
      ∀ v ∈ latticePoints K, ∃ n : Fin r → ℤ, (∀ i, |n i| ≤ L i) ∧ ∑ i, n i • w i = v := by
  have hr : finrank ℤ (standardIntegerLattice r) = r :=
    (ZLattice.rank ℝ _).trans (finrank_fin_fun ℝ)
  have hbal : Balanced ℝ K := by
    rintro c hc _ ⟨x, hx, rfl⟩
    exact smul_mem_of_abs_le_one hK.convex hK.neg_mem hx (by simpa using hc)
  have hfin : {x : standardIntegerLattice r | (x : Fin r → ℝ) ∈ K}.Finite := by
    refine Finite.of_finite_image ((hK.finite_latticePoints.image intVectorToReal).subset ?_)
      Subtype.val_injective.injOn
    rintro _ ⟨⟨x, hx⟩, hxK, rfl⟩
    obtain ⟨v, rfl⟩ := exists_intVectorToReal_of_mem_standardIntegerLattice hx
    exact ⟨v, hxK, rfl⟩
  obtain ⟨u, L, huM, hu, hL, hcover⟩ := exists_linearIndependent_mem_smul_forall_exists_sum_eq hr
    hK.convex hbal hK.isCompact hK.nonempty hfin
  choose w hw using fun i ↦ exists_intVectorToReal_of_mem_standardIntegerLattice (huM i)
  refine ⟨w, L, .of_comp intVectorToReal.toIntLinearMap ?_, fun i ↦ by rw [hw]; exact hL i, ?_⟩
  · simpa [Function.comp_def, hw] using hu
  · intro v hv
    obtain ⟨n, hn, hnv⟩ := hcover _ (intVectorToReal_mem_standardIntegerLattice v) hv
    refine ⟨n, hn, intVectorToReal_injective ?_⟩
    rw [map_sum, ← hnv]
    simp_rw [map_zsmul, hw]

private lemma balanced (hK : IsFullSymmetricBody K) : Balanced ℝ K := by
  rintro c hc _ ⟨x, hx, rfl⟩
  exact smul_mem_of_abs_le_one hK.convex hK.neg_mem hx (by simpa using hc)

/-- The count of the integer points of `(r * r! ^ 2) • K`. For `r = 0` both sides are `1`. -/
private lemma ncard_latticePoints_mul_factorial_sq_smul_le (hK : IsFullSymmetricBody K) :
    ((latticePoints ((r * r ! ^ 2 : ℝ) • K)).ncard : ℝ) ≤
      (r * (r + 2) / 2 * r ! ^ 2 : ℝ) ^ r * volume.real K := by
  rcases r.eq_zero_or_pos with rfl | hr
  · have h := hK.ncard_latticePoints_le
    have h₁ : (latticePoints K).ncard = 1 := by
      rw [ncard_eq_one]
      have h₀ : (0 : Fin 0 → ℤ) ∈ latticePoints K := by
        rw [mem_latticePoints, map_zero]
        exact hK.zero_mem
      exact ⟨0, (subsingleton_of_subsingleton).eq_singleton_of_mem h₀⟩
    grw [ncard_le_one_of_subsingleton]
    simpa [h₁] using h
  · grw [hK.ncard_latticePoints_smul_le (c := r * r ! ^ 2)
      (by exact_mod_cast Nat.mul_pos hr (pow_pos r.factorial_pos 2))]
    apply le_of_eq
    ring

/-! ## The progression -/

variable {G : Type*} [AddCommGroup G]

/-- Let `K ⊆ ℝ ^ r` be a full symmetric body, `1 ≤ t` and `ψ : (Fin r → ℤ) →+ G` injective on the
integer points of `(2 * t * r * r! ^ 2) • K`. Then `ψ '' latticePoints K` lies in a `t`-proper
progression of dimension at most `r` with at most `(r * (r + 2) / 2 * r! ^ 2) ^ r * vol K`
elements. -/
private lemma exists_tProperGAP_image_latticePoints_subset_of_injOn [DecidableEq G]
    (hK : IsFullSymmetricBody K) {t : ℕ} (ht : 1 ≤ t) {ψ : (Fin r → ℤ) →+ G}
    (hψ : InjOn ψ (latticePoints ((2 * t * r * r ! ^ 2 : ℝ) • K))) :
    ∃ Q : GAP G, Q.Proper t ∧ (∀ v ∈ latticePoints K, ψ v ∈ Q) ∧ Q.dim ≤ r ∧
      #Q.toFinset ≤ (r * (r + 2) / 2 * r ! ^ 2 : ℝ) ^ r * volume.real K := by
  obtain ⟨w, L, hw, hL, hcover⟩ := exists_linearIndependent_intVectorToReal hK
  have hbox (s : ℕ) (n : Fin r → ℤ) (hn : ∀ i, |n i| ≤ s * L i) :
      ∑ i, n i • w i ∈ latticePoints ((s * r * r ! ^ 2 : ℝ) • K) := by
    rw [mem_latticePoints, map_sum]
    simp_rw [map_zsmul]
    have h := sum_zsmul_mem_smul hK.convex (balanced hK) hK.nonempty (by positivity) hL
      (Nat.cast_nonneg s) (n := n) fun i ↦ by exact_mod_cast hn i
    rw [Fintype.card_fin] at h
    rwa [(by ring : (r * (s * r ! ^ 2) : ℝ) = s * r * r ! ^ 2)] at h
  have hsum (n : Fin r → ℤ) : ψ (∑ i, n i • w i) = GAP.stepsHom (fun i ↦ ψ (w i)) n := by
    rw [map_sum, GAP.stepsHom_apply]
    simp_rw [map_zsmul]
  have hinj : Function.Injective fun n : Fin r → ℤ ↦ ∑ i, n i • w i := by
    intro n m h
    have h' : ∑ i, (n - m) i • w i = 0 := by
      simpa [sub_smul, sub_eq_zero] using h
    ext i
    exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hw _ h' i)
  have hproper : (GAP.symmetric (fun i ↦ ψ (w i)) L).Proper t := by
    refine GAP.proper_symmetric fun n hn hn₀ ↦ ?_
    have hbox' (m : Fin r → ℤ) (hm : ∀ i, |m i| ≤ 2 * (t * L i)) :
        ∑ i, m i • w i ∈ latticePoints ((2 * t * r * r ! ^ 2 : ℝ) • K) := by
      have h := hbox (2 * t) m fun i ↦ (hm i).trans_eq (by push_cast; ring)
      rwa [Nat.cast_mul, Nat.cast_ofNat] at h
    exact congr_fun (hinj (hψ (hbox' n hn) (hbox' 0 fun i ↦ by
      rw [Pi.zero_apply, abs_zero]
      positivity)
      ((hsum n).trans (hn₀.trans (by simp)))))
  refine ⟨GAP.symmetric (fun i ↦ ψ (w i)) L, hproper, ?_, GAP.dim_symmetric.le, ?_⟩
  · intro v hv
    obtain ⟨n, hn, rfl⟩ := hcover v hv
    exact GAP.mem_symmetric.2 ⟨n, hn, (hsum n).symm⟩
  · refine le_trans (Nat.cast_le.2 ?_) (ncard_latticePoints_mul_factorial_sq_smul_le hK)
    have hfin : (latticePoints ((r * r ! ^ 2 : ℝ) • K)).Finite :=
      finite_latticePoints (hK.isCompact.smul _).isBounded
    refine le_trans ?_ (ncard_image_le (f := ψ) hfin)
    rw [← ncard_coe_finset]
    refine ncard_le_ncard (fun x hx ↦ ?_) (hfin.image ψ)
    obtain ⟨n, hn, rfl⟩ := GAP.mem_symmetric.1 (ConvexProgression.mem_toFinset.1 hx)
    exact ⟨_, by simpa using hbox 1 n (by simpa using hn), hsum n⟩

/-- **A proper progression from a convex progression.** Let `P` be a convex progression of
dimension `r` whose body is a full symmetric body, and let `1 ≤ t`. If `P` is
`(2 * t * r * r! ^ 2)`-proper, then it lies in a `t`-proper progression of dimension at most `r`
with at most `(r * (r + 2) / 2 * r! ^ 2) ^ r * vol P.body` elements. -/
lemma _root_.ConvexProgression.exists_tProperGAP_superset [DecidableEq G] {P : ConvexProgression G}
    (hP : IsFullSymmetricBody (P.body : Set (Fin P.dim → ℝ))) {t : ℕ} (ht : 1 ≤ t)
    (hPt : P.Proper (2 * t * P.dim * P.dim.factorial ^ 2)) :
    ∃ Q : GAP G, Q.Proper t ∧ (∀ x ∈ P, x ∈ Q) ∧ Q.dim ≤ P.dim ∧
      #Q.toFinset ≤ (P.dim * (P.dim + 2) / 2 * P.dim.factorial ^ 2 : ℝ) ^ P.dim *
        volume.real (P.body : Set (Fin P.dim → ℝ)) := by
  obtain ⟨Q, hQ, hPQ, hQdim, hQcard⟩ := exists_tProperGAP_image_latticePoints_subset_of_injOn hP
    ht (ConvexProgression.proper_iff_injOn.1 hPt)
  refine ⟨P.origin +ᵥ Q, (GAP.proper_vadd_iff t _ Q).2 hQ, ?_, hQdim, ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := ConvexProgression.mem_iff_exists_latticePoints.1 hx
    exact GAP.mem_vadd.2 ⟨_, hPQ v hv, rfl⟩
  · rwa [GAP.toFinset_vadd, Finset.card_vadd_finset]

end

end ChangFreimanRuzsa
