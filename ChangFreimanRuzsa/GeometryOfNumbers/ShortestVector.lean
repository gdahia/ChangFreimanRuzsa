/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Finiteness.Defs
import ChangFreimanRuzsa.GeometryOfNumbers.BalancedConvex
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# A shortest nonzero lattice vector and the projection along it

Let `K` be a compact balanced convex set in a real vector space `V` and let `M` be a finitely
generated subgroup of `V` with finitely many points in `K`. Among the nonzero points of `M` in the
dilates of `K` there is one, `w`, that lies in the smallest dilate `l • K`. A real multiple of `w`
lies in `M` only if it is an integer multiple, because otherwise its difference with the nearest
integer multiple would be a nonzero point of `M` in `(l / 2) • K`. Hence a linear map whose kernel
is spanned by `w` maps `M` onto a group of rank one less.

## Main definitions

* `IsShortest K M w l`: the point `w ≠ 0` of `M` lies in `l • K`, and no nonzero point of `M` lies
  in a smaller dilate of `K`.

## Main statements

* `exists_isShortest`: the existence of `w`.
* `finrank_map_add_one`: the rank of the projection of `M` along `w`.
-/

public section

open Module
open scoped Pointwise

namespace ChangFreimanRuzsa

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {M : Submodule ℤ V} {w : V}
  {l : ℝ}

/-- The nonzero point `w` of `M` lies in `l • K`, where `0 < l`, and no nonzero point of `M` lies in
a smaller dilate of `K`. -/
structure IsShortest (K : Set V) (M : Submodule ℤ V) (w : V) (l : ℝ) : Prop where
  mem : w ∈ M
  ne_zero : w ≠ 0
  pos : 0 < l
  mem_smul : w ∈ l • K
  le_of_mem_smul : ∀ x ∈ M, x ≠ 0 → ∀ a : ℝ, 0 ≤ a → x ∈ a • K → l ≤ a

/-- A nonzero point `x` of a dilate of a compact set `K` lies in a smallest dilate of `K`. -/
private lemma exists_pos_mem_smul_forall_le [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (hKc : IsCompact K) {x : V} (hx : x ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hxc : x ∈ c • K) : ∃ l : ℝ, 0 < l ∧ x ∈ l • K ∧ ∀ a : ℝ, 0 ≤ a → x ∈ a • K → l ≤ a := by
  have hinv {a : ℝ} (ha : 0 ≤ a) (hxa : x ∈ a • K) : 0 < a⁻¹ ∧ a⁻¹ • x ∈ K := by
    have ha' : a ≠ 0 := by
      rintro rfl
      exact hx (Set.zero_smul_set_subset K hxa)
    exact ⟨inv_pos.2 (ha.lt_of_ne' ha'), (Set.mem_smul_set_iff_inv_smul_mem₀ ha' _ _).1 hxa⟩
  obtain ⟨b, hb, hmax⟩ := ((isClosedEmbedding_smul_left hx).isCompact_preimage hKc).exists_isMaxOn
    ⟨c⁻¹, (hinv hc hxc).2⟩ continuousOn_id
  have hb₀ : 0 < b := (hinv hc hxc).1.trans_le (hmax (hinv hc hxc).2)
  refine ⟨b⁻¹, inv_pos.2 hb₀, (Set.mem_inv_smul_set_iff₀ hb₀.ne' _ _).2 hb, fun a ha hxa ↦ ?_⟩
  exact inv_le_of_inv_le₀ (inv_pos.1 (hinv ha hxa).1) (hmax (hinv ha hxa).2)

/-- If `M` has finitely many points in `K` and a nonzero point `v` in `c • K`, then it has a
shortest nonzero point. -/
lemma exists_isShortest [Module.Finite ℤ M] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [ContinuousSMul ℝ V] [T2Space V] (hK : Convex ℝ K) (hK' : Balanced ℝ K) (hKc : IsCompact K)
    (hfin : {x : M | (x : V) ∈ K}.Finite) {v : V} (hv : v ∈ M) (hv₀ : v ≠ 0) {c : ℝ} (hc : 0 ≤ c)
    (hvK : v ∈ c • K) : ∃ w l, IsShortest K M w l ∧ l ≤ c := by
  set S : Set M := {x | (x : V) ∈ c • K ∧ (x : V) ≠ 0}
  have hS : S.Finite := (finite_setOf_mem_smul hK hK' hfin c).subset fun x hx ↦ hx.1
  choose! g hg₀ hg hgmin using fun (x : M) (hx : x ∈ S) ↦
    exists_pos_mem_smul_forall_le hKc hx.2 hc hx.1
  obtain ⟨w, hw, hmin⟩ := hS.exists_minimalFor g S ⟨⟨v, hv⟩, hvK, hv₀⟩
  have hwc := hgmin w hw c hc hw.1
  refine ⟨w, g w, ⟨w.property, hw.2, hg₀ w hw, hg w hw, fun x hx hx₀ a ha hxa ↦ ?_⟩, hwc⟩
  rcases le_total a c with hac | hca
  · have hxS : (⟨x, hx⟩ : M) ∈ S := ⟨mem_smul_of_le hK' ha hac hxa, hx₀⟩
    exact (le_of_not_gt fun h ↦ h.not_ge (hmin hxS h.le)).trans (hgmin _ hxS a ha hxa)
  · exact hwc.trans hca

/-- A real multiple of a shortest point of `M` lies in `M` only if it is an integer multiple. -/
lemma IsShortest.exists_intCast_eq (hw : IsShortest K M w l) (hK' : Balanced ℝ K) {t : ℝ}
    (ht : t • w ∈ M) : ∃ n : ℤ, (n : ℝ) = t := by
  refine ⟨round t, (sub_eq_zero.1 ?_).symm⟩
  by_contra h
  have hmem : (t - round t) • w ∈ M := by
    rw [sub_smul, Int.cast_smul_eq_zsmul]
    exact M.sub_mem ht (M.smul_mem _ hw.mem)
  have := hw.le_of_mem_smul _ hmem (smul_ne_zero h hw.ne_zero) (l / 2) (by linarith [hw.pos])
    (smul_mem_smul_of_abs_mul_le hK' hw.mem_smul (by
      rw [abs_mul, abs_of_pos hw.pos]
      nlinarith [abs_sub_round t, hw.pos]))
  linarith [hw.pos]

/-- There is a projection of `V` along `w`. -/
lemma exists_ker_eq_span_singleton (w : V) :
    ∃ p : V →ₗ[ℝ] V, LinearMap.ker p = Submodule.span ℝ {w} := by
  obtain ⟨Q, hQ⟩ := (Submodule.span ℝ {w}).exists_isCompl
  exact ⟨_, Submodule.ker_projection hQ.symm⟩

/-- If the kernel of `p` is spanned by a point `w ≠ 0` of `M` whose only real multiples in `M` are
the integer multiples, then `M.map p` has rank one less than `M`. -/
lemma finrank_map_add_one [Module.Finite ℤ M] {W : Type*} [AddCommGroup W] [Module ℝ W]
    {p : V →ₗ[ℝ] W} (hp : LinearMap.ker p = Submodule.span ℝ {w}) (hw : w ∈ M) (hw₀ : w ≠ 0)
    (hint : ∀ t : ℝ, t • w ∈ M → ∃ n : ℤ, (n : ℝ) = t) :
    finrank ℤ (M.map (p.restrictScalars ℤ)) + 1 = finrank ℤ M := by
  set f : M →ₗ[ℤ] W := (p.restrictScalars ℤ).domRestrict M
  have hker : LinearMap.ker f = Submodule.span ℤ {⟨w, hw⟩} := by
    ext ⟨x, hx⟩
    rw [LinearMap.mem_ker, Submodule.mem_span_singleton]
    refine ⟨fun h ↦ ?_, ?_⟩
    · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (hp ▸ LinearMap.mem_ker.2 h :
        x ∈ Submodule.span ℝ {w})
      obtain ⟨n, rfl⟩ := hint t hx
      exact ⟨n, Subtype.ext (Int.cast_smul_eq_zsmul ℝ n w).symm⟩
    · rintro ⟨n, hn⟩
      have hpw : p w = 0 := LinearMap.mem_ker.1 (hp ▸ Submodule.mem_span_singleton_self w)
      rw [← hn, map_zsmul]
      exact (congr_arg (n • ·) hpw).trans (smul_zero n)
  have hrange : LinearMap.range f = M.map (p.restrictScalars ℤ) := LinearMap.range_domRestrict _ _
  have hrank : finrank ℤ (Submodule.span ℤ {(⟨w, hw⟩ : M)}) = 1 := by
    have : HasUniqueDiv V := .of_isTorsionFree ℝ V
    simpa using finrank_span_set_eq_card (LinearIndepOn.singleton (R := ℤ) (v := id)
      (fun h ↦ hw₀ (congr_arg Subtype.val h) : id (⟨w, hw⟩ : M) ≠ 0))
  rw [← hrange, ← f.quotKerEquivRange.finrank_eq, ← hrank, ← hker,
    Submodule.finrank_quotient_add_finrank]

end ChangFreimanRuzsa
