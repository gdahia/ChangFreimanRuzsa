/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import Mathlib.Analysis.LocallyConvex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Finiteness.Defs
import Mathlib.Data.Nat.Totient
import Mathlib.GroupTheory.GroupAction.Pointwise
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition

/-!
# Lattice points of the dilates of a balanced convex set

Let `K` be a balanced convex set in a real vector space `V` and let `M` be a finitely generated
subgroup of `V`, given as a `ℤ`-submodule. This file bounds the number of points of `M` in the
dilates of `K` by the number of points of `M` in `K`, without volumes. Two points of `(k / 2) • K`
that are congruent modulo `k • M` differ by `k` times a point of `M` in `K`, so `(k / 2) • K` has at
most `k ^ finrank ℤ M` times as many points of `M` as `K`.

It also shows that the points of `M` in `K` control those of a projection. If a linear map `p` has
kernel spanned by a point `w` of `M` in `c • K`, then every point of `p '' M` in `a • p '' K` is the
image of a point of `M` in `(a + c / 2) • K`.

## Main statements

* `finite_setOf_mem_smul` and `ncard_setOf_mem_smul_le`: the points of `M` in `(k / 2) • K`.
* `exists_mem_smul_of_mem_map`: lifting lattice points along a projection.
-/

public section

open Module
open scoped Pointwise

namespace ChangFreimanRuzsa

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {K : Set V} {a b c : ℝ} {x y : V}

/-! ### Dilates of a balanced convex set -/

lemma smul_mem_smul_of_abs_mul_le (hK : Balanced ℝ K) (hx : x ∈ a • K) {t : ℝ} (h : |t * a| ≤ b) :
    t • x ∈ b • K := by
  have hsub := hK.smul_mono (a := t * a) (b := b)
    (by simpa only [Real.norm_eq_abs] using h.trans (le_abs_self b))
  rw [mul_smul] at hsub
  exact hsub (Set.smul_mem_smul_set hx)

lemma mem_smul_of_le (hK : Balanced ℝ K) (ha : 0 ≤ a) (hab : a ≤ b) (hx : x ∈ a • K) :
    x ∈ b • K := by
  simpa using smul_mem_smul_of_abs_mul_le hK hx (t := 1) (by rwa [one_mul, abs_of_nonneg ha])

lemma add_mem_add_smul (hK : Convex ℝ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : x ∈ a • K)
    (hy : y ∈ b • K) : x + y ∈ (a + b) • K := by
  rw [hK.add_smul ha hb]
  exact Set.add_mem_add hx hy

lemma sub_mem_add_smul (hK : Convex ℝ K) (hK' : Balanced ℝ K) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : x ∈ a • K) (hy : y ∈ b • K) : x - y ∈ (a + b) • K := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ y]
  exact add_mem_add_smul hK ha hb hx
    (smul_mem_smul_of_abs_mul_le hK' hy (by simp [abs_of_nonneg hb]))

/-- If `x i ∈ a i • K` and `|t i * a i| ≤ c` for all `i`, then `∑ i, t i • x i` lies in the dilate
of `K` by `card ι * c`. -/
lemma sum_smul_mem_smul (hK : Convex ℝ K) (hK' : Balanced ℝ K) (hne : K.Nonempty) {ι : Type*}
    [Fintype ι] {x : ι → V} {a t : ι → ℝ} (hx : ∀ i, x i ∈ a i • K) (hc : 0 ≤ c)
    (ht : ∀ i, |t i * a i| ≤ c) : ∑ i, t i • x i ∈ (Fintype.card ι * c) • K := by
  suffices h : ∀ s : Finset ι, ∑ i ∈ s, t i • x i ∈ (s.card * c) • K from h Finset.univ
  intro s
  induction s using Finset.cons_induction with
  | empty => simp [Set.zero_smul_set hne]
  | cons i s hi ih =>
    rw [Finset.sum_cons, Finset.card_cons, Nat.cast_succ, add_one_mul, add_comm (t i • x i)]
    exact add_mem_add_smul hK (by positivity) hc ih
      (smul_mem_smul_of_abs_mul_le hK' (hx i) (ht i))

/-- If `L i • w i ∈ c • K` and `|n i| ≤ s * L i` for all `i`, then `∑ i, n i • w i` lies in the
dilate of `K` by `card ι * (s * c)`. -/
lemma sum_zsmul_mem_smul (hK : Convex ℝ K) (hK' : Balanced ℝ K) (hne : K.Nonempty) {ι : Type*}
    [Fintype ι] {w : ι → V} {L : ι → ℕ} (hc : 0 ≤ c) (hw : ∀ i, (L i : ℝ) • w i ∈ c • K) {s : ℝ}
    (hs : 0 ≤ s) {n : ι → ℤ} (hn : ∀ i, |(n i : ℝ)| ≤ s * L i) :
    ∑ i, n i • w i ∈ (Fintype.card ι * (s * c)) • K := by
  convert sum_smul_mem_smul hK hK' hne hw (t := fun i ↦ (n i / L i : ℝ)) (mul_nonneg hs hc) ?_
    using 2 with i
  · rcases (L i).eq_zero_or_pos with hL | hL
    · obtain h : n i = 0 := by simpa [hL] using hn i
      simp [h]
    · rw [smul_smul, div_mul_cancel₀ _ (Nat.cast_ne_zero.2 hL.ne'), Int.cast_smul_eq_zsmul]
  · intro i
    rw [abs_mul, abs_div, Nat.abs_cast, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_right (div_le_of_le_mul₀ (Nat.cast_nonneg _) hs (hn i)) hc

/-! ### Counting lattice points in dilates -/

variable {M : Submodule ℤ V}

/-- A finitely generated subgroup of a real vector space is free. -/
instance free_of_finite_int [Module.Finite ℤ M] : Module.Free ℤ M :=
  have : HasUniqueDiv V := .of_isTorsionFree ℝ V
  inferInstance

/-- Points of `M` in `(k / 2) • K` that are congruent modulo `k • M` differ by `k` times a point of
`M` in `K`, so `M ∩ (k / 2) • K` injects into `(Fin r → ZMod k) × (M ∩ K)`. -/
private lemma exists_injOn_setOf_mem_smul [Module.Finite ℤ M] (hK : Convex ℝ K)
    (hK' : Balanced ℝ K) {k : ℕ} (hk : k ≠ 0) :
    ∃ g : M → (Fin (finrank ℤ M) → ZMod k) × M,
      Set.InjOn g {x | (x : V) ∈ (k / 2 : ℝ) • K} ∧
      Set.MapsTo g {x | (x : V) ∈ (k / 2 : ℝ) • K} (Set.univ ×ˢ {x : M | (x : V) ∈ K}) := by
  set S : Set M := {x | (x : V) ∈ (k / 2 : ℝ) • K}
  let B := finBasis ℤ M
  let cl : M → Fin (finrank ℤ M) → ZMod k := fun x i ↦ B.repr x i
  have hcl {x y : M} (h : cl x = cl y) : ∃ z : M, x - y = (k : ℤ) • z := by
    choose z hz using fun i ↦ (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ k).1 (congr_fun h i).symm
    refine ⟨∑ i, z i • B i, B.repr.injective ?_⟩
    ext i
    simp [hz, B.repr_sum_self, -map_sum]
  have hinv (x : M) (hx : x ∈ S) : cl (Function.invFunOn cl S (cl x)) = cl x :=
    Function.invFunOn_eq ⟨x, hx, rfl⟩
  have hmem (x : M) (hx : x ∈ S) : Function.invFunOn cl S (cl x) ∈ S :=
    Function.invFunOn_mem ⟨x, hx, rfl⟩
  choose! z hz using fun x (hx : x ∈ S) ↦ hcl (hinv x hx).symm
  refine ⟨fun x ↦ (cl x, z x), ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 hxy
    have h₁ : cl x = cl y := h₁
    have h₂ : z x = z y := h₂
    have h := hz x hx
    rw [h₂, ← hz y hy, h₁] at h
    exact sub_left_injective h
  · intro x hx
    refine ⟨Set.mem_univ _, ?_⟩
    have hk' : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk
    have h := sub_mem_add_smul hK hK' (by positivity) (by positivity) hx (hmem x hx)
    have hzx : (x : V) - Function.invFunOn cl S (cl x) = (k : ℝ) • (z x : V) := by
      rw [← Submodule.coe_sub, hz x hx, Submodule.coe_smul, natCast_zsmul, Nat.cast_smul_eq_nsmul]
    rwa [hzx, add_halves, Set.smul_mem_smul_set_iff₀ hk'] at h

/-- If `K` contains finitely many points of `M`, then so do its dilates. -/
lemma finite_setOf_mem_smul [Module.Finite ℤ M] (hK : Convex ℝ K) (hK' : Balanced ℝ K)
    (hfin : {x : M | (x : V) ∈ K}.Finite) (a : ℝ) : {x : M | (x : V) ∈ a • K}.Finite := by
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * |a|)
  have hk0 : k ≠ 0 := by
    rintro rfl
    simp only [CharP.cast_eq_zero] at hk
    linarith [abs_nonneg a]
  have : NeZero k := ⟨hk0⟩
  obtain ⟨g, hg, hmaps⟩ := exists_injOn_setOf_mem_smul (M := M) hK hK' hk0
  refine (Set.Finite.of_injOn hmaps hg (Set.finite_univ.prod hfin)).subset fun x hx ↦ ?_
  simpa using smul_mem_smul_of_abs_mul_le hK' hx (t := 1) (b := k / 2) (by rw [one_mul]; linarith)

/-- The dilate `(k / 2) • K` has at most `k ^ finrank ℤ M` times as many points of `M` as `K`. -/
lemma ncard_setOf_mem_smul_le [Module.Finite ℤ M] (hK : Convex ℝ K) (hK' : Balanced ℝ K)
    (hfin : {x : M | (x : V) ∈ K}.Finite) {k : ℕ} (hk : k ≠ 0) (ha : 0 ≤ a) (hak : 2 * a ≤ k) :
    {x : M | (x : V) ∈ a • K}.ncard ≤ k ^ finrank ℤ M * {x : M | (x : V) ∈ K}.ncard := by
  have : NeZero k := ⟨hk⟩
  obtain ⟨g, hg, hmaps⟩ := exists_injOn_setOf_mem_smul (M := M) hK hK' hk
  have h := Set.ncard_le_ncard_of_injOn g hmaps hg (Set.finite_univ.prod hfin)
  rw [Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card,
    Fintype.card_fin] at h
  refine (Set.ncard_le_ncard (fun x hx ↦ ?_) (finite_setOf_mem_smul hK hK' hfin _)).trans h
  exact mem_smul_of_le hK' ha (by linarith) hx

/-! ### Lattice points of a projection -/

/-- Let the kernel of `p` be spanned by a point `w` of `M` in `c • K`. Then every point of `M.map p`
in `a • p '' K` is the image of a point of `M` in `(a + c / 2) • K`: subtract a multiple of `w` from
a preimage. -/
lemma exists_mem_smul_of_mem_map {W : Type*} [AddCommGroup W] [Module ℝ W] {p : V →ₗ[ℝ] W} {w : V}
    (hp : LinearMap.ker p = Submodule.span ℝ {w}) (hK : Convex ℝ K) (hK' : Balanced ℝ K)
    (hw : w ∈ M) (hc : 0 ≤ c) (hwK : w ∈ c • K) (ha : 0 ≤ a) {y : W}
    (hy : y ∈ M.map (p.restrictScalars ℤ)) (hyK : y ∈ a • p '' K) :
    ∃ x ∈ M, x ∈ (a + c / 2) • K ∧ p x = y := by
  have hpw : p w = 0 := by
    rw [← LinearMap.mem_ker, hp]
    exact Submodule.mem_span_singleton_self w
  obtain ⟨x, hx, rfl⟩ := hy
  rw [← image_smul_set] at hyK
  obtain ⟨u, hu, hux⟩ := hyK
  obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.1
    (hp ▸ (LinearMap.mem_ker.2 (by simpa [sub_eq_zero] using hux.symm) :
      x - u ∈ LinearMap.ker p))
  refine ⟨x - round t • w, M.sub_mem hx (M.smul_mem _ hw), ?_, by simp [hpw]⟩
  convert add_mem_add_smul hK ha (by positivity) hu
    (smul_mem_smul_of_abs_mul_le hK' hwK (t := t - round t) (b := c / 2) ?_) using 1
  · rw [sub_smul, ht, Int.cast_smul_eq_zsmul]
    abel
  · rw [abs_mul, abs_of_nonneg hc]
    nlinarith [abs_sub_round t]

/-- In the situation of `exists_mem_smul_of_mem_map`, if `K` contains finitely many points of `M`,
then `p '' K` contains finitely many points of `M.map p`. -/
lemma finite_setOf_mem_image [Module.Finite ℤ M] {W : Type*} [AddCommGroup W] [Module ℝ W]
    {p : V →ₗ[ℝ] W} {w : V} (hp : LinearMap.ker p = Submodule.span ℝ {w}) (hK : Convex ℝ K)
    (hK' : Balanced ℝ K) (hfin : {x : M | (x : V) ∈ K}.Finite) (hw : w ∈ M) (hc : 0 ≤ c)
    (hwK : w ∈ c • K) : {y : M.map (p.restrictScalars ℤ) | (y : W) ∈ p '' K}.Finite := by
  refine ((finite_setOf_mem_smul hK hK' hfin (1 + c / 2)).image
    ((p.restrictScalars ℤ).submoduleMap M)).subset ?_
  intro y hy
  obtain ⟨x, hx, hxK, hxy⟩ := exists_mem_smul_of_mem_map hp hK hK' hw hc hwK zero_le_one y.property
    (by rwa [one_smul])
  exact ⟨⟨x, hx⟩, hxK, Subtype.ext hxy⟩

end ChangFreimanRuzsa
