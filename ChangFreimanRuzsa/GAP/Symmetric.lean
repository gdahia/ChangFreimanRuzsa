/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.GAP.Basic

/-!
# Symmetric progressions

Let `x : ι → G` be steps in an abelian group, indexed by a finite type, and let `L : ι → ℕ`. The
symmetric progression `GAP.symmetric x L` consists of the combinations `∑ i, n i • x i` with
`|n i| ≤ L i`. It is the progression of differences of the progression with origin `0`, steps `x`
and bounds `L`. Its size is `∏ i, (2 * L i + 1)`, and it is `t`-proper as soon as the steps admit no
nonzero relation with `|n i| ≤ 2 * (t * L i)`.

## Main definitions

* `GAP.symmetric x L`: the symmetric progression with steps `x` and half-widths `L`.

## Main statements

* `GAP.mem_symmetric`: the elements of the progression are the combinations of its steps with
  coefficients `|n i| ≤ L i`.
* `GAP.isProper_symmetric`: a condition for `t`-properness.
-/

public section

namespace GAP

variable {ι G : Type*} [Fintype ι] [AddCommGroup G] {x : ι → G} {L : ι → ℕ}

/-- The progression with steps `x` whose `i`-th coefficient `n i` ranges over `|n i| ≤ L i`. -/
@[expose]
def symmetric (x : ι → G) (L : ι → ℕ) : GAP ι G := subSelf ⟨0, x, L⟩

lemma size_symmetric : (symmetric x L).size = ∏ i, (2 * L i + 1) := rfl

/-- The point of the symmetric progression with coefficients `w` is the combination of its steps
with coefficients `w i - L i`. -/
private lemma point_symmetric (w : ι → ℕ) :
    (symmetric x L).point w = ∑ i, ((w i : ℤ) - L i) • x i := by
  simp [symmetric, point, sub_smul, neg_add_eq_sub]

/-- The elements of the symmetric progression are the combinations of its steps with coefficients
`n i` satisfying `|n i| ≤ L i`. -/
lemma mem_symmetric {y : G} :
    y ∈ symmetric x L ↔ ∃ n : ι → ℤ, (∀ i, |n i| ≤ L i) ∧ ∑ i, n i • x i = y := by
  rw [mem_iff_exists_point]
  constructor
  · rintro ⟨w, hw : ∀ i, w i ≤ 2 * L i, rfl⟩
    exact ⟨fun i ↦ (w i : ℤ) - L i, fun i ↦ by grind [abs_le, hw i], (point_symmetric w).symm⟩
  · rintro ⟨n, hn, rfl⟩
    refine ⟨fun i ↦ (n i + L i).toNat, fun i ↦ (by grind [abs_le, hn i] : _ ≤ 2 * L i), ?_⟩
    rw [point_symmetric]
    congr with i
    rw [Int.toNat_of_nonneg (by grind [abs_le, hn i]), add_sub_cancel_right]

/-- The symmetric progression is `t`-proper as soon as its steps admit no nonzero relation with
coefficients `|n i| ≤ 2 * (t * L i)`. -/
lemma isProper_symmetric {t : ℕ}
    (h : ∀ n : ι → ℤ, (∀ i, |n i| ≤ 2 * (t * L i)) → ∑ i, n i • x i = 0 → ∀ i, n i = 0) :
    (symmetric x L).IsProper t := by
  rw [isProper_natCast_iff_relations]
  intro v hv hvL
  rw [relations, AddMonoidHom.mem_ker, stepsHom_apply] at hv
  ext i
  refine h v ?_ hv i
  intro j
  have hj := hvL j
  simp only [symmetric, subSelf_bound, Pi.smul_apply, smul_eq_mul] at hj
  push_cast at hj
  linarith

end GAP
