/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.GAP.Basic
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Generalized arithmetic progressions

A generalized arithmetic progression `P : GAP ι G` has an origin, steps and bounds indexed by a
finite type `ι`, and its points are the `P.origin + ∑ i, w i • P.step i` with `w ≤ P.bound`. This
file adds to its API the count of the points of a proper progression and the change of the index
type, which turns a progression with `Fintype.card ι` steps into one with steps indexed by
`Fin (Fintype.card ι)`.

## Main definitions

* `GAP.reindex e P`: the progression `P` with its steps indexed by `κ`, for `e : ι ≃ κ`.

## Main statements

* `GAP.isProper_one_iff_card_eq_size`: a progression is proper if and only if it has `P.size`
  points.
* `GAP.pointFinset_reindex`: a progression and its reindexing have the same points.
-/

public section

open Finset

namespace GAP

variable {ι κ G : Type*} [Fintype ι] [Fintype κ] [AddCommGroup G]

lemma nonempty_pointFinset (P : GAP ι G) : P.pointFinset.Nonempty :=
  ⟨P.origin, by simp⟩

/-- A progression has finitely many points and at least one, so their number `ncard` is not `0`. -/
lemma ncard_ne_zero (P : GAP ι G) : (P : Set G).ncard ≠ 0 := by
  rw [← card_pointFinset]
  exact P.nonempty_pointFinset.card_ne_zero

/-- A progression is proper if and only if it has as many points as coefficient vectors. -/
lemma isProper_one_iff_card_eq_size {P : GAP ι G} : P.IsProper 1 ↔ #P.pointFinset = P.size := by
  rw [card_pointFinset, ← ncard_coeffs]
  exact P.toConvexProgression.isProper_one_iff_ncard

/-- The progression `P` with its steps indexed by `κ` instead of `ι`. -/
@[expose, simps]
def reindex (e : ι ≃ κ) (P : GAP ι G) : GAP κ G where
  origin := P.origin
  step := P.step ∘ e.symm
  bound := P.bound ∘ e.symm

omit [AddCommGroup G] in
@[simp]
lemma size_reindex (e : ι ≃ κ) (P : GAP ι G) : (P.reindex e).size = P.size :=
  e.symm.prod_comp fun i ↦ P.bound i + 1

lemma mem_reindex {e : ι ≃ κ} {P : GAP ι G} {x : G} : x ∈ P.reindex e ↔ x ∈ P := by
  rw [mem_iff_exists_point, mem_iff_exists_point]
  refine (e.symm.arrowCongr (.refl ℕ)).exists_congr fun w ↦ and_congr ?_ ?_
  · simp [Pi.le_def, e.symm.forall_congr_left]
  · simp [point, ← e.sum_comp]

@[simp]
lemma pointFinset_reindex (e : ι ≃ κ) (P : GAP ι G) :
    (P.reindex e).pointFinset = P.pointFinset := by
  ext
  simp [mem_reindex]

end GAP
