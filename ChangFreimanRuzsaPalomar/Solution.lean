/-
Copyright (c) 2026 Gabriel Dahia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gabriel Dahia
-/
module

public import AddCombi.GAP.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Module.ZLattice.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import ChangFreimanRuzsa.Explicit
import ChangFreimanRuzsa.GAP.Basic

/-!
# Chang's theorem and the Bogolyubov–Ruzsa lemma

The statements of `Challenge.lean`, which are the results of the library with the same names
without the prime. The definitions `ConvexProgression`, `ConvexProgression.coeffs`,
`ConvexProgression.IsProper`, `GAP`, `GAP.stepsHom`, `GAP.toConvexProgression`, `GAP.IsProper` and
`GAP.pointSet` are those of add-combi. The library states the results with the finset
`GAP.pointFinset` of the points in place of the set `GAP.pointSet`.
-/

public section

open Finset
open scoped Pointwise

namespace ChangFreimanRuzsa

/-- **Bogolyubov–Ruzsa lemma** for sets of integers, with the bounds of Chang. If a finite nonempty
set `X` of integers satisfies `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, then `2 • X - 2 • X` contains a
proper generalized arithmetic progression `Q` of dimension at most
`3 * 10 ^ 5 * κ * (1 + Real.log κ)` with
`#X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set ℤ).ncard`. -/
theorem exists_proper_gap_subset_nsmul_sub_nsmul_dim_le_card_le' {κ : ℝ} (X : Finset ℤ)
    (hX : X.Nonempty) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) :
    ∃ (d : ℕ) (Q : GAP (Fin d) ℤ), Q.IsProper 1 ∧ (Q : Set ℤ) ⊆ (2 • X - 2 • X : Finset ℤ) ∧
      d ≤ 3 * 10 ^ 5 * κ * (1 + Real.log κ) ∧
      #X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set ℤ).ncard := by
  simpa only [← coe_subset, GAP.coe_pointFinset, GAP.card_pointFinset] using
    exists_proper_gap_subset_nsmul_sub_nsmul_dim_le_card_le X hX hκ hXX

/-- **Bogolyubov–Ruzsa lemma** in `ZMod q` for a prime `q`, with the bounds of Chang. If a nonempty
set `X` satisfies `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, then `2 • X - 2 • X` contains a proper
generalized arithmetic progression `Q` of dimension at most `3 * 10 ^ 5 * κ * (1 + Real.log κ)`
with `#X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set (ZMod q)).ncard`. -/
theorem exists_proper_gap_zmod_subset_nsmul_sub_nsmul_dim_le_card_le' {q : ℕ} {κ : ℝ}
    (X : Finset (ZMod q)) (hq : q.Prime) (hX : X.Nonempty) (hκ : 2 ≤ κ)
    (hXX : #(X + X) ≤ κ * #X) :
    ∃ (d : ℕ) (Q : GAP (Fin d) (ZMod q)), Q.IsProper 1 ∧
      (Q : Set (ZMod q)) ⊆ (2 • X - 2 • X : Finset (ZMod q)) ∧
      d ≤ 3 * 10 ^ 5 * κ * (1 + Real.log κ) ∧
      #X ≤ Real.exp (2 * 10 ^ 7 * κ * (1 + Real.log κ) ^ 2) * (Q : Set (ZMod q)).ncard := by
  simpa only [← coe_subset, GAP.coe_pointFinset, GAP.card_pointFinset] using
    exists_proper_gap_zmod_subset_nsmul_sub_nsmul_dim_le_card_le X hq hX hκ hXX

/-- **Chang's theorem** for sets of integers. Let `2 ≤ t`. A finite nonempty set `X` of integers
with `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, is contained in a `t`-proper generalized arithmetic
progression of dimension at most `2 * κ - 1` with at most
`Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_subset_dim_le_card_le' {t : ℕ} {κ : ℝ} (X : Finset ℤ) (hX : X.Nonempty)
    (ht : 2 ≤ t) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) :
    ∃ (d : ℕ) (P : GAP (Fin d) ℤ), P.IsProper t ∧ (X : Set ℤ) ⊆ P ∧
      d ≤ 2 * κ - 1 ∧ (P : Set ℤ).ncard ≠ 0 ∧
      (P : Set ℤ).ncard ≤
        Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X := by
  simpa only [← coe_subset, GAP.coe_pointFinset, GAP.card_pointFinset, ne_eq,
    GAP.ncard_ne_zero, not_false_eq_true, true_and] using
    exists_tProperGAP_subset_dim_le_card_le X hX ht hκ hXX

/-- **Chang's theorem** in `ZMod q` for a prime `q`. Let `2 ≤ t`. A set `X` with
`#(X + X) ≤ κ * #X`, where `2 ≤ κ`, with at least `7 * 10 ^ 7 * κ ^ 2` elements and with
`Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q`, is contained in a
`t`-proper generalized arithmetic progression of dimension at most `2 * κ - 1` with at most
`Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_zmod_subset_dim_le_card_le' {q t : ℕ} {κ : ℝ} (X : Finset (ZMod q))
    (hq : q.Prime) (ht : 2 ≤ t) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X)
    (hXlower : 7 * 10 ^ 7 * κ ^ 2 ≤ #X)
    (hXupper : Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q) :
    ∃ (d : ℕ) (Q : GAP (Fin d) (ZMod q)), Q.IsProper t ∧ (X : Set (ZMod q)) ⊆ Q ∧
      d ≤ 2 * κ - 1 ∧ (Q : Set (ZMod q)).ncard ≠ 0 ∧
      (Q : Set (ZMod q)).ncard ≤
        Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X := by
  simpa only [← coe_subset, GAP.coe_pointFinset, GAP.card_pointFinset, ne_eq,
    GAP.ncard_ne_zero, not_false_eq_true, true_and] using
    exists_tProperGAP_zmod_subset_dim_le_card_le X hq ht hκ hXX hXlower hXupper

/-- **Chang's theorem** for sets of integers, with the dimension bound of Green and Tao. Let
`2 ≤ t`. A finite set `X` of integers with `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, and with
`κ * (2 * κ - 1) ≤ ε * #X` is contained in a `t`-proper generalized arithmetic progression of
dimension at most `⌊κ - 1 + ε⌋₊` with at most
`Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_subset_dim_le_floor_card_le' {t : ℕ} {κ ε : ℝ} (X : Finset ℤ) (ht : 2 ≤ t)
    (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X) (hXε : κ * (2 * κ - 1) ≤ ε * #X) :
    ∃ (d : ℕ) (P : GAP (Fin d) ℤ), P.IsProper t ∧ (X : Set ℤ) ⊆ P ∧
      d ≤ ⌊κ - 1 + ε⌋₊ ∧ (P : Set ℤ).ncard ≠ 0 ∧
      (P : Set ℤ).ncard ≤
        Real.exp (2 * 10 ^ 11 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X := by
  simpa only [← coe_subset, GAP.coe_pointFinset, GAP.card_pointFinset, ne_eq,
    GAP.ncard_ne_zero, not_false_eq_true, true_and] using
    exists_tProperGAP_subset_dim_le_floor_card_le X ht hκ hXX hXε

/-- **Chang's theorem** in `ZMod q` for a prime `q`, with the dimension bound of Green and Tao. Let
`2 ≤ t`. A set `X` with `#(X + X) ≤ κ * #X`, where `2 ≤ κ`, with at least `7 * 10 ^ 7 * κ ^ 2`
elements, with `Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q`
and with `κ * (2 * κ - 1) ≤ ε * #X` is contained in a `t`-proper generalized arithmetic progression
of dimension at most `⌊κ - 1 + ε⌋₊` with at most
`Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X` points. -/
theorem exists_tProperGAP_zmod_subset_dim_le_floor_card_le' {q t : ℕ} {κ ε : ℝ}
    (X : Finset (ZMod q)) (hq : q.Prime) (ht : 2 ≤ t) (hκ : 2 ≤ κ) (hXX : #(X + X) ≤ κ * #X)
    (hXlower : 7 * 10 ^ 7 * κ ^ 2 ≤ #X)
    (hXupper : Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X ≤ q)
    (hXε : κ * (2 * κ - 1) ≤ ε * #X) :
    ∃ (d : ℕ) (Q : GAP (Fin d) (ZMod q)), Q.IsProper t ∧ (X : Set (ZMod q)) ⊆ Q ∧
      d ≤ ⌊κ - 1 + ε⌋₊ ∧ (Q : Set (ZMod q)).ncard ≠ 0 ∧
      (Q : Set (ZMod q)).ncard ≤
        Real.exp (10 ^ 10 * κ ^ 2 * (1 + Real.log κ) ^ 3 + 2 * κ * Real.log t) * #X := by
  simpa only [← coe_subset, GAP.coe_pointFinset, GAP.card_pointFinset, ne_eq,
    GAP.ncard_ne_zero, not_false_eq_true, true_and] using
    exists_tProperGAP_zmod_subset_dim_le_floor_card_le X hq ht hκ hXX hXlower hXupper hXε

end ChangFreimanRuzsa
