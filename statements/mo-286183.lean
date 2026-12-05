import Mathlib

/-!
# A maximal internally stable set can be a singleton

Francesco Ciardiello, MathOverflow 286183, https://mathoverflow.net/questions/286183.
The plane gives a counterexample to both proposed universal positive dimension bounds.
`better` means strict improvement in both utilities. The displayed characterization of
`T` even includes every point incomparable to all its members, so `T` is maximal,
not just internally stable. A singleton contains no nonempty positive-dimensional
submanifold.
-/

namespace OMA.S_mo_286183

abbrev Plane := ℝ × ℝ

def better (u v : Plane → ℝ) (x y : Plane) : Prop := u x < u y ∧ v x < v y

theorem main : ∃ (u v : Plane → ℝ) (T : Set Plane) (p : Plane),
    ContDiff ℝ 1 u ∧ StrictConcaveOn ℝ Set.univ u ∧
    ContDiff ℝ 1 v ∧ StrictConcaveOn ℝ Set.univ v ∧
    (∀ x, x ∈ T ↔ ∀ y ∈ T, ¬ better u v x y ∧ ¬ better u v y x) ∧
    T = {p} := by
  sorry

end OMA.S_mo_286183
