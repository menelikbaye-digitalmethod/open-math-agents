import Mathlib

/-!
# Periodic plane tilings by a prescribed list of squares

Source: https://mathoverflow.net/questions/133946
Credit: @strickvl

Orient the common square axes along the coordinate axes. Neighbors sharing a
positive-length edge have the same axes, hence the whole tiling does. The
tile centers are given in period-basis coordinates. Disjoint open interiors
and equality of total area to the period determinant characterize a tiling,
since a nonempty open gap would have positive area. Any period sublattice
can be used provided the list has one entry for each orbit under it.

The question asks for a constructive decision and asks separately whether
four integral squares always suffice. The first part gives a bounded
polynomial feasibility test. The second supplies a specific negative area.
-/

namespace OMA.S_mo_133946

abbrev Point := ℝ × ℝ

noncomputable def det (u v : Point) : ℝ := u.1 * v.2 - u.2 * v.1

noncomputable def sqNorm (u : Point) : ℝ := u.1^2 + u.2^2

def centersInCell {k : ℕ} (c : Fin k → Point) : Prop :=
  ∀ i, (c i).1 ∈ Set.Ico 0 1 ∧ (c i).2 ∈ Set.Ico 0 1

noncomputable def separated {k : ℕ} (l : Fin k → ℝ) (u v : Point)
    (c : Fin k → Point) (i j : Fin k) (m n : ℤ) : Prop :=
  let a := (m : ℝ) + (c j).1 - (c i).1
  let b := (n : ℝ) + (c j).2 - (c i).2
  l i + l j ≤ 2 * |a * u.1 + b * v.1| ∨ l i + l j ≤ 2 * |a * u.2 + b * v.2|

noncomputable def tiles {k : ℕ} (l : Fin k → ℝ) : Prop :=
  ∃ (u v : Point) (c : Fin k → Point),
    det u v = ∑ i, (l i)^2 ∧ centersInCell c ∧
    ∀ i j : Fin k, ∀ m n : ℤ, (i ≠ j ∨ m ≠ 0 ∨ n ≠ 0) → separated l u v c i j m n

noncomputable def boundedTest {k : ℕ} (l : Fin k → ℝ) : Prop :=
  ∃ (u v : Point) (c : Fin k → Point),
    det u v = ∑ i, (l i)^2 ∧ centersInCell c ∧
    (∀ i, (l i)^2 ≤ sqNorm u ∧ (l i)^2 ≤ sqNorm v) ∧
    3 * (sqNorm u * sqNorm v) ≤ 4 * (det u v)^2 ∧
    ∀ i j : Fin k, ∀ m n : ℤ, |m| ≤ 2 → |n| ≤ 2 →
      (i ≠ j ∨ m ≠ 0 ∨ n ≠ 0) → separated l u v c i j m n

theorem main :
    (∀ k : ℕ, 0 < k → ∀ l : Fin k → ℝ, (∀ i, 0 < l i) → (tiles l ↔ boundedTest l)) ∧
    ¬ ∃ k : ℕ, k ≤ 4 ∧ ∃ l : Fin k → ℕ, (∀ i, 0 < l i) ∧
      (∑ i, (l i)^2) = 46 ∧ tiles (fun i => (l i : ℝ)) := by
  sorry

end OMA.S_mo_133946
