import Mathlib

/-!
# Almost-collinear integral point sets with first two distances 2 and 4

Source: https://arxiv.org/abs/2606.26311 (József Solymosi, Distances in Planar Integral Point
Sets), abstract and Section 5.

An integral point set is a finite set of points in the Euclidean plane all of whose pairwise
distances are integers. The abstract states: there are arbitrarily large non-collinear integral
point sets with one off-line point and with first two distinct distances 2 and 4 (this shows
that the line-supported alternative in the paper's Theorem 1.2 is necessary).

`main` states this construction: for every bound n there is an integral point set P in ℝ² with
at least n points which is not collinear, has exactly one point off a line that contains all
its other points, and whose smallest two distinct distances are 2 and 4, that is, both 2 and 4
occur as distances and every distance between two distinct points is 2 or at least 4.
Points are pairs of reals and the distance is the Euclidean one, written out as `eDist`.
-/

namespace OMA.S_arxiv_2606_26311

/-- The Euclidean distance between two points of ℝ². -/
noncomputable def eDist (p q : ℝ × ℝ) : ℝ :=
  Real.sqrt ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)

/-- `P` is an integral point set: all pairwise Euclidean distances are integers. -/
def IsIntegralPointSet (P : Finset (ℝ × ℝ)) : Prop :=
  ∀ p ∈ P, ∀ p' ∈ P, ∃ z : ℤ, eDist p p' = z

theorem main : ∀ n : ℕ, ∃ P : Finset (ℝ × ℝ), n ≤ P.card ∧ IsIntegralPointSet P ∧
    ¬ Collinear ℝ (P : Set (ℝ × ℝ)) ∧
    (∃ q ∈ P, ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ a * q.1 + b * q.2 ≠ c ∧
      ∀ p ∈ P, p ≠ q → a * p.1 + b * p.2 = c) ∧
    (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 2) ∧ (∃ p ∈ P, ∃ p' ∈ P, eDist p p' = 4) ∧
    ∀ p ∈ P, ∀ p' ∈ P, p ≠ p' → eDist p p' = 2 ∨ 4 ≤ eDist p p'
 := by
  sorry

end OMA.S_arxiv_2606_26311
