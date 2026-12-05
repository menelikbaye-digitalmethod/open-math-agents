import Mathlib

/-!
# Regular n-gon with diagonals: area of the largest non-centre cell

Source: https://mathoverflow.net/questions/436753
-- Credit: @max-otc

Consider a regular `n`-gon of side length `1` with all its diagonals. The question concerns the
area of the largest cell, excluding the centre cell when `n` is odd. It states that this area is
on the order of `n⁻¹`, and asks for the infimum and supremum of
`n × (area of largest non-centre cell)`.

The source gives no values for the infimum and supremum, so none are asserted here. The statement
below is the order-of-magnitude claim: there are constants `0 < c` and `C` with
`c ≤ n × (area of largest non-centre cell) ≤ C` for every `n`. Equivalently, the infimum is
positive and the supremum is finite. It does not determine their values.

Conventions:
* The plane is `ℂ`, and area is Lebesgue measure `MeasureTheory.volume`.
* The vertices are `R · exp(2πik/n)` for `k < n`, with circumradius `R = 1 / (2 sin(π/n))`,
  which gives side length `1`.
* The cells are the connected components of the interior of the polygon after removing all
  segments joining two vertices (the diagonals and the sides).
* The centre cell is the cell containing the centre `0`. For odd `n` it is excluded. For even `n`
  the centre lies on a diagonal, so no cell contains it and nothing is excluded.
* The range is `n ≥ 4`. For `n = 3` the only cell is the centre cell.
* `IsGreatest` says that the largest non-centre cell exists and has area `A`.
-/

namespace OMA.S_mo_436753

/-- The `k`-th vertex of the regular `n`-gon of side length `1` centred at `0`. -/
noncomputable def vertex (n k : ℕ) : ℂ :=
  ((1 / (2 * Real.sin (Real.pi / n)) : ℝ) : ℂ) *
    Complex.exp (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (n : ℂ))

/-- The interior of the regular `n`-gon with all sides and diagonals removed. -/
def cutRegion (n : ℕ) : Set ℂ :=
  interior (convexHull ℝ (Set.range fun k : Fin n => vertex n k)) \
    ⋃ i : Fin n, ⋃ j : Fin n, segment ℝ (vertex n i) (vertex n j)

/-- The areas of the cells (connected components of `cutRegion n`) that do not contain
the centre `0`. -/
def nonCentreCellAreas (n : ℕ) : Set ℝ :=
  {A : ℝ | ∃ x ∈ cutRegion n,
    (0 : ℂ) ∉ connectedComponentIn (cutRegion n) x ∧
    A = (MeasureTheory.volume (connectedComponentIn (cutRegion n) x)).toReal}

/-- The area of the largest non-centre cell is of order `n⁻¹`. -/
theorem main :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ n : ℕ, 4 ≤ n →
      ∃ A : ℝ, IsGreatest (nonCentreCellAreas n) A ∧
        c ≤ (n : ℝ) * A ∧ (n : ℝ) * A ≤ C := by
  sorry

end OMA.S_mo_436753
