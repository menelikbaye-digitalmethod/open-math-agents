import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Inserting points into a polygon

Source: https://mathoverflow.net/questions/410392 (2021).
Credit: @yhay81

The question asks how to place `n` points in a polygon with pairwise distances at least `d`.
The answer states: "there is an upperbound on `n` of `⌊(A + P d)/(π d²)⌋ + 1` where `A, P` are
the area and perimeter of the polygon, which can be proved easily for the case of convex
polygons".

That bound is false in the question's setting (pairwise distances at least `d`), and this is
stated here with an explicit counterexample: the unit square `[0, 1]²` is convex with area
`A = 1` and perimeter `P = 4`; for `d = 1` its four corners are pairwise at Euclidean distance at
least `1`, while `⌊(1 + 4 · 1)/(π · 1²)⌋ + 1 = 2 < 4`. Points are pairs `(x, y) : ℝ × ℝ` and the
distance is written out as `√((x₁ - x₂)² + (y₁ - y₂)²)`.

Not stated here: a correct packing bound (counting disks of radius `d/2`, which gives a larger
bound), and the algorithmic question.
-/

namespace OMA.S_mo_410392

/-- Four points of the unit square with pairwise Euclidean distances at least `1`, more than the
answer's bound `⌊(A + P d)/(π d²)⌋ + 1` with `A = 1`, `P = 4`, `d = 1`. -/
theorem main :
    ∃ x : Fin 4 → ℝ × ℝ,
      (∀ k, 0 ≤ (x k).1 ∧ (x k).1 ≤ 1 ∧ 0 ≤ (x k).2 ∧ (x k).2 ≤ 1) ∧
      (∀ k l, k ≠ l →
        1 ≤ Real.sqrt (((x k).1 - (x l).1) ^ 2 + ((x k).2 - (x l).2) ^ 2)) ∧
      Int.floor ((1 + 4 * 1) / (Real.pi * 1 ^ 2)) + 1 < 4 := by
  sorry

end OMA.S_mo_410392
