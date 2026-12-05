import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The Gram determinant of a fool's diamond

Source: https://oeis.org/A071102, conjecture of Seiichi Manyama, January 4, 2021.
For the graph and matrix see James Propp, Enumeration of Matchings, Problem 27:
https://library.slmath.org/books/Book38/files/propp.pdf#page=28
The two auxiliary sequences are defined at https://oeis.org/A340291 and
https://oeis.org/A340166.
Credit: @darylmartis

In diagonal coordinates the two vertex classes of the fool's diamond of
order `N` are the vertices of an `N` by `N` square grid and the centers of
its unit cells. Each center is joined to its four corners. The Kasteleyn
weights are one on one pair of parallel edges and the imaginary unit on
the other. The smaller class indexes the rows of the rectangular matrix.
-/

namespace OMA.S_oeis_a071102

abbrev Cell (N : ℕ) := Fin (N - 1) × Fin (N - 1)
abbrev Vertex (N : ℕ) := Fin N × Fin N

def kasteleyn (N : ℕ) : Matrix (Cell N) (Vertex N) ℂ :=
  fun c v =>
    let i := c.1.val
    let j := c.2.val
    let x := v.1.val
    let y := v.2.val
    if (x = i ∧ y = j) ∨ (x = i + 1 ∧ y = j + 1) then 1
    else if (x = i ∧ y = j + 1) ∨ (x = i + 1 ∧ y = j) then Complex.I
    else 0

noncomputable def a (N : ℕ) : ℂ :=
  (kasteleyn N * (kasteleyn N).conjTranspose).det

/-- Each index ranges independently from 1 to `r`, inclusive. -/
noncomputable def trigProduct (f : ℝ → ℝ) (r d : ℕ) : ℝ :=
  ∏ j ∈ Finset.range r, ∏ k ∈ Finset.range r,
    (1 - f (((j : ℝ) + 1) * Real.pi / d) ^ 2 *
         f (((k : ℝ) + 1) * Real.pi / d) ^ 2)

noncomputable def a340291 (n : ℕ) : ℝ :=
  4 ^ (2 * n ^ 2) * trigProduct Real.cos n (2 * n + 1)

noncomputable def a340166 (n : ℕ) : ℝ :=
  4 ^ (2 * (n - 1) ^ 2) * trigProduct Real.sin (n - 1) (2 * n)

theorem main :
    (∀ n : ℕ, a (2 * n + 1) = (a340291 n : ℂ)) ∧
    (∀ n : ℕ, 1 ≤ n →
      a (2 * n) = ((2 * 4 ^ (2 * (n - 1)) * a340166 n : ℝ) : ℂ) ∧
      a (2 * n) =
        ((2 * 4 ^ (2 * (n - 1) * n) * trigProduct Real.cos (n - 1) (2 * n) : ℝ) : ℂ)) := by
  sorry

end OMA.S_oeis_a071102
