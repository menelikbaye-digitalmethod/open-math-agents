import Mathlib

/-!
# A327345: Uniqueness of maxima in the ordered Markoff tree

Source: https://oeis.org/A327345
Credit: @drdedge

Row index `n` represents OEIS level `n - 2`, so all rows use natural number indices.
Within a row, each parent contributes its right successor before its left successor,
as shown by the first binary row `[29, 13]` in the source.
-/

namespace OMA.S_oeis_a327345

/-- The sorted triples in a binary-tree row, starting with level zero. -/
def tripleRow : ℕ → List (ℕ × ℕ × ℕ)
  | 0 => [(1, 2, 5)]
  | n + 1 => (tripleRow n).flatMap fun (x, y, m) =>
      [(y, m, 3 * y * m - x), (x, m, 3 * x * m - y)]

/-- The maxima at OEIS level `n - 2`, in the order in which the entry lists them. -/
def maximaRow : ℕ → List ℕ
  | 0 => [1]
  | 1 => [2]
  | n + 2 => (tripleRow n).map fun (_, _, m) => m

/-- Every value appears at most once among all the positions of the triangle. -/
theorem main :
    Function.Injective
      (fun pos : Σ row : ℕ, Fin (maximaRow row).length => (maximaRow pos.1).get pos.2) := by
  sorry

end OMA.S_oeis_a327345
