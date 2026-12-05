import Mathlib

/-!
# A324246. The levels of the Vaillant–Delarue CfTree

Source: https://oeis.org/A324246
Credit: @drdedge
-/

namespace OMA.S_oeis_a324246

/-- Children of a vertex below the root, in the order given in A324246. -/
def children (x : ℕ) : List ℕ :=
  match x % 3 with
  | 0 => [4 * x / 3, 4 * x + 2]
  | 1 => [4 * x + 2]
  | _ => [(2 * x - 1) / 3, 4 * x + 2]

/-- Row zero consists of the root, whose sole child is 2. -/
def row : ℕ → List ℕ
  | 0 => [0]
  | 1 => [2]
  | n + 2 => (row (n + 1)).flatMap children

/-- Each natural number occurs at exactly one position in the CfTree.
Index zero within a row corresponds to column one in the source. -/
theorem main :
    Function.Bijective (fun p : (Σ n : ℕ, Fin (row n).length) => (row p.1).get p.2) := by
  sorry

end OMA.S_oeis_a324246
