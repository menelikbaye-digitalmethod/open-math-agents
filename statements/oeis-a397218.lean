import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Set.Function
import Mathlib.Order.Bounds.Basic

/-!
# A397218: The greedy triangle beginning at one is a permutation

Source: https://oeis.org/A397218 (Scott R. Shannon)
Neighbor convention: https://oeis.org/A397219
Credit: @Alienchisel

The top cell contains 1. Fill subsequent rows from left to right.
Each new cell takes the least unused positive integer sharing a factor
greater than 1 with each earlier adjacent entry greater than 1. The
top cell imposes no divisibility constraint. Rows and columns start at zero.
-/

namespace OMA.S_oeis_a397218

/-- Cell (s, d) precedes cell (r, c) in row-major order. -/
def Earlier (r c s d : ℕ) : Prop :=
  s < r ∨ (s = r ∧ d < c)

/-- The earlier possible neighbors are the two above and the one on the left. -/
def UpperOrLeftNeighbor (r c s d : ℕ) : Prop :=
  (s + 1 = r ∧ (d = c ∨ d + 1 = c)) ∨ (s = r ∧ d + 1 = c)

def Eligible (a : ℕ → ℕ → ℕ) (r c v : ℕ) : Prop :=
  0 < v ∧ (∀ s d : ℕ, d ≤ s → Earlier r c s d → a s d ≠ v) ∧
    ∀ s d : ℕ, d ≤ s → Earlier r c s d → UpperOrLeftNeighbor r c s d →
      a s d = 1 ∨ 1 < Nat.gcd v (a s d)

theorem main :
    ∃ a : ℕ → ℕ → ℕ, a 0 0 = 1 ∧
      (∀ r c : ℕ, 0 < r → c ≤ r → IsLeast {v : ℕ | Eligible a r c v} (a r c)) ∧
      Set.BijOn (fun cell : ℕ × ℕ => a cell.1 cell.2)
        {cell | cell.2 ≤ cell.1} (Set.Ioi 0) := by
  sorry

end OMA.S_oeis_a397218
