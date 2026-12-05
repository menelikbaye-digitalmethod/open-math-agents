import Mathlib

/-!
# example just slightly better than the greedy construction

Source: https://mathoverflow.net/questions/50831
Credit: @zarnab222-dev

The source says that if we construct a nonaveraging subset of {1, 2, ...} (no nontrivial
three-term arithmetic progression) naively and greedily, we obtain a Cantor subset (the integers
n such that the ternary expansion of n-1 does not contain a 2), and that the greedy algorithm
produces C intersected with {1, ..., n}. This states that claim for every n: greedyList n is the
list built by scanning 1, 2, ..., n in increasing order and appending k exactly when k does not
complete a progression a, b, k (a + k = 2 b) with two earlier chosen elements a, b; it equals the
increasing list of the k in {1, ..., n} such that 2 is not a base-3 digit of k - 1
(Mathlib's Nat.digits 3, which gives the empty digit list for 0).
-/

namespace OMA.S_mo_50831

/-- Membership in the Cantor set C: the ternary expansion of k - 1 has no digit 2. -/
def cantor (k : ℕ) : Bool := decide (2 ∉ Nat.digits 3 (k - 1))

/-- The greedy nonaveraging set inside {1, ..., n}, in increasing order. -/
def greedyList : ℕ → List ℕ
  | 0 => []
  | n + 1 =>
    if ∃ a ∈ greedyList n, ∃ b ∈ greedyList n, a + (n + 1) = 2 * b then greedyList n
    else greedyList n ++ [n + 1]

theorem main : ∀ n : ℕ, greedyList n = (List.range' 1 n).filter cantor := by
  sorry

end OMA.S_mo_50831
