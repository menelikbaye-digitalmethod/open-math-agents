import Mathlib

/-!
# OEIS A089494: three conjectural minima for reverse-and-add trajectories

Sources: https://oeis.org/A089494 and https://oeis.org/A070788
Credit: Klaus Brockhaus

The comments mark the entries at indices 3, 14 and 18 as conjectural minima.
The corresponding recorded representatives in A070788 are 5, 116 and 122.
For each of these specified starting points, the conjecture identifies the least
positive starting point in the same basin whose entire decimal reverse-and-add
trajectory, including its initial point, avoids palindromes. Two trajectories
join if they have a common value, possibly at different iteration indices.
-/

namespace OMA.S_oeis_a089494

/-- The value of the reversed decimal digit string. -/
def reverseDecimal (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- One decimal reverse-and-add step. -/
def step (n : ℕ) : ℕ := n + reverseDecimal n

/-- The positive starting points that satisfy both trajectory conditions for `seed`. -/
def Candidates (seed : ℕ) : Set ℕ :=
  {n | 0 < n ∧ (∀ i : ℕ, reverseDecimal ((step^[i]) n) ≠ (step^[i]) n) ∧
    (∃ i j : ℕ, (step^[i]) n = (step^[j]) seed)}

/-- The three listed conjectural values are the minima for their recorded basins. -/
theorem main : IsLeast (Candidates 5) 100000070637875 ∧
    IsLeast (Candidates 116) 1060004932996 ∧
    IsLeast (Candidates 122) 100000089687980 := by
  sorry

end OMA.S_oeis_a089494
