import Mathlib

/-!
# OEIS A091677: five conjectural minima for base-four reverse and add

Sources: https://oeis.org/A091677 and https://oeis.org/A091675
Credit: Klaus Brockhaus

The entry marks its terms at indices 1, 5, 22, 23 and 30 as conjectural minima.
For each index we use the corresponding recorded A091675 representative and
ask for the least positive seed whose trajectory joins that representative's
trajectory and contains no base-four palindromes, including at the seed itself.
The values are represented in decimal even though reversal is performed in
base four. Joining means having a value in common at possibly different times.
-/

namespace OMA.S_oeis_a091677

/-- Reverse the digits of the ordinary base-four representation. -/
def reverseBaseFour (n : ℕ) : ℕ := Nat.ofDigits 4 (Nat.digits 4 n).reverse

/-- One step of base-four reverse and add. -/
def step (n : ℕ) : ℕ := n + reverseBaseFour n

/-- Positive palindrome-free seeds whose trajectories join the given representative. -/
def Candidates (seed : ℕ) : Set ℕ :=
  {n | 0 < n ∧ (∀ i : ℕ, reverseBaseFour ((step^[i]) n) ≠ (step^[i]) n) ∧
    (∃ i j : ℕ, (step^[i]) n = (step^[j]) seed)}

/-- The recorded representatives paired with their conjectural minima. -/
def estimates : List (ℕ × ℕ) :=
  [(1, 469892287), (26, 269237759), (511, 4768988414),
   (519, 1073998008), (1029, 119810013)]

/-- Each recorded estimate is the minimum of the corresponding candidate set. -/
theorem main : ∀ pair ∈ estimates, IsLeast (Candidates pair.1) pair.2 := by
  sorry

end OMA.S_oeis_a091677
