import Mathlib

/-!
# Digital types of decimal primes

A digital type records which positions in a decimal expansion contain equal digits.
OEIS A267013 conjectures the counts at lengths 14, 15, and 16.
Source: https://oeis.org/A267013
-/

namespace OMA.S_oeis_a267013

/-- Label each digit by the position where it first appears, reading from the left. -/
def digitalType (p : ℕ) : List ℕ :=
  let ds := (Nat.digits 10 p).reverse
  ds.map (fun d => ds.idxOf d)

/-- Number of distinct digital types occurring among the primes with exactly n digits. -/
def primeTypeCount (n : ℕ) : ℕ :=
  (((Finset.Ico (10 ^ (n - 1)) (10 ^ n)).filter Nat.Prime).image digitalType).card

theorem main : primeTypeCount 14 = 190402538 ∧
    primeTypeCount 15 = 1378294708 ∧ primeTypeCount 16 = 10437142874 := by
  sorry

end OMA.S_oeis_a267013
