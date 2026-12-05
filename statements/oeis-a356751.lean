import Mathlib

/-!
# A356751: Positive integers m such that x^2 - x + m contains more than m/2 prime numbers for x = 1, 2, ..., m.

Source: https://oeis.org/A356751
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A356751 (Marco Ripà, Aug 25 2022), first comment:
Furthermore, it is conjectured that the present sequence consists of only 16 terms (it has been
checked by brute force that there are only 16 terms which are smaller than 20000) and that they
are all prime or semiprime

Conventions:
* The sequence has offset 1 (data 3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, ...).
* The terms are the positive m such that more than m/2 of the numbers x^2 - x + m, x = 1..m, are
  prime (these values are distinct, so this counts primes); stated as 2 * (number of such x) > m.
  Consisting of only the 16 known terms says that the set of terms equals the set of the 16 data
  terms (which are prime or semiprime by inspection, so the second claim follows).
-/

namespace OMA.S_oeis_a356751

/-- m is a term of A356751. -/
def T (m : ℕ) : Prop :=
  0 < m ∧ m < 2 * ((Finset.Icc 1 m).filter (fun x => (x ^ 2 - x + m).Prime)).card

/-- The conjecture recorded in A356751. -/
theorem main : {m : ℕ | T m} = {3, 5, 7, 11, 17, 41, 47, 59, 67, 101, 107, 161, 221, 227, 347,
    377} := by
  sorry

end OMA.S_oeis_a356751
