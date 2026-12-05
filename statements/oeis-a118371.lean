import Mathlib

/-!
# A118371: Fastest growing sequence of primes satisfying Goldbach's conjecture

Source: https://oeis.org/A118371
Credit: @VitalyAnkh

The OEIS entry records (T. D. Noe, Apr 26 2006):

> Assuming the strong form of Goldbach's conjecture, Granville proves that thin sets of primes
> exist such that every even number > 2 is the sum of two members of the set.

A118371 lists the primes of the greedily constructed such set: 2, 3, 5, 7, 13, 19, 23, 31, ...
(A105170 lists the primes that are unnecessary for Goldbach's conjecture.) Only the theorem
stated in the entry is formalized here; the greedy construction of the sequence is not asserted.

Conventions:
* the strong (binary) Goldbach conjecture is stated as: every even natural number greater than
  2 is the sum of two primes;
* a set of primes is thin when the sum of the reciprocals of its members converges
  (Summable over the natural numbers, with the indicator of the set);
* sum of two members of the set allows the two summands to be equal, since 4 = 2 + 2 and
  2 belongs to the set in the OEIS data.
-/

namespace OMA.S_oeis_a118371

/-- The strong form of Goldbach's conjecture: every even natural number greater than 2 is a sum
of two primes. -/
def StrongGoldbach : Prop :=
  ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p + q = n

/-- A set of primes whose reciprocal sum converges (a thin set of primes). -/
noncomputable def ThinPrimes (A : Set ℕ) : Prop :=
  (∀ p ∈ A, p.Prime) ∧ Summable (fun p : A => (1 : ℝ) / ((p : ℕ) : ℝ))

/-- Assuming the strong form of Goldbach's conjecture, thin sets of primes exist such that every
even number greater than 2 is the sum of two members of the set (Granville). -/
theorem main :
    StrongGoldbach →
      ∃ A : Set ℕ, ThinPrimes A ∧
        ∀ n : ℕ, 2 < n → Even n → ∃ p q : ℕ, p ∈ A ∧ q ∈ A ∧ p + q = n := by
  sorry

end OMA.S_oeis_a118371