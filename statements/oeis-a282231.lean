import Mathlib

/-!
# OEIS A282231: Infinitely many prime signatures among fixed divisor-count shifts

Source: https://oeis.org/A282231
Definition of the underlying sequence: https://oeis.org/A175304

A175304 consists of positive n with the same divisor count as n plus
that count. A282231 retains the least such n for each multiset of
positive exponents in its prime factorization.
-/

namespace OMA.S_oeis_a282231

def Eligible (n : ℕ) : Prop :=
  0 < n ∧ (n + n.divisors.card).divisors.card = n.divisors.card

def signature (n : ℕ) : Multiset ℕ :=
  n.primeFactors.val.map (fun p => n.factorization p)

theorem main :
    {n : ℕ | Eligible n ∧
      ∀ m < n, Eligible m → signature m ≠ signature n}.Infinite := by
  sorry

end OMA.S_oeis_a282231

