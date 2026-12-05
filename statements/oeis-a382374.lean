import Mathlib

/-!
# OEIS A382374: lexicographically earliest sequence with Omega of adjacent terms differing by one

Source: https://oeis.org/A382374
Credit: @max-otc

Claim: the sequence a (distinct positive integers, offset 1, a(1) = 1, with
|Omega(a(n+1)) - Omega(a(n))| = 1, lexicographically earliest) is a permutation of the positive integers.
Conventions: the lexicographically earliest sequence is built greedily, taking each term as the
least unused positive integer whose Omega differs by exactly 1 from that of the previous term.
This reproduces the listed data. Omega is the number of prime factors counted with multiplicity.
-/

namespace OMA.S_oeis_a382374

/-- Reversed list of the first n+1 terms; the head is the latest term. -/
noncomputable def f : ℕ → List ℕ
  | 0 => [1]
  | n + 1 =>
    sInf {k : ℕ | 0 < k ∧ k ∉ f n ∧
      ((ArithmeticFunction.cardFactors k + 1 = ArithmeticFunction.cardFactors ((f n).headD 1)) ∨
       (ArithmeticFunction.cardFactors k = ArithmeticFunction.cardFactors ((f n).headD 1) + 1))}
      :: f n

/-- The sequence a(n), n ≥ 1. -/
noncomputable def a (n : ℕ) : ℕ := ((f (n - 1)).headD 0)

/-- Conjecture: the sequence is a permutation of the positive integers (every positive integer appears;
distinctness holds by construction). -/
theorem main : ∀ m : ℕ, 0 < m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a382374
