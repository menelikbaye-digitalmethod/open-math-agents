import Mathlib

/-!
# OEIS A086558: no term is zero

Source: https://oeis.org/A086558
Credit: @max-otc

The sequence a(n) is the smallest n-digit number beginning with n and having the same prime signature as n, or 0 if there is none. The conjecture is that no term is zero. Equivalently, for every n ≥ 1 there is a number m with exactly n decimal digits, whose leading digits are those of n, and with the same prime signature as n.
Conventions: offset 1, n ≥ 1. The prime signature is the multiset of exponents in the prime factorization (empty for 1). The sequence a itself is not defined here, only the existence statement.
-/

namespace OMA.S_oeis_a086558

/-- Prime signature of `m`: the multiset of exponents of its prime factorization. -/
def primeSig (m : ℕ) : Multiset ℕ :=
  m.primeFactors.val.map (fun p => m.factorization p)

/-- Conjecture: for every n ≥ 1 some n-digit number begins with the digits of n and has the prime signature of n. -/
theorem main : ∀ n : ℕ, 1 ≤ n → ∃ m : ℕ,
    (Nat.digits 10 m).length = n ∧
    (Nat.digits 10 n) <:+ (Nat.digits 10 m) ∧
    primeSig m = primeSig n := by
  sorry

end OMA.S_oeis_a086558
