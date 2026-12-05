import Mathlib

/-!
# OEIS A285332

[Source](https://oeis.org/A285332). Its two branch maps are
[A019565](https://oeis.org/A019565) and [A065642](https://oeis.org/A065642).

Beginning with `a(0) = 1` and `a(1) = 2`, the left child at index `2*n` is the
product of the primes indexed by the set bits of the parent value. The least
significant bit indexes the prime 2. The right child at index `2*n+1` is the
smallest integer greater than the parent with exactly the same distinct prime
factors. The conjecture asks whether the resulting tree enumerates the positive
integers exactly once.
-/

namespace OMA.S_oeis_a285332

/-- The prime product whose prime indices correspond to the set bits of `m`. -/
noncomputable def binaryPrimeProduct (m : ℕ) : ℕ :=
  ((Finset.range (Nat.log 2 m + 1)).filter fun i => (m / 2 ^ i) % 2 = 1).prod
    (Nat.nth Nat.Prime)

def TreeEnumeration (a : ℕ → ℕ) : Prop :=
  a 0 = 1 ∧ a 1 = 2 ∧
    ∀ n : ℕ, 0 < n →
      a (2 * n) = binaryPrimeProduct (a n) ∧
      IsLeast {k : ℕ | a n < k ∧ k.primeFactors = (a n).primeFactors} (a (2 * n + 1))

theorem main :
    ∃ a : ℕ → ℕ, TreeEnumeration a ∧ Function.Injective a ∧
      ∀ m : ℕ, 0 < m ↔ ∃ n : ℕ, a n = m := by
  sorry

end OMA.S_oeis_a285332
