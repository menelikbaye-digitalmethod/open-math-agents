import Mathlib

/-!
# OEIS A256224: permutation conjecture

Source: https://oeis.org/A256224
Credit: @max-otc

Claim: the sequence a(1)=1, a(2)=2, a(3)=3, and for n ≥ 4 a(n) is the smallest number not occurring earlier
such that gcd(a(n-2), a(n)) is a prime power (not 1) and gcd(a(n-1), a(n)) = 1, is a permutation of the
positive integers (every positive integer occurs, and no two indices give the same value).
Conventions: offset 1; terms are built as a reversed list (latest term first); the minimum is taken with sInf.
The OEIS comment says the sequence is infinite, so the set is nonempty and sInf is the true minimum.
-/

namespace OMA.S_oeis_a256224

/-- Reversed list of the first k+3 terms (latest term at the head). -/
noncomputable def f : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 =>
    sInf {m : ℕ | m ∉ f k ∧ IsPrimePow (Nat.gcd ((f k).getD 1 0) m) ∧
        Nat.gcd ((f k).getD 0 0) m = 1} :: f k

/-- A256224 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := ((f n).reverse).getD (n - 1) 0

theorem main :
    (∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m) ∧
    (∀ n m : ℕ, 1 ≤ n → 1 ≤ m → a n = a m → n = m) := by
  sorry

end OMA.S_oeis_a256224
