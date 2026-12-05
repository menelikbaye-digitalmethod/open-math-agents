import Mathlib

/-!
# Iterating proper divisors of shifted integers

Start with 1. From a previously reached value x, take every proper divisor
greater than one of n+x. Repetition contributes each value only once. For
n ≥ 2 each new value is less than n, since x < n implies n+x < 2n and a
proper divisor is at most half the dividend. Thus the finite count below
excludes exactly the initial seed. For n = 1 the count is zero.

Vladimir Shevelev, OEIS A226770, June 17, 2013.
Source: https://oeis.org/A226770 (OEIS Foundation, CC BY-SA 4.0).
Credit: @RoaringRagnar
-/

namespace OMA.S_oeis_a226770

def step (n x d : ℕ) : Prop := 1 < d ∧ d < n+x ∧ d ∣ n+x

def reached (n d : ℕ) : Prop := Relation.ReflTransGen (step n) 1 d

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.Ioo 1 n).filter (reached n)).card

/-- The entry's zero criterion and its conjectures at primes and odd prime powers. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → (a n = 0 ↔ Nat.Prime (n+1))) ∧
    (∀ p : ℕ, Nat.Prime p → a p = p-2) ∧
    (∀ p k : ℕ, Nat.Prime p → Odd p → 1 ≤ k →
      a (p^k) = p^k - p^(k-1) - 1) := by
  sorry

end OMA.S_oeis_a226770
