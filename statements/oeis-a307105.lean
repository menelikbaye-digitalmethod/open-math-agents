import Mathlib

/-!
# OEIS A307105: conjecture of Yan Sheng Ang on prime multiples
Source: https://oeis.org/A307105
Credit: @max-otc

Let S(n) be the set of rationals obtainable from the integers 1..n by multiplication and division, with each integer used at most once. Equivalently, S(n) is the set of products of k^(e_k) over 1 ≤ k ≤ n with each e_k ∈ {-1, 0, 1}; this matches a(0)=1, a(1)=1, a(2)=3, a(3)=9 (a(n) is the size of S(n)).
Conjecture: for a prime p ≤ n, if m and p^a*m both lie in S(n), then p^k*m lies in S(n) for all 0 < k < a.
Conventions: a and k are natural numbers, m is rational.
-/

namespace OMA.S_oeis_a307105

/-- The rationals constructible from 1..n: products of k^(e k) with each exponent e k in {-1,0,1}. -/
def S (n : ℕ) : Set ℚ :=
  {q | ∃ e : ℕ → ℤ, (∀ k, -1 ≤ e k ∧ e k ≤ 1) ∧
    q = ∏ k ∈ Finset.Icc 1 n, (k : ℚ) ^ (e k)}

theorem main : ∀ n p : ℕ, p.Prime → p ≤ n → ∀ (m : ℚ) (a : ℕ),
    m ∈ S n → (p : ℚ) ^ a * m ∈ S n →
    ∀ k : ℕ, 0 < k → k < a → (p : ℚ) ^ k * m ∈ S n := by
  sorry

end OMA.S_oeis_a307105
