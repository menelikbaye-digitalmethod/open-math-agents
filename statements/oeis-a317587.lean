import Mathlib

/-!
# OEIS A317587: next prime conjecture

Source: https://oeis.org/A317587

Credit: @max-otc

Claim: a(n) is the smallest m > n with Sum_{k=1..n-1} k^(m-1) ≡ n-1 (mod m). The conjecture (T. Ordowski) says that if p is prime and a(p) is odd, then a(p) is the next prime after p.
Conventions: offset 2; the congruence is stated with Nat.ModEq; a is defined by sInf over m > n.
The conclusion 'next prime after p' is stated as: a p is prime and no prime lies strictly between p and a p.
-/

namespace OMA.S_oeis_a317587

/-- A317587: smallest m > n with sum_{k=1}^{n-1} k^(m-1) ≡ n-1 (mod m). -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {m : ℕ | n < m ∧ (∑ k ∈ Finset.Icc 1 (n - 1), k ^ (m - 1)) ≡ n - 1 [MOD m]}

theorem main : ∀ p : ℕ, p.Prime → Odd (a p) →
    (a p).Prime ∧ ∀ q : ℕ, p < q → q < a p → ¬ q.Prime := by
  sorry

end OMA.S_oeis_a317587
