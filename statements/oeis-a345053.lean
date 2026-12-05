import Mathlib

/-!
# A345053 conjecture: zeros of the Dirichlet inverse of A011772

Source: https://oeis.org/A345053
Credit: @max-otc

Claim (Chai Wah Wu's conjecture): every n ≥ 1 where the Dirichlet inverse of A011772 vanishes
(that is, every term of A345053) has the form 2^i, 2^i*p, 2^i*p*q or 7^2*p, with p, q primes.
Conventions: A011772(n) is the least m ≥ 1 with n ∣ m(m+1)/2, and the inverse b satisfies
b(1)=1 and b(n) = -∑_{d∣n, d<n} b(d)·A011772(n/d). The index i ranges over all naturals,
and p, q are arbitrary primes (they may be equal or may be 2).
-/

namespace OMA.S_oeis_a345053

/-- A011772: smallest m ≥ 1 such that m(m+1)/2 is divisible by n. -/
noncomputable def a (n : ℕ) : ℕ := sInf {m : ℕ | 0 < m ∧ n ∣ m * (m + 1) / 2}

/-- Dirichlet inverse of A011772 (A345055), over the integers. -/
noncomputable def b : ℕ → ℤ
  | n => if h : n ≤ 1 then 1 else
      -∑ d ∈ (n.properDivisors).attach, b d.1 * (a (n / d.1) : ℤ)
termination_by n => n
decreasing_by exact (Nat.mem_properDivisors.mp d.2).2

/-- Every n ≥ 1 with b n = 0 is of the conjectured form. -/
theorem main : ∀ n : ℕ, 0 < n → b n = 0 →
    (∃ i : ℕ, n = 2 ^ i) ∨
    (∃ i p : ℕ, p.Prime ∧ n = 2 ^ i * p) ∨
    (∃ i p q : ℕ, p.Prime ∧ q.Prime ∧ n = 2 ^ i * p * q) ∨
    (∃ p : ℕ, p.Prime ∧ n = 7 ^ 2 * p) := by
  sorry

end OMA.S_oeis_a345053
