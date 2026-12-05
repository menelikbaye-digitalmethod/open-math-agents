import Mathlib

/-!
# OEIS A363082: even terms and inclusion in A389216

Source: https://oeis.org/A363082
Credit: @max-otc

Claim: every k that is neither squarefree nor a prime power and satisfies q*r > k
(q = smallest prime not dividing k, r = squarefree kernel of k) is even, and is also a term of
A389216 (k nonsquarefree and sigma*(k) + sum of squarefree divisors of k >= 2*k, where sigma* is the sum of unitary divisors).
Conventions: k ranges over positive naturals (offset 1). The statement is the conjunction of both conjectures.
-/

namespace OMA.S_oeis_a363082

/-- Smallest prime not dividing k (A053669). -/
noncomputable def q (k : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ k}

/-- Squarefree kernel (A007947): product of the distinct prime factors. -/
def rad (k : ℕ) : ℕ := ∏ p ∈ k.primeFactors, p

/-- Membership in A363082. -/
def InA363082 (k : ℕ) : Prop :=
  0 < k ∧ ¬ Squarefree k ∧ ¬ IsPrimePow k ∧ k < q k * rad k

/-- Sum of unitary divisors. -/
def unitarySum (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors.filter (fun d => Nat.Coprime d (k / d)), d

/-- Sum of squarefree divisors. -/
def sqfreeDivSum (k : ℕ) : ℕ :=
  ∑ d ∈ k.divisors.filter (fun d => Squarefree d), d

theorem main : ∀ k : ℕ, InA363082 k →
    Even k ∧ (¬ Squarefree k ∧ 2 * k ≤ unitarySum k + sqfreeDivSum k) := by
  sorry

end OMA.S_oeis_a363082
