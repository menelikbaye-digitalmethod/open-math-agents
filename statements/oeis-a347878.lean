import Mathlib

/-!
# OEIS A347878: A342923 is a subsequence of A347878

Source: https://oeis.org/A347878

Credit: @max-otc

Claim: every term of A342923 (numbers k with A342925(k) = k + 3*A003415(k), where A342925(k) = A003415(sigma(k))) is a term of A347878 (numbers k with A003415(sigma(k)) even).
Conventions: k ≥ 1 (offset 1). A003415 is the arithmetic derivative, defined as n * sum over primes p | n of v_p(n)/p (computed in ℕ via exact division n / p), which gives 0 at n = 0 and n = 1.
A342925 is identified as k ↦ A003415(sigma(k)); this matches the first term 120 of A342923, which I checked by hand.
-/

namespace OMA.S_oeis_a347878

/-- Arithmetic derivative (A003415): sum over prime divisors p of (n / p) * v_p(n). -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (n / p) * n.factorization p

/-- A342925(k) = A003415(sigma(k)). -/
def A342925 (k : ℕ) : ℕ := arithDeriv (ArithmeticFunction.sigma 1 k)

/-- Membership in A347878: k ≥ 1 and A003415(sigma(k)) is even. -/
abbrev inA347878 (k : ℕ) : Prop := 1 ≤ k ∧ Even (A342925 k)

/-- Membership in A342923: k ≥ 1 and A342925(k) = k + 3 * A003415(k). -/
abbrev inA342923 (k : ℕ) : Prop := 1 ≤ k ∧ A342925 k = k + 3 * arithDeriv k

theorem main : ∀ k : ℕ, inA342923 k → inA347878 k := by
  sorry

end OMA.S_oeis_a347878
