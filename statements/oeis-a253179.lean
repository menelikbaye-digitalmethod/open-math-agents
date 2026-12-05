import Mathlib

/-!
# OEIS A253179: sign changes of partial sums

Source: https://oeis.org/A253179

Credit: @max-otc

Claim: a(n) = mu(n) * Sum_{k=1..n} (n/k) with (n/k) the Kronecker symbol; the partial sums of a change sign infinitely often.
Conventions: offset 1. The Kronecker symbol (n/k) for k ≥ 1 is built from the factor at 2 (0 if n even, 1 if n ≡ ±1 mod 8, -1 otherwise) raised to the 2-adic valuation of k, times the Jacobi symbol at the odd part of k.
'Changes sign infinitely often' is stated as: the partial sums are positive infinitely often and negative infinitely often.
Not stated here: nothing.
-/

namespace OMA.S_oeis_a253179

/-- The Kronecker symbol at 2, (n/2). -/
def chi2 (n : ℤ) : ℤ :=
  if n % 2 = 0 then 0 else if n % 8 = 1 ∨ n % 8 = 7 then 1 else -1

/-- The Kronecker symbol (n/k) for k ≥ 1. -/
def kron (n : ℤ) (k : ℕ) : ℤ :=
  chi2 n ^ (k.factorization 2) * jacobiSym n (k / 2 ^ (k.factorization 2))

/-- A253179: a(n) = mu(n) * Sum_{k=1..n} (n/k). -/
def a (n : ℕ) : ℤ :=
  ArithmeticFunction.moebius n * ∑ k ∈ Finset.Icc 1 n, kron (n : ℤ) k

/-- Partial sums of a. -/
def S (m : ℕ) : ℤ := ∑ n ∈ Finset.Icc 1 m, a n

theorem main : (∀ N : ℕ, ∃ m > N, 0 < S m) ∧ (∀ N : ℕ, ∃ m > N, S m < 0) := by
  sorry

end OMA.S_oeis_a253179
