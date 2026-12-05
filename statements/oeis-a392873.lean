import Mathlib

/-!
# A392873 ∩ A370115 = ∅

Source: https://oeis.org/A392873
Credit: @AIandLabor

Conjecture from OEIS A392873: There are no common terms with A370115.

A392873 = { k : ℕ | ¬ Squarefree k ∧ A276086(A003415(k)) ≤ k }
  (nonsquarefree numbers k such that A276086(A003415(k)) ≤ k).
A370115 = { k : ℕ | 0 < k ∧ A276086(A003415(k)) ∣ k }
  (numbers k for which k is a multiple of A276086(A003415(k))).

The claim is that these two sets share no terms: no nonsquarefree k with
A276086(A003415(k)) ≤ k is simultaneously a multiple of A276086(A003415(k)).

Conventions:
* A003415 is the arithmetic derivative: 0' = 0, 1' = 0, p' = 1 for primes p,
  (mn)' = m'n + mn'. Equivalently, n * Σ (e_p / p) over prime powers p^e_p ∥ n.
* A276086 is the primorial base exp-function: write m in primorial base
  (mixed radix 2, 3, 5, 7, ...) and use each digit d_i as the exponent of
  the i-th prime: ∏ prime(i)^d_i. A276086(0) = 1.
* Offset: A392873 is 1-indexed with first term 9; A370115 starts with 1.
  The statement quantifies over all positive naturals.
-/

namespace OMA.S_oeis_a392873

/-- Arithmetic derivative A003415: n' = Σ_{p | n, p prime} (n / p) * v_p(n). -/
def arithDeriv (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, n / p * n.factorization p

/-- Mixed-radix helper for primorial base exp-function.
    At position i (0-indexed), the digit is m mod prime(i), contributing prime(i)^digit.
    Fuel bounds the recursion (m itself suffices since each step divides by ≥ 2). -/
noncomputable def expAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1
  | fuel + 1, i, m =>
      if m = 0 then 1
      else (Nat.nth Nat.Prime i) ^ (m % Nat.nth Nat.Prime i) *
        expAux fuel (i + 1) (m / Nat.nth Nat.Prime i)

/-- Primorial base exp-function A276086. -/
noncomputable def primExp (m : ℕ) : ℕ := expAux m 0 m

/-- A327859(n) = A276086(A003415(n)). -/
noncomputable def a327859 (n : ℕ) : ℕ := primExp (arithDeriv n)

/-- No nonsquarefree k with a327859(k) ≤ k is simultaneously a multiple of a327859(k). -/
theorem main :
    ∀ k : ℕ, ¬ Squarefree k → a327859 k ≤ k → ¬ (a327859 k ∣ k) := by
  sorry

end OMA.S_oeis_a392873
