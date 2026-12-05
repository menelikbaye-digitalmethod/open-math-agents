import Mathlib

/-!
# OEIS A242195: primitive prime divisors of tangent numbers

Source: https://oeis.org/A242195
Credit: @max-otc

Claim: for every n > 3, a(n) is prime, where a(n) is the least prime divisor of the n-th tangent number T_n that divides no T_k with 1 ≤ k < n (a(n) = 1 if there is none).
Conventions: offset 1; T_n = 2^(2n) (2^(2n) - 1) |B_(2n)| / (2n), giving 1, 2, 16, 272, 7936, ... (A000182).
Not stated here: part (ii) of the conjecture (Springer numbers).
-/

namespace OMA.S_oeis_a242195

/-- The n-th tangent number (1, 2, 16, 272, ...) computed from Bernoulli numbers. -/
noncomputable def T (n : ℕ) : ℕ :=
  ((2 : ℚ) ^ (2 * n) * ((2 : ℚ) ^ (2 * n) - 1) * |bernoulli (2 * n)| / (2 * n : ℚ)).num.toNat

/-- Primes dividing T n but no T k with 1 ≤ k < n. -/
def S (n : ℕ) : Set ℕ :=
  {p | p.Prime ∧ p ∣ T n ∧ ∀ k, 1 ≤ k → k < n → ¬ p ∣ T k}

open scoped Classical in
/-- A242195: least primitive prime divisor of T n, or 1 if none exists. -/
noncomputable def a (n : ℕ) : ℕ :=
  if (S n).Nonempty then sInf (S n) else 1

theorem main : ∀ n : ℕ, 3 < n → (a n).Prime := by
  sorry

end OMA.S_oeis_a242195
