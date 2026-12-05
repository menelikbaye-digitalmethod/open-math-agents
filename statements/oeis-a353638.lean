import Mathlib

/-!
# OEIS A353638: odd n with A064989(sigma(n)) < A064989(n)

Source: https://oeis.org/A353638
Credit: @max-otc

Claim (conjectured on the site, see comments in A336702): for n > 1, a(n) = A000035(n) - A353639(n),
where a(n) = 1 if n is odd and A064989(sigma(n)) < A064989(n), else 0, and A353639(n) = 1 if n is odd
and A064989(sigma(n)) > A064989(n), else 0.
Conventions: offset 1, statement for all n ≥ 2. A064989 maps each prime p to the previous prime, with 2 mapped to 1.
A000035(n) is n mod 2.
-/

namespace OMA.S_oeis_a353638

/-- A064989: shift the prime factorization one step towards lower primes (2 goes to 1). -/
noncomputable def A064989 (n : ℕ) : ℕ :=
  n.factorization.prod (fun p e =>
    (if p = 2 then 1 else Nat.nth Nat.Prime (Nat.count Nat.Prime p - 1)) ^ e)

/-- A353638. -/
noncomputable def a (n : ℕ) : ℕ :=
  if Odd n ∧ A064989 (ArithmeticFunction.sigma 1 n) < A064989 n then 1 else 0

/-- A353639. -/
noncomputable def b (n : ℕ) : ℕ :=
  if Odd n ∧ A064989 (ArithmeticFunction.sigma 1 n) > A064989 n then 1 else 0

theorem main : ∀ n : ℕ, 1 < n → (a n : ℤ) = ((n % 2 : ℕ) : ℤ) - (b n : ℤ) := by
  sorry

end OMA.S_oeis_a353638
