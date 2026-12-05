import Mathlib

/-!
# Content of the scaled Mandelbrot-Larsen polynomials (OEIS A347928)

Source: https://oeis.org/A347928
Credit: @max-otc

Conjecture (Calkin, Chan, Corless): for n ≥ 1, the content (gcd of the coefficients) of P(n) equals A048896(n-1) = 2^(A000120(n) - 1), where A000120(n) is the number of 1s in the binary expansion of n.
Convention: P(n) = 2^(2n-1) M(n) is defined over ℤ[X]. Substituting the recurrence for M gives P(0)=0, P(1)=X, and P(n) = even(n) * 2^(n-1) * P(n/2) + ∑_{k=1}^{n-1} P(k) P(n-k) for n ≥ 2.
A000120(n) is computed as the digit sum of n in base 2.
-/

namespace OMA.S_oeis_a347928

open Polynomial

/-- Scaled Mandelbrot-Larsen polynomials P(n) = 2^(2n-1) M(n), via the integer recurrence
P(n) = even(n) * 2^(n-1) * P(n/2) + ∑_{k=1}^{n-1} P(k) P(n-k). -/
noncomputable def P : ℕ → ℤ[X]
  | 0 => 0
  | 1 => X
  | (n+2) =>
    (if Even (n+2) then (2 : ℤ[X]) ^ (n+1) * P ((n+2)/2) else 0)
      + ∑ k : Fin (n+1), P (k.1+1) * P (n+1-k.1)
decreasing_by
  all_goals (try have := k.2)
  all_goals omega

/-- A000120(n): number of ones in the binary expansion of n. -/
def popcount (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem main : ∀ n : ℕ, 1 ≤ n → (P n).content = (2 : ℤ) ^ (popcount n - 1) := by
  sorry

end OMA.S_oeis_a347928
