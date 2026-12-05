import Mathlib

/-!
# A353944: Bell numbers as an infinite product of 1/(1 - a(n) x^n)

Source: https://oeis.org/A353944
-- Credit: @julianibarz

Statement:
The sequence a(n), n >= 1, is defined by
Product_{n>=1} 1 / (1 - a(n)*x^n) = Sum_{n>=0} Bell(n)*x^n, where Bell = A000110.
Conjecture (Vaclav Kotesovec, May 12 2022): a(n) ~ Bell(n).

Conventions:
- Offset 1: a(1), a(2), ... = 1, 1, 3, 9, 34, 132, 610, ...
- `Nat.bell` is the Mathlib Bell number (A000110), with Bell(0) = 1.
- The identity of formal power series is stated by multiplying both sides by
  the product of (1 - a(n) x^n): it holds iff for every N and every k <= N the
  coefficient of x^k in (Product_{n=1}^{N} (1 - a(n) x^n)) * Sum_m Bell(m) x^m is
  1 for k = 0 and 0 otherwise (factors with n > k do not affect the coefficient of x^k).
- This determines a(n) uniquely for all n >= 1 (a(N) appears linearly with
  coefficient -1 in the coefficient of x^N), and such an integer sequence exists.
  The value a 0 is unconstrained and irrelevant for the asymptotic claim.
- a(n) ~ Bell(n) is read as `Asymptotics.IsEquivalent` at `atTop` over the reals.
-/

namespace OMA.S_oeis_a353944

open PowerSeries

/-- The ordinary generating function of the Bell numbers. -/
noncomputable def bellSeries : PowerSeries ℤ :=
  PowerSeries.mk fun m => ((Nat.bell m : ℕ) : ℤ)

/-- `a` satisfies the defining identity of A353944:
Product_{n>=1} 1 / (1 - a(n) x^n) = Sum_{n>=0} Bell(n) x^n. -/
def IsA353944 (a : ℕ → ℤ) : Prop :=
  ∀ N k : ℕ, k ≤ N →
    coeff k ((∏ n ∈ Finset.Icc 1 N, (1 - C (a n) * X ^ n)) * bellSeries) =
      if k = 0 then 1 else 0

theorem main : ∀ a : ℕ → ℤ, IsA353944 a →
    Asymptotics.IsEquivalent Filter.atTop (fun n => (a n : ℝ))
      (fun n => ((Nat.bell n : ℕ) : ℝ)) := by
  sorry

end OMA.S_oeis_a353944
