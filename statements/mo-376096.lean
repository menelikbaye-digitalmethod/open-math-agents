import Mathlib

/-!
# Rational zeta series and differential-difference equations

Source: https://mathoverflow.net/questions/376096
Credit: @zarnab222-dev

The question starts from the identity (1): for every integer k >= 0,
sum_{n=k+2}^infinity binom(n-1, k) (zeta(n) - 1) = 1, and asks for generalizations of it.
This states identity (1) for every natural number k. The summation index is shifted, n = j + k + 2 with j >= 0,
so binom(n-1, k) becomes binom(j+k+1, k). zeta is Mathlib's riemannZeta evaluated at the natural number n
(viewed as a complex number), and the infinite sum is the unconditional sum tsum.
-/

namespace OMA.S_mo_376096

theorem main : ∀ k : ℕ,
    ∑' j : ℕ, ((j + k + 1).choose k : ℂ) * (riemannZeta ((j + k + 2 : ℕ) : ℂ) - 1) = 1 := by
  sorry

end OMA.S_mo_376096
