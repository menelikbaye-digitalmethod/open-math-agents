import Mathlib

/-!
# Convolutions of divisor-power sums in the odd-odd case
The question asks for closed forms of the discrete convolution
sum_{k=1}^{n-1} sigma_k(m) sigma_l(n-m) (in the notation sigma_k Delta sigma_l) and notes that for k and l
both odd closed forms (linear combinations of the sigma_i, via Eisenstein series) are known.
The question's actual asks (even or mixed parity) are NOT formalized. This file formalizes
only two instances of the odd-odd case that the question refers to, as finite checks for
1 <= n <= 60 (no proof for all n is claimed): for sigma_1 Delta sigma_1 the classical
12 * conv = 5 sigma_3(n) + (1 - 6 n) sigma_1(n), and for sigma_1 Delta sigma_3 the formula
240 * conv = 21 sigma_5(n) - 10 (3 n - 1) sigma_3(n) - sigma_1(n). Here sigma_k is Mathlib's
`ArithmeticFunction.sigma k`, the sum of the k-th powers of the divisors.

Source: https://mathoverflow.net/questions/293764

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_293764

open ArithmeticFunction

/-- The discrete convolution `sum_{m=1}^{n-1} sigma_k(m) sigma_l(n-m)`. -/
def conv (k l n : ℕ) : ℤ :=
  ∑ m ∈ Finset.Ico 1 n, ((ArithmeticFunction.sigma k m : ℕ) : ℤ) * ((ArithmeticFunction.sigma l (n - m) : ℕ) : ℤ)

theorem main : ∀ n ∈ Finset.Icc 1 60,
    12 * conv 1 1 n = 5 * ((ArithmeticFunction.sigma 3 n : ℕ) : ℤ) + (1 - 6 * (n : ℤ)) * ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) ∧
    240 * conv 1 3 n = 21 * ((ArithmeticFunction.sigma 5 n : ℕ) : ℤ) - 10 * (3 * (n : ℤ) - 1) * ((ArithmeticFunction.sigma 3 n : ℕ) : ℤ)
      - ((ArithmeticFunction.sigma 1 n : ℕ) : ℤ) := by sorry

end OMA.S_mo_293764
