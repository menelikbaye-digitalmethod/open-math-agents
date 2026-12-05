import Mathlib

/-!
# Half integral weight modular forms that reduce to a nonzero constant modulo a given prime

Source: https://mathoverflow.net/questions/360388
Credit: @bry789123-star

The post writes `B_k = N_k / D_k` (reduced numerator and denominator of the `k`-th Bernoulli
number) and, for a prime `p > 2`, considers the Eisenstein series
`E_{p-1}(z) = N_{p-1} - 2(p-1) D_{p-1} * sum_{n >= 1} sigma_{p-2}(n) q^n`. It states that the
Fourier coefficients are all integers and that the constant coefficient is the only one not
divisible by `p`. Here `coeff p n` is the coefficient of `q^n` (an integer by construction),
and the statement says that `p` does not divide the constant coefficient and divides every
other coefficient. (`B_{p-1}` has even index `p - 1 >= 2`, so the sign convention for `B_1`
plays no role.) The post's actual question, about half-integral weight forms, is not stated.
-/

namespace OMA.S_mo_360388

/-- The coefficient of `q^n` in the post's normalisation of `E_{p-1}`. -/
def coeff (p n : ℕ) : ℤ :=
  if n = 0 then (bernoulli (p - 1)).num
  else -(2 * ((p : ℤ) - 1) * ((bernoulli (p - 1)).den : ℤ) *
    (ArithmeticFunction.sigma (p - 2) n : ℤ))

theorem main :
    ∀ p : ℕ, p.Prime → 2 < p →
      ¬ (p : ℤ) ∣ coeff p 0 ∧ ∀ n : ℕ, 1 ≤ n → (p : ℤ) ∣ coeff p n := by
  sorry

end OMA.S_mo_360388
