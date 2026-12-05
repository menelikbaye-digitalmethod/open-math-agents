import Mathlib

/-!
# Generating function of the alternating even terms in the Vandermonde convolution

Question: the generating function
`G(x) = sum_i sum_r (-1)^i C(k,2i) C(n-k,r) x^(2i) x^r`
is claimed to equal `1/2 ((1 + x*I)^k + (1 - x*I)^k) (1 + x)^(n-k)` (with `I^2 = -1`), and the asker
wants a single-binomial form for the coefficient of `x^l`.

Formalized here: only the displayed closed form of `G`, for all natural numbers `k <= n`, as an identity
in the polynomial ring `ℂ[X]` (the double sum is taken over `i = 0..k` and `r = 0..n-k`, which are all
the nonzero terms). The question about a single-binomial expression for the coefficients is NOT
formalized.

Source: https://mathoverflow.net/questions/213076
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_213076

open Polynomial in
theorem main : ∀ k n : ℕ, k ≤ n →
    (∑ i ∈ Finset.range (k + 1), ∑ r ∈ Finset.range (n - k + 1),
        C ((-1 : ℂ) ^ i * (k.choose (2 * i) : ℂ) * ((n - k).choose r : ℂ)) * X ^ (2 * i) * X ^ r :
        Polynomial ℂ)
      = C (1 / 2 : ℂ) * ((1 + C Complex.I * X) ^ k + (1 - C Complex.I * X) ^ k) * (1 + X) ^ (n - k) := by
  sorry

end OMA.S_mo_213076
