import Mathlib

/-!
# Infinitude of cyclotomic polynomials with a certain number of terms

Source: https://mathoverflow.net/questions/297329
Credit: @faddat

The question: Let `Φ_n` be the `n`th cyclotomic polynomial. Given an integer `k`, is there
always infinitely many integers `n` such that `Φ_n` has `k` terms, and if yes is it possible to
classify them?

The asked claim is stated here: for every `k ≥ 2` there are infinitely many `n` such that
`Φ_n` has exactly `k` terms.

Interpretation choices.

* `Φ_n` is `Polynomial.cyclotomic n ℤ`, and its number of terms is the number of its nonzero
  coefficients, `(Polynomial.cyclotomic n ℤ).support.card`.
* The claim is restricted to `k ≥ 2`: every `Φ_n` with `n ≥ 1` has a leading term and a nonzero
  constant term, so no `Φ_n` has fewer than two terms and the values `k ≤ 1` are degenerate.
  The examples discussed in the question are `k = 2, 3, 5, 7, 33`.
* The comments on the source page observe that an even number of terms larger than `2` never
  occurs (so the claim fails, for example for `k = 4`), because `Φ_n` is palindromic of even
  degree with odd middle coefficient when `n ≥ 3` is not a power of `2`.
-/

namespace OMA.S_mo_297329

/-- For every `k ≥ 2` there are infinitely many `n` such that `Φ_n` has exactly `k` terms. -/
theorem main :
    ∀ k : ℕ, 2 ≤ k → {n : ℕ | (Polynomial.cyclotomic n ℤ).support.card = k}.Infinite := by
  sorry

end OMA.S_mo_297329
