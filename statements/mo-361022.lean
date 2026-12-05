import Mathlib

/-!
# Derivative of a polynomial `P(z)` and the derivative of the conjugate reciprocal of `P(z)`

Source: https://mathoverflow.net/questions/361022
Credit: @faddat

The question: let `P(z) = ∑ a_k z^k` be a polynomial of degree `n` and
`Q(z) = z^n \overline{P(1/\overline{z})}` its conjugate reciprocal.  If `P` has no zeros in
`|z| < 1`, then `|P'(z)| ≤ |Q'(z)|` on `|z| = 1`.  The asker then shrinks the zero-free disc to
`|z| < K`, `K ≤ 1`, looks for a positive `f(K)` with `f(K) |P'(z)| ≤ |Q'(z)|` on `|z| = 1`, and
asserts: 'If the polynomial has all its zeros on `|z| = K`, then `|P'(z)| K^n ≤ |Q'(z)|`',
followed by the guess `f(K) = K^n / (1 + (|a_0|/|a_n| - K^n)(1 - K^n))` for the general case
(when all zeros lie on `|z| = K` one has `|a_0|/|a_n| = K^n`, so the guess specialises to the
asserted inequality).

Formalisation choices.
* `conjRecip P` is the conjugate reciprocal polynomial: writing `n = P.natDegree`,
  `z^n \overline{P(1/\overline{z})} = ∑_{k ≤ n} \overline{a_k} z^{n-k}`, which is how it is
  defined here (so it is a genuine polynomial, with no division by `z`).
* 'degree `n`' is `P ≠ 0` with `n = P.natDegree`.
* 'all its zeros on `|z| = K`' is `∀ w, P.IsRoot w → ‖w‖ = K`, with `0 < K ≤ 1`.
* The conclusion is the displayed inequality at every `z` with `‖z‖ = 1`.
The theorem is the asserted claim, stated as asked.
-/

namespace OMA.S_mo_361022

open Polynomial

/-- The conjugate reciprocal `Q(z) = z^n \overline{P(1/\overline{z})} = ∑ \overline{a_k} z^{n-k}`
of a polynomial `P` of degree `n`. -/
noncomputable def conjRecip (P : Polynomial ℂ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (P.natDegree + 1),
    C ((starRingEnd ℂ) (P.coeff k)) * X ^ (P.natDegree - k)

/-- If all zeros of `P` (of degree `n`) lie on `|z| = K ≤ 1`, then `K^n |P'(z)| ≤ |Q'(z)|` on
the unit circle. -/
theorem main :
    ∀ (P : Polynomial ℂ) (K : ℝ), P ≠ 0 → 0 < K → K ≤ 1 →
      (∀ w : ℂ, P.IsRoot w → ‖w‖ = K) →
      ∀ z : ℂ, ‖z‖ = 1 →
        K ^ P.natDegree * ‖(derivative P).eval z‖ ≤ ‖(derivative (conjRecip P)).eval z‖ := by
  sorry

end OMA.S_mo_361022
