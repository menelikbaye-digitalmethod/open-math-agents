import Mathlib

/-!
# On sums of cubes of four integer valued polynomials

Source: https://mathoverflow.net/questions/446494
Credit: @JeremyDevs

Question (MathOverflow 446494, 2023). Suppose `α_i(x)`, `i = 1, 2, 3, 4`, are polynomials and
`P`, `Q` are integers such that `∑_{1≤i≤4} α_i(x)^3 = P x + Q` for every `x`. If the `α_i` have
integer coefficients then `3 ∣ P` (by differentiation) and also `2 ∣ P`. Consider instead the
larger class of polynomials with rational coefficients that are integer-valued on the integers;
then `2 ∣ P` may fail, but it appears that we still have `3 ∣ P`. How does one prove this in
general, if it is true?

`main` states the claim `3 ∣ P`.

Conventions:
* The `α_i` are elements of `Polynomial ℚ` with `α_i(z) ∈ ℤ` for every integer `z`, and the
  identity `∑ α_i^3 = P x + Q` is an identity of polynomials.
-/

namespace OMA.S_mo_446494

/-- If four integer-valued rational polynomials satisfy `∑ α_i^3 = P x + Q` with integers
`P, Q`, then `3 ∣ P`. -/
theorem main : ∀ (α : Fin 4 → Polynomial ℚ) (P Q : ℤ),
    (∀ i : Fin 4, ∀ z : ℤ, ∃ w : ℤ, (α i).eval (z : ℚ) = (w : ℚ)) →
    ∑ i : Fin 4, α i ^ 3 = Polynomial.C (P : ℚ) * Polynomial.X + Polynomial.C (Q : ℚ) →
    (3 : ℤ) ∣ P := by
  sorry

end OMA.S_mo_446494
