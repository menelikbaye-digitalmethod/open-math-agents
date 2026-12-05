import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Order.Group.Nat
import Mathlib.Data.Nat.Choose.Basic

/-!
# Factoring a polynomial that looks almost like a product of `(x + y_1)^{d_1}` and `(x + y_2)^{d_2}`

Source: https://mathoverflow.net/questions/487465
Credit: @yhay81

The question asks how to factor, and where the zeros are, of the polynomial
`P(x) = ∑_{0 ≤ i₁ ≤ d₁} ∑_{0 ≤ i₂ ≤ d₂} C(d₁ + d₂, i₁ + i₂) C(d₁, i₁) C(d₂, i₂) x^{i₁ + i₂}
y₁^{d₁ - i₁} y₂^{d₂ - i₂}`. A comment on the question (Robert Israel) states: "If `d₁ = 0` and
`d₂` is odd, the polynomial is divisible by `x + y₂`. Similarly if `d₁` is odd and `d₂ = 0`, it
is divisible by `x + y₁`." Both divisibility claims are stated here.

`P` is taken as a polynomial in `x` with coefficients in an arbitrary commutative ring `R`, and
`y₁, y₂ ∈ R`; taking `R = ℚ[y₁, y₂]` gives the claim for indeterminates `y₁, y₂`.

Not stated here: the rest of that comment (that these are the only cases with `d₁, d₂ ≤ 50`
where `P` is reducible over the rationals, a computer search) and the general question of how
`P` factors.
-/

namespace OMA.S_mo_487465

open Polynomial

/-- The polynomial of the question, in the variable `x = X`. -/
noncomputable def P {R : Type} [CommRing R] (d₁ d₂ : ℕ) (y₁ y₂ : R) : R[X] :=
  ∑ i₁ ∈ Finset.range (d₁ + 1), ∑ i₂ ∈ Finset.range (d₂ + 1),
    C (((d₁ + d₂).choose (i₁ + i₂) * d₁.choose i₁ * d₂.choose i₂ : ℕ) *
      y₁ ^ (d₁ - i₁) * y₂ ^ (d₂ - i₂)) * X ^ (i₁ + i₂)

/-- For odd `d`, `x + y₂` divides `P` when `(d₁, d₂) = (0, d)`, and `x + y₁` divides `P`
when `(d₁, d₂) = (d, 0)`. -/
theorem main :
    ∀ (R : Type) [CommRing R] (y₁ y₂ : R) (d : ℕ), Odd d →
      (X + C y₂ ∣ P 0 d y₁ y₂) ∧ (X + C y₁ ∣ P d 0 y₁ y₂) := by
  sorry

end OMA.S_mo_487465
