import Mathlib

/-!
# Factors of integer polynomials whose coefficients all have the same sign

Source: https://mathoverflow.net/questions/248741
Credit: @marcusbuffett

Question (MathOverflow 248741, 2016). Let `S ⊆ ℤ[x]` be the set of polynomials whose
coefficients are all `≥ 0` or all `≤ 0`; `S` is closed under multiplication. If `f ∈ S` and
`f = g h` with `g, h ∈ ℤ[x]`, must `g` and `h` lie in `S`? The asker notes that the answer is no
(`x³ + 1 = (x + 1)(x² - x + 1)`) and asks whether some extra restriction on `f` guarantees
`g, h ∈ S`.

`main` states both parts: the answer to the first question is no, and the restriction that `f`
be nonzero of degree at most `2` does guarantee `g, h ∈ S`.

Conventions:
* `SameSign f` means all coefficients of `f` are `≥ 0`, or all are `≤ 0`.
* Degrees are `Polynomial.natDegree`.
-/

namespace OMA.S_mo_248741

open Polynomial

/-- All coefficients of `f` are `≥ 0`, or all are `≤ 0`. -/
def SameSign (f : ℤ[X]) : Prop :=
  (∀ i, 0 ≤ f.coeff i) ∨ (∀ i, f.coeff i ≤ 0)

/-- Factors of a same-sign polynomial need not be same-sign, but they are when the polynomial
is nonzero of degree at most `2`. -/
theorem main :
    (¬ ∀ f g h : ℤ[X], SameSign f → f = g * h → SameSign g ∧ SameSign h) ∧
    (∀ f g h : ℤ[X], SameSign f → f ≠ 0 → f.natDegree ≤ 2 → f = g * h →
      SameSign g ∧ SameSign h) := by
  sorry

end OMA.S_mo_248741
