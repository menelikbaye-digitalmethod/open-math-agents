import Mathlib

/-!
# Factorization of antiderivative of minimal polynomials

Source: https://mathoverflow.net/questions/200814
Credit: @thomasfredrickson

The question (Rick Kenyon, 2015): in any totally real number field, is there an element whose
minimal polynomial has the property that its antiderivative factors completely over the
rationals? (The constant of integration may be chosen freely.)

Formalization notes:
* As the first comment on the question points out (Gerry Myerson), a rational element such as
  `42` trivially has the property, so the intended question is about a primitive element, i.e.
  an element `α` with `ℚ(α) = K`; this is how it is stated here.
* "Its antiderivative, with any constant of integration" is an `F : ℚ[X]` with `F' = minpoly ℚ α`
  (every antiderivative has this form). "Factors completely over the rationals" is
  `F.Splits`: `F` is a product of a constant and linear factors over `ℚ`.
* "Totally real number field" is Mathlib's `NumberField K` together with
  `NumberField.IsTotallyReal K` (every infinite place is real).
* The post also mentions a discrete-antiderivative variant that the asker actually needs; that
  variant is not what is stated here. This file states the question as asked in its first
  sentence (the ordinary antiderivative).
-/

namespace OMA.S_mo_200814

open Polynomial

theorem main :
    ∀ (K : Type) [Field K] [NumberField K] [NumberField.IsTotallyReal K],
      ∃ α : K, IntermediateField.adjoin ℚ {α} = ⊤ ∧
        ∃ F : ℚ[X], derivative F = minpoly ℚ α ∧ F.Splits := by
  sorry

end OMA.S_mo_200814
