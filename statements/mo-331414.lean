import Mathlib

/-!
# Is every algebraic curve the critical set of an algebraic function?

Source: https://mathoverflow.net/questions/331414
Credit: @faddat

The question: *Is every algebraic curve in `R^2` (`C^2`), the set of critical points of a
polynomial in `R[x,y]` (`C[x,y]`)? In particular what is a real (complex) polynomial whose
critical set is the circle (cylinder) `x^2+y^2=1`?*

This file formalises the real case, which is the case settled in the comments (the asker
later added that the complex case remains).

Formalisation choices.
* A polynomial in `R[x,y]` is an element of `MvPolynomial (Fin 2) ℝ`; a point of `R^2` is a
  function `v : Fin 2 → ℝ`.
* An algebraic curve in `R^2` is the real zero set `{v | eval v p = 0}` of a polynomial `p`.
  No non-degeneracy condition on `p` is imposed; this does not affect the answer, because the
  claim already fails for the curve named in the question, the circle `x^2 + y^2 = 1`.
* The critical set of `f` is the set of points where both coordinate derivatives `pderiv i f` vanish,
  `{v | ∀ i, eval v (pderiv i f) = 0}`.

`main` states the asked claim. It is false: a polynomial whose gradient vanishes on the unit
circle is constant on the circle, so on the closed unit disc it has a maximum or a minimum at
a point of the open disc (or is constant on the disc), which gives a critical point off the
circle. Hence no real polynomial has critical set exactly the circle.
-/

namespace OMA.S_mo_331414

/-- Every real plane algebraic curve (zero set of a polynomial in two variables) is the
set of critical points of some real polynomial in two variables. -/
theorem main : ∀ p : MvPolynomial (Fin 2) ℝ, ∃ f : MvPolynomial (Fin 2) ℝ,
    {v : Fin 2 → ℝ | ∀ i, MvPolynomial.eval v (MvPolynomial.pderiv i f) = 0} =
      {v : Fin 2 → ℝ | MvPolynomial.eval v p = 0} := by
  sorry

end OMA.S_mo_331414
