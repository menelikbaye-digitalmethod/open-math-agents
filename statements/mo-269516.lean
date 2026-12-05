import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Data.Complex.Basic

/-!
# Characterizing all simple algebraic ring extensions of $\mathbb{C}[x]$ having no prime elements

Source: https://mathoverflow.net/questions/269516
Credit: @yhay81

The question asks which rings `ℂ[x][w]`, with `w` algebraic over `ℂ[x]`, have no prime
elements. A comment answering an earlier remark (that smooth curves of positive genus give
no prime elements) offers an example: for `R = ℂ[x][w]` with `w² = x⁴ + x`, a smooth curve of
genus one, the element `w - x²` is prime and defines the origin `x = w = 0`.

Stated here: the algebraic part of that example. With `R = ℂ[x][t] / (t² - (x⁴ + x))`
(`AdjoinRoot` of `t² - (x⁴ + x)` over `ℂ[x]`, with `w` its root), the element `w - x²` is
prime, and the ideal it generates is the ideal `(x, w)` of the origin.

Not stated here: that the curve is smooth of genus one, and the question's
characterization problem.
-/

namespace OMA.S_mo_269516

open Polynomial

/-- The polynomial `t² - (x⁴ + x)` over `ℂ[x]`. -/
noncomputable abbrev P : (ℂ[X])[X] := X ^ 2 - C (X ^ 4 + X)

/-- In `ℂ[x][w]` with `w² = x⁴ + x`, the element `w - x²` is prime and generates `(x, w)`. -/
theorem main :
    Prime (AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)) ∧
      Ideal.span {AdjoinRoot.root P - AdjoinRoot.of P (X ^ 2)} =
        Ideal.span {AdjoinRoot.of P X, AdjoinRoot.root P} := by
  sorry

end OMA.S_mo_269516
