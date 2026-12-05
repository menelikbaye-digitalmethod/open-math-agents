import Mathlib.Algebra.Polynomial.Degree.Defs

/-!
# Representing iteration of a function in PA

Source: https://mathoverflow.net/questions/369505
Credit: @yhay81

In the comments, David E Speyer considers the standard computable model of Robinson arithmetic
`Q`: the set `R₊` of integer polynomials `p ∈ ℤ[t]` that are `0` or have positive leading
coefficient, with the usual `+` and `*`. He writes that `f(x) = 2x` is a perfectly good
function `R₊ → R₊`, but that there is no function `g : R₊ → R₊` with `g(y+1) = 2 g(y)`, as
evidence that iterates such as `2^y` need not extend to this model.

A later comment observes that `g = 0` satisfies the recursion, so the literal claim fails
trivially. The statement here refutes the intended claim, that `2^y` itself does not extend:
there is a function `g : R₊ → R₊` with `g(0) = 1` and `g(y+1) = 2 g(y)` for every `y ∈ R₊`
(so `g(n) = 2^n` on the standard numbers). Functions on `R₊` are written as functions
`ℤ[X] → ℤ[X]` whose values on `R₊` lie in `R₊`; values off `R₊` play no role.

Not stated here: anything about representability of computable functions in `Q` or `PA`,
which is the topic of the question itself.
-/

namespace OMA.S_mo_369505

open Polynomial

/-- `Rplus` is the model `R₊`: the zero polynomial and the integer polynomials with positive
leading coefficient. -/
def Rplus : Set ℤ[X] :=
  {p | p = 0 ∨ 0 < p.leadingCoeff}

/-- On `R₊` there is a function `g : R₊ → R₊` with `g(0) = 1` and `g(y + 1) = 2 g(y)`. -/
theorem main :
    ∃ g : ℤ[X] → ℤ[X], (∀ p ∈ Rplus, g p ∈ Rplus) ∧ g 0 = 1 ∧
      ∀ p ∈ Rplus, g (p + 1) = 2 * g p := by
  sorry

end OMA.S_mo_369505
