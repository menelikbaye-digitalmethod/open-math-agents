import Mathlib.Analysis.CStarAlgebra.Spectrum

/-!
# C*-algebras in which the spectral radius is comparable to the norm

Source: https://mathoverflow.net/questions/245134

In every commutative `C*`-algebra, the spectral radius equals the norm: `r(a) = ‖a‖` for all `a`.
The source asks: for which `C*`-algebras `A` does there exist a constant `C > 0` such that
`C * ‖a‖ ≤ r(a)` for all `a ∈ A`?

The answer is: precisely the commutative `C*`-algebras (Le Page's theorem). In one direction, if `A`
is commutative then every element is normal and `r(a) = ‖a‖` (so `C = 1` works). Conversely, if
`C * ‖a‖ ≤ r(a)` for all `a ∈ A` with `C > 0`, then for any `x, y ∈ A` the entire function
`f(z) = exp(z x) y exp(-z x)` has constant spectral radius `r(f(z)) = r(y)` and is therefore
bounded in norm by `‖y‖ / C`; by Liouville's theorem `f` is constant, so `0 = f'(0) = x y - y x`.

Conventions:
* `A` ranges over unital complex `C*`-algebras (`CStarAlgebra A`), on which Mathlib's
  `spectralRadius ℂ : A → ENNReal` is defined.
* The inequality `C * ‖a‖ ≤ r(a)` is expressed as `ENNReal.ofReal (C * ‖a‖) ≤ spectralRadius ℂ a`.
-/

namespace OMA.S_mo_245134

/-- A (unital) `C*`-algebra admits a constant `C > 0` with `C * ‖a‖ ≤ r(a)` for all `a`
if and only if it is commutative. -/
theorem main :
    ∀ (A : Type) [CStarAlgebra A],
      (∃ C : ℝ, 0 < C ∧ ∀ a : A, ENNReal.ofReal (C * ‖a‖) ≤ spectralRadius ℂ a) ↔
        ∀ x y : A, x * y = y * x := by
  sorry

end OMA.S_mo_245134
