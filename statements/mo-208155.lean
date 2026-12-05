import Mathlib

/-!
# convex function with distributional Hessian $D^2 f \leqslant \lambda$, $\lambda$-concave?

Source: https://mathoverflow.net/questions/208155 (mafan, 1 June 2015)
Credit: @sobrien032

My question is "Is $f$ $\lambda$-concave?"

Or for short, equivalently "Is the Hessian measure of a convex function $f$ has vanished
singular part, and at any second differential points $D^2f(x) \leqslant \lambda \cdot I$,
is $f$ $\lambda$-concave?".

`main` states the affirmative answer under the displayed distributional test inequality.

Conventions:
* `Space n` is real Euclidean space with coordinates indexed by `Fin n`. The statement
  is for every finite dimension, with empty coordinate sums in dimension zero.
* Convexity holds on the entire space. The real constant `λ` is positive and fixed for
  all tests. Each real-valued component is twice continuously differentiable and compactly
  supported. Integration uses Euclidean Lebesgue measure, and the square of a real number
  equals the square of its absolute value.
* `coordinateDeriv i` evaluates the Fréchet derivative on the `i`th coordinate unit vector.
  Applying it twice to the product of two components gives the indicated mixed partial.
* The question uses the upper-Hessian-bound convention for `λ`-concavity. Thus
  `f(x) - (λ/2) ‖x‖²` is concave, as indicated by the question's smooth approximation
  argument and Sebastian Goette's corrected comment.
* The question presents the Hessian-measure formulation as a restatement. The formal
  hypothesis is the full displayed test inequality. The Lebesgue-decomposition discussion
  and the proposed approximation argument are background, with no separate conclusion
  requested about them.
-/

namespace OMA.S_mo_208155

open MeasureTheory
open scoped ContDiff

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Coordinate partial derivative. -/
noncomputable def coordinateDeriv {n : ℕ} (i : Fin n) (g : Space n → ℝ) (x : Space n) : ℝ :=
  fderiv ℝ g x (PiLp.single 2 i 1)

/-- The distributional Hessian bound on a convex function implies semiconcavity. -/
theorem main :
    ∀ (n : ℕ) (f : Space n → ℝ) (lam : ℝ),
      ConvexOn ℝ Set.univ f → 0 < lam →
      (∀ ψ : Fin n → Space n → ℝ,
        (∀ i, ContDiff ℝ 2 (ψ i)) →
        (∀ i, HasCompactSupport (ψ i)) →
        (∑ i, ∑ j, ∫ x, f x * coordinateDeriv i (coordinateDeriv j (fun y => ψ i y * ψ j y)) x) ≤
          lam * ∑ i, ∫ x, (ψ i x) ^ 2) →
      ConcaveOn ℝ Set.univ (fun x => f x - (lam / 2) * ‖x‖ ^ 2) := by
  sorry

end OMA.S_mo_208155
