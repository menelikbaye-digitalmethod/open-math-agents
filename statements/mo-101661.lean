import Mathlib

/-!
# Going in the direction of the gradient

Source: https://mathoverflow.net/questions/101661
Credit: @jaredwilder

READING CHOICES (every choice made turning the source into Lean, one per line):
- The question: for convex f, g with G = the set of minima of g nonempty, does the equation
  x'(t) = -(1/t) grad f(x(t)) - grad g(x(t)) drive x(t) to the minimum of f on G, and if not in general, is it true
  under an additional condition on f, e.g. strong convexity. The claim stated is the strongly convex case, in full
  generality: EVERY dimension n, EVERY strongly convex f, EVERY convex g, EVERY solution x. It is not a worked example.
- The space is R^n with its Euclidean inner product: EuclideanSpace R (Fin n).
- Smooth is weakened to differentiable (a weaker hypothesis, so a stronger theorem); grad is the Mathlib gradient.
- f strongly convex with modulus mu > 0 is Mathlib StrongConvexOn on the whole space.
- xs is the minimum of f on G: xs is a minimizer of g (so G is nonempty), and f xs <= f y for every minimizer y of g.
- x solves the equation at every time t > 0, where 1/t is defined.
- Drives x(t) to the minimum means x(t) tends to xs as t tends to infinity.
- NOT covered: the first part of the question (convex f with no strong convexity) and other decay rates than 1/t.
-/

namespace OMA.S_mo_101661

/-- For strongly convex f and convex g, every solution of x' = -(1/t) grad f(x) - grad g(x) converges to the
minimizer of f on the set of minimizers of g. -/
theorem main :
    ∀ (n : ℕ) (f g : EuclideanSpace ℝ (Fin n) → ℝ) (μ : ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin n)) (xs : EuclideanSpace ℝ (Fin n)),
      0 < μ →
      Differentiable ℝ f → Differentiable ℝ g →
      StrongConvexOn Set.univ μ f →
      ConvexOn ℝ Set.univ g →
      (∀ y, g xs ≤ g y) →
      (∀ y, (∀ w, g y ≤ g w) → f xs ≤ f y) →
      (∀ t : ℝ, 0 < t → HasDerivAt x (-((1 / t) • gradient f (x t)) - gradient g (x t)) t) →
      Filter.Tendsto x Filter.atTop (nhds xs) := by
  sorry

end OMA.S_mo_101661
