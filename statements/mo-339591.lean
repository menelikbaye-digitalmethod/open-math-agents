import Mathlib
/-! # Type II singularities for 3D Ricci flow
Source: https://mathoverflow.net/questions/339591

A counterexample to the spectral comparison used in the question, in the
round shrinking sector. For a round three-sphere with unit initial sectional
curvature and metric `a(t) g₀`, the covariant Ricci tensor is `2 g₀` and is
parallel. Ricci flow is thus `a' = -4`; all three eigenvalues of the Ricci
endomorphism are `2 / a(t)`. These scalar equations encode the round sector.
The theorem works for every positive initial scale and every time before
extinction, rather than checking a single numerical instance.
-/
namespace OMA.S_mo_339591

def Q (x y z : ℝ) : ℝ := 2*x^2-y^2-z^2-x*y-x*z+2*y*z

/-- The proposed spectral ODE has a constant isotropic solution `b` agreeing
initially with the Ricci eigenvalues, whereas the round-flow eigenvalues
strictly exceed `b` at every positive time. Their derivative includes the
missing `2 Ric²` term. This identifies a flaw in the argument, without
asserting that a round solution is itself type II. -/
theorem main :
    ∀ a₀ : ℝ, 0 < a₀ →
    ∃ a b : ℝ → ℝ,
      a 0 = a₀ ∧ b 0 = 2 / a₀ ∧
      ∀ t : ℝ, 0 ≤ t → t < a₀ / 4 →
        0 < a t ∧ HasDerivAt a (-2 * 2) t ∧
        HasDerivAt b (-Q (b t) (b t) (b t)) t ∧
        HasDerivAt (fun s => 2 / a s)
          (-Q (2 / a t) (2 / a t) (2 / a t) + 2 * (2 / a t)^2) t ∧
        (0 < t → b t < 2 / a t) := by sorry
end OMA.S_mo_339591
