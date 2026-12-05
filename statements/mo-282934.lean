import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Problem: mo-282934 — Asymptotic behavior of gradient descent on a smooth, convex,
non-negative function with no finite minimum - part II
Source: https://mathoverflow.net/questions/282934
LeftToSolve: https://lefttosolve.com/p/mo-282934

Let `f : ℝ^d → ℝ_{≥ 0}` be a `C^∞` convex function with no finite minimizer
(i.e. `∀ x, ∇ f(x) ≠ 0`). Consider gradient descent with fixed step size `η > 0`:
  `x_{n+1} = x_n - η ∇ f(x_n)`.
The question asks whether requiring the Hessian `∇² f` to have a uniformly bounded
eigenvalue ratio is sufficient to guarantee that `x_n / ‖x_n‖` converges (for
sufficiently small `η > 0`).
-/

namespace OMA.S_mo_282934

open scoped ContDiff

/-- The Hessian of `f : ℝ^d → ℝ` has uniformly bounded eigenvalue ratio on `ℝ^d`:
there exists `K ≥ 1` such that `λ_max(∇² f(x)) ≤ K · λ_min(∇² f(x))` for every `x ∈ ℝ^d`,
stated via the Rayleigh quotient of the Hessian operator `fderiv ℝ (gradient f) x`. -/
def HasBoundedHessianEigenvalueRatio {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ∃ K : ℝ, 1 ≤ K ∧ ∀ x u v : EuclideanSpace ℝ (Fin d),
    ‖v‖ ^ 2 * inner ℝ (fderiv ℝ (gradient f) x u) u ≤
      K * ‖u‖ ^ 2 * inner ℝ (fderiv ℝ (gradient f) x v) v

/-- Fixed-step-size gradient descent iterates `x_{n+1} = x_n - η ∇ f(x_n)`. -/
noncomputable def gdOrbit {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (η : ℝ) (x₀ : EuclideanSpace ℝ (Fin d)) : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => x₀
  | n + 1 => gdOrbit f η x₀ n - η • gradient f (gdOrbit f η x₀ n)

/--
If `f : ℝ^d → ℝ_{≥ 0}` (`d ≥ 1`) is `C^∞` and convex with no finite minimizer
(`∀ x, ∇ f(x) ≠ 0`) and has uniformly bounded Hessian eigenvalue ratio, then for every
initial point `x₀ ∈ ℝ^d` and every sufficiently small step size `η > 0`, the normalized
gradient descent iterates `x_n / ‖x_n‖` converge to a unit vector as `n → ∞`.
-/
theorem main :
    ∀ (d : ℕ), 1 ≤ d →
    ∀ (f : EuclideanSpace ℝ (Fin d) → ℝ),
      ContDiff ℝ ∞ f →
      ConvexOn ℝ Set.univ f →
      (∀ x, 0 ≤ f x) →
      (∀ x, gradient f x ≠ 0) →
      HasBoundedHessianEigenvalueRatio f →
      ∀ x₀ : EuclideanSpace ℝ (Fin d),
        ∃ η₀ : ℝ, 0 < η₀ ∧ ∀ η : ℝ, 0 < η → η < η₀ →
          ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
            Filter.Tendsto (fun n => (‖gdOrbit f η x₀ n‖)⁻¹ • gdOrbit f η x₀ n)
              Filter.atTop (nhds u) := by
  sorry

end OMA.S_mo_282934
