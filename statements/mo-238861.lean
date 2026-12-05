import Mathlib

/-!
For the Christoffel–Darboux quotient appearing in the question, exchanging
its two arguments preserves the kernel. For differentiable f and g, its
continuous diagonal limit is f′(a)g(a)−f(a)g′(a). This treats the generic
quotient, not the eigenvalue problem or the gamma-function specialization.

Source: https://mathoverflow.net/questions/238861
Formalization: AI-generated with Codex (model gpt-6.1-terra), submitted by @Genbox.
-/

namespace OMA.S_mo_238861

open Filter
open scoped Topology

theorem main : ∀ (f g : ℝ → ℝ) (a : ℝ), DifferentiableAt ℝ f a →
    DifferentiableAt ℝ g a →
    (∀ x y, (f x*g y-f y*g x)/(x-y) = (f y*g x-f x*g y)/(y-x)) ∧
    Tendsto (fun x => (f x*g a-f a*g x)/(x-a)) (𝓝[≠] a)
      (𝓝 (deriv f a*g a-f a*deriv g a)) := by sorry

end OMA.S_mo_238861