import Mathlib

/-!
# Characterization of uniformly convergent sequence of functions

Source: https://mathoverflow.net/questions/357797
Credit: @xor2k

The question (MathOverflow 357797) reads:
  Let f_n a sequence of continuos function from a metric space (X,d) itself. If f_n converge
  uniformly to a function f and φ is real valued uniformly continuos function defined on X, then
  φ∘f_n converge to φ∘f uniformly.
  [proof of this direction]
  Question: Conversely, if φ∘f_n converge uniformly to φ∘f for all real valued uniformly
  continuos function φ defined on X, then f_n converge uniformly to f?

What is stated: the converse, as asked. For every metric space X, every sequence of continuous
maps f_n : X → X and every map f : X → X, if φ ∘ f_n converges uniformly on X to φ ∘ f for every
uniformly continuous φ : X → ℝ, then f_n converges uniformly to f. The direction proved in the
post and the remark on pointwise convergence are not stated.

Conventions:
* Uniform convergence of a sequence is Mathlib's `TendstoUniformly` along `Filter.atTop` on ℕ,
  with the metric of X and the usual metric of ℝ.
* The limit f is an arbitrary map X → X (the question does not assume it continuous); the maps
  f_n are continuous, as in the question.
-/

namespace OMA.S_mo_357797

/-- If `φ ∘ f_n → φ ∘ f` uniformly for every uniformly continuous `φ : X → ℝ`, then
`f_n → f` uniformly. -/
theorem main :
    ∀ (X : Type) [MetricSpace X] (F : ℕ → X → X) (f : X → X),
      (∀ n, Continuous (F n)) →
      (∀ φ : X → ℝ, UniformContinuous φ →
        TendstoUniformly (fun n => φ ∘ F n) (φ ∘ f) Filter.atTop) →
      TendstoUniformly F f Filter.atTop := by
  sorry

end OMA.S_mo_357797
