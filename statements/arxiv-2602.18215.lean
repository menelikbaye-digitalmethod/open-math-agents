import Mathlib

/-!
# A third-derivative limit from Taylor expansions

Source: https://arxiv.org/abs/2602.18215, the Lemma labelled `lemma_derivatives_calc1`
(Renzo Bruera, "On the shape of minimizers for the periodic nonlocal perimeter in ℝ²").

Let `f : ℝ → ℝ` be three times differentiable. Then
`lim_{δ → 0} (f''(δ) - 2 (f'(δ) - (f(δ) - f(0))/δ)/δ)/δ = f'''(0)/3`.

Conventions: "three times differentiable" is that `f`, `f' = deriv f` and `f'' = deriv (deriv f)`
are differentiable on `ℝ`; `f''' = deriv (deriv (deriv f))`; the limit is taken over `δ ≠ 0`
(the filter `𝓝[≠] 0`).

Credit: @yhay81

Not stated: the paper's results on minimizers of the periodic nonlocal perimeter.
-/

namespace OMA.S_arxiv_2602_18215

open Filter Topology

theorem main : ∀ f : ℝ → ℝ, Differentiable ℝ f → Differentiable ℝ (deriv f) →
    Differentiable ℝ (deriv (deriv f)) →
    Tendsto (fun δ : ℝ => (deriv (deriv f) δ - 2 * ((deriv f δ - (f δ - f 0) / δ) / δ)) / δ)
      (𝓝[≠] 0) (𝓝 (deriv (deriv (deriv f)) 0 / 3)) := by
  sorry

end OMA.S_arxiv_2602_18215
