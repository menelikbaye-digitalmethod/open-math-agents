import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Instances.Complex

/-!
# Non-holomorphicity of Hecke regularization of weight-2 level-1 Eisenstein series

Source: https://mathoverflow.net/questions/429392 (xir, 29 Aug 2022).

For `τ = x + i y` in the upper half-plane (`y > 0`) and `s > 0`, consider the Hecke-regularized
weight-2 level-1 Eisenstein summands `(m + τ n)⁻² ‖m + τ n‖^(-s)` for `(m, n) ∈ ℤ² \ {(0, 0)}`.
Differentiating termwise with respect to `τ̄` via `∂/∂τ̄ = (1/2)(∂/∂x + i ∂/∂y)` gives an
absolutely convergent series for every `s > 0`, but contrary to the naive expectation from the
explicit factor of `s`, this series does not tend to `0` as `s → 0⁺`.
-/

namespace OMA.S_mo_429392

/-- The `(m, n)`-summand of the Hecke-regularized weight-2 Eisenstein series at `τ = x + i y`
and parameter `s`. -/
noncomputable def term (s : ℝ) (mn : ℤ × ℤ) (x y : ℝ) : ℂ :=
  ((mn.1 : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I) * (mn.2 : ℂ)) ^ (-2 : ℤ) *
    ((‖(mn.1 : ℂ) + ((x : ℂ) + (y : ℂ) * Complex.I) * (mn.2 : ℂ)‖ ^ (-s) : ℝ) : ℂ)

/-- Termwise Wirtinger antiholomorphic derivative `∂/∂τ̄ = (1/2)(∂/∂x + i ∂/∂y)` of `term s mn`
at `τ = x + i y`. -/
noncomputable def dbarTerm (s : ℝ) (mn : ℤ × ℤ) (x y : ℝ) : ℂ :=
  (1 / 2 : ℂ) * (deriv (fun t : ℝ => term s mn t y) x +
    Complex.I * deriv (fun u : ℝ => term s mn x u) y)

/-- For every `τ = x + i y` in the upper half-plane (`0 < y`), the termwise `∂/∂τ̄` series of the
Hecke-regularized weight-2 Eisenstein series is summable for all `s > 0`, and its sum does not
tend to `0` as `s → 0⁺`. -/
theorem main :
    ∀ (x y : ℝ), 0 < y →
      (∀ (s : ℝ), 0 < s →
        Summable (fun mn : {mn : ℤ × ℤ // mn ≠ (0, 0)} => dbarTerm s mn.1 x y)) ∧
      ¬ Filter.Tendsto
          (fun s : ℝ => ∑' mn : {mn : ℤ × ℤ // mn ≠ (0, 0)}, dbarTerm s mn.1 x y)
          (nhdsWithin 0 (Set.Ioi 0))
          (nhds 0) := by
  sorry

end OMA.S_mo_429392
