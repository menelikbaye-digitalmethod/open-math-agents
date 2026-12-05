import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Defs

/-!
# Weak convergence in the space of Lipschitz Functions

Source: https://mathoverflow.net/questions/159093
Credit: @yhay81

The question considers the Banach space `X` of Lipschitz functions `g : [0, 1] → ℝ` with
`g(0) = 0`, normed by the Lipschitz constant, and a sequence `f_n ∈ X` with `‖f_n‖_L ≤ K`.
A subsequence converges in `C^0` to a continuous `f`, and the question states: "Nevertheless,
the function `f` is Lipschitz and `‖f‖_L ≤ K`." It then asks when the convergence is weak.

That side claim is stated here, in a slightly stronger form: pointwise convergence on `[0, 1]`
(implied by `C^0` convergence) of functions that are `K`-Lipschitz on `[0, 1]` and vanish at
`0` gives a limit that is `K`-Lipschitz on `[0, 1]` and vanishes at `0`, i.e. `f ∈ X` with
`‖f‖_L ≤ K`.

Not stated here: the question about weak (or weak-star) convergence.
-/

namespace OMA.S_mo_159093

/-- A pointwise limit on `[0, 1]` of `K`-Lipschitz functions vanishing at `0` is again
`K`-Lipschitz on `[0, 1]` and vanishes at `0`. -/
theorem main :
    ∀ (K : NNReal) (fs : ℕ → ℝ → ℝ) (f : ℝ → ℝ),
      (∀ n, LipschitzOnWith K (fs n) (Set.Icc 0 1) ∧ fs n 0 = 0) →
      (∀ x ∈ Set.Icc (0 : ℝ) 1, Filter.Tendsto (fun n => fs n x) Filter.atTop (nhds (f x))) →
        LipschitzOnWith K f (Set.Icc 0 1) ∧ f 0 = 0 := by
  sorry

end OMA.S_mo_159093
