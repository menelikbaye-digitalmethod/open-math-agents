import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.FDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.Complex

/-!
# Divergence of coefficient sums in Landau's theorem

The author asks in the comments whether coefficient partial sums tending to
positive infinity force a singularity on the line of ordinary convergence.
The following counterexample formulation fixes the abscissa at one and asks
for a holomorphic continuation to the whole half-plane of positive real part.
All Dirichlet partial sums are taken in their original integer order.

Source: https://mathoverflow.net/questions/489035

Credit: @sachii-z
-/

open Filter
open scoped Topology

namespace OMA.S_mo_489035

/-- Sum over the integers strictly below the cutoff. The coefficient at zero
is required to vanish, so the Dirichlet series starts at one. -/
noncomputable def partialSum (c : ℕ → ℝ) (s : ℂ) (N : ℕ) : ℂ :=
  ∑ n ∈ Finset.range N, (c n : ℂ) * (n : ℂ) ^ (-s)

theorem main : ∃ (c : ℕ → ℝ) (F : ℂ → ℂ),
    c 0 = 0 ∧
    Tendsto (fun N => ∑ n ∈ Finset.range N, c n) atTop atTop ∧
    (∀ s : ℂ, 1 < s.re → Tendsto (partialSum c s) atTop (𝓝 (F s))) ∧
    (∀ s : ℂ, s.re ≤ 1 → ¬ ∃ L : ℂ, Tendsto (partialSum c s) atTop (𝓝 L)) ∧
    DifferentiableOn ℂ F {s : ℂ | 0 < s.re} := by
  sorry

end OMA.S_mo_489035
