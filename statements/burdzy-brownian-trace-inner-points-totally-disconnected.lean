import Mathlib
import Mathlib.Probability.BrownianMotion.Basic

/-!
# Trace points of planar Brownian motion off all complementary boundaries

Krzysztof Burdzy, "My favorite open problems", Problem 2(ii).
https://sites.math.washington.edu/~burdzy/open_mathjax.php
Credit: @huddster2000

Let `{A_k}` be the connected components of the complement of the trace
`X[0,1]` of planar Brownian motion, and let `K = X[0,1] \ ⋃ₖ ∂A_k`. The source
calls a set totally disconnected if it has no connected subsets containing more
than one point, which is Mathlib's `IsTotallyDisconnected`. The question asks
whether `K` is totally disconnected, almost surely. Planar Brownian motion has
two independent standard real Brownian coordinates. The complementary
components are the sets `connectedComponentIn (X[0,1])ᶜ x` for `x ∉ X[0,1]`,
and `∂` is the topological boundary (`frontier`).
-/

namespace OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

abbrev Plane := ℝ × ℝ

def Trace {Ω : Type} (X Y : ℝ≥0 → Ω → ℝ) (ω : Ω) : Set Plane :=
  (fun t => (X t ω, Y t ω)) '' Set.Icc 0 1

def InnerTracePoints (T : Set Plane) : Set Plane :=
  T \ ⋃ x ∈ Tᶜ, frontier (connectedComponentIn Tᶜ x)

theorem main : ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : ℝ≥0 → Ω → ℝ), IsBrownianReal X P → IsBrownianReal Y P →
    IndepFun (fun ω t => X t ω) (fun ω t => Y t ω) P →
    ∀ᵐ ω ∂P, IsTotallyDisconnected (InnerTracePoints (Trace X Y ω)) := by
  sorry

end OMA.S_burdzy_brownian_trace_inner_points_totally_disconnected
