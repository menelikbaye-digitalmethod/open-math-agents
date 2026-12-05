import Mathlib

/-!
# Extending a prescribed local holomorphic flow

MathOverflow 405514, Global vector fields.
https://mathoverflow.net/questions/405514

The conjecture is stated on the Stein manifold ℂ, which suffices for a counterexample to
the general extension assertion. A constant vector field in the chart has a local flow
given by translation in the chart. The proposed extension must agree with that flow as a
germ at time zero and the prescribed point.
-/

open Filter Metric Set
open scoped Topology

namespace OMA.S_mo_405514

theorem main :
    ∀ (K : Set ℂ) (hK : IsCompact K) (p : ℂ) (hp : p ∈ K)
    (e : OpenPartialHomeomorph ℂ ℂ) (he : p ∈ e.source)
    (hForward : AnalyticAt ℂ (fun z => e z) p)
    (hInverse : AnalyticAt ℂ (fun w => e.symm w) (e p)) (v : ℂ),
    ∃ (U : Set ℂ) (ε : ℝ) (Φ : ℂ × ℂ → ℂ),
      IsOpen U ∧ K ⊆ U ∧ 0 < ε ∧
      AnalyticOnNhd ℂ Φ (ball 0 ε ×ˢ U) ∧
      (∀ z ∈ U, Φ (0, z) = z) ∧
      Φ =ᶠ[𝓝 ((0 : ℂ), p)] (fun tz => e.symm (e tz.2 + tz.1 * v)) := by
  sorry

end OMA.S_mo_405514
