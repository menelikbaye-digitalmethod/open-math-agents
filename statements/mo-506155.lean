import Mathlib

/-! Source: https://mathoverflow.net/questions/506155 -/

namespace OMA.S_mo_506155

open Set Filter
open scoped Topology NNReal

/-- Continuous paths on the closed time interval of the initial-value problem. -/
abbrev Paths (a b : ℝ) := C(Set.Icc a b, ℝ)

/-- Picard iteration that contracts uniformly also contracts for a complete metric on the same continuous functions with strictly finer topology. -/
theorem main : ∀ (a b y₀ : ℝ) (hab : a ≤ b) (f : ℝ → ℝ → ℝ)
    (T : Paths a b → Paths a b) (k : ℝ≥0),
  (∀ u t, T u t = ODE.picard f a y₀ (fun s => u (Set.projIcc a b hab s)) t) →
  k < 1 → (∀ u v, dist (T u) (T v) ≤ k * dist u v) →
  ∃ m : MetricSpace (Paths a b),
    @CompleteSpace _ m.toUniformSpace ∧
    m.toUniformSpace.toTopologicalSpace < (inferInstance : TopologicalSpace (Paths a b)) ∧
    @ContractingWith _ m.toEMetricSpace k T := by sorry

end OMA.S_mo_506155
