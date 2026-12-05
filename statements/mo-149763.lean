import Mathlib
/-! # Obstruction to definability of noncompact complex manifolds
https://mathoverflow.net/questions/149763 -/
namespace OMA.S_mo_149763
open Set Topology Manifold
open scoped ContDiff
abbrev E (n : ℕ) := Fin n → ℂ
/-- Locally a common zero locus of finitely many holomorphic functions. -/
def AnalyticSet {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] (s : Set M) : Prop :=
  ∀ p : M, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ k : ℕ, ∃ f : Fin k → M → ℂ,
    (∀ i, ContMDiffOn (𝓘(ℂ, E n)) (𝓘(ℂ)) ω (f i) U) ∧ ∀ x ∈ U, (x ∈ s ↔ ∀ i, f i x = 0)
/-- Necessary coordinate projection condition for a definable presentation in any o-minimal expansion: each unary projection of a named predicate is a finite union of convex sets. -/
def ProjectionCondition {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (E n) M] (d : ℕ) (c : M → Fin d → ℝ) : Prop :=
  ∀ s, AnalyticSet (n := n) s → ∀ i, ∃ t : Finset (Set ℝ), (∀ a ∈ t, a.OrdConnected) ∧ (fun x => c x i) '' s = ⋃₀ (↑t : Set (Set ℝ))
theorem main : ∀ (n : ℕ) (_ : 0 < n) (M : Type*) [TopologicalSpace M] [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [ChartedSpace (E n) M] [IsManifold (𝓘(ℂ, E n)) ω M] [Nonempty M] [ConnectedSpace M], ∀ d (c : M → Fin d → ℝ), Function.Injective c → ProjectionCondition (n := n) d c → IsCompact (univ : Set M) := by sorry
end OMA.S_mo_149763
