import Mathlib
/-! # The stochastic parallel transport as a limit of piecewise geodesic parallel transports
https://mathoverflow.net/questions/425294

We describe the topology, not an existence theorem for the stochastic limit.
Take μ to be the path law (in particular Wiener measure), and give E a fiber metric.
A transport representative is a section of the endpoint Hom bundle pulled back to
path space; measurable sections are identified up to μ-a.e. equality. The index D
parametrizes partitions, with mesh their maximum time step. To express convergence
using ordinary random variables we tag each operator with its endpoints. The extended
distance only ever compares operators with the same endpoints.
-/
namespace OMA.S_mo_425294
open Filter MeasureTheory Topology
variable {M : Type*} [TopologicalSpace M] (E : M → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
abbrev Paths (M : Type*) [TopologicalSpace M] := C(unitInterval, M)
abbrev Op (p : M × M) := E p.1 →L[ℝ] E p.2
abbrev Section := (c : Paths M) → Op E (c 0, c 1)
abbrev Tagged := Σ p : M × M, Op E p
noncomputable instance : EDist (Tagged E) := by
  classical
  exact ⟨fun a b => if h : a.1 = b.1 then edist (h ▸ a.2 : Op E b.1) b.2 else ⊤⟩
def tag (u : Section E) (c : Paths M) : Tagged E := ⟨(c 0, c 1), u c⟩
theorem main : ∀ {M : Type*} [TopologicalSpace M] (E : M → Type*) [∀ x, NormedAddCommGroup (E x)] [∀ x, NormedSpace ℝ (E x)]
    {D : Type*} (mesh : D → ℝ) [MeasurableSpace (Paths M)]
    (μ : Measure (Paths M)) [IsProbabilityMeasure μ] (U : D → Section E) (S : Section E),
    TendstoInMeasure μ (fun d => tag E (U d)) (comap mesh (𝓝 0)) (tag E S) ↔
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ d, |mesh d| < δ →
      μ {c | ε ≤ ‖U d c - S c‖} < ENNReal.ofReal η := by sorry
end OMA.S_mo_425294
