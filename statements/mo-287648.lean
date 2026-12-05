import Mathlib

/-!
# Locally finite measures on a Polish space form a Polish space

Source: https://mathoverflow.net/questions/287648

Let `S` be a Polish space equipped with its Borel sigma-algebra. The space of locally finite
Borel measures on `S` is endowed with the vague topology, i.e. the coarsest topology making
the integration maps `μ ↦ ∫ x, f x ∂μ` continuous for all compactly supported continuous
functions `f : C_c(S, ℝ)`. The question asks whether this space is again a Polish space.
-/

namespace OMA.S_mo_287648

open MeasureTheory
open scoped CompactlySupported

/-- The type of locally finite Borel measures on `S`. -/
abbrev LocallyFiniteMeasure (S : Type) [TopologicalSpace S] [MeasurableSpace S] : Type :=
  {μ : Measure S // IsLocallyFiniteMeasure μ}

/-- The topology of vague convergence on locally finite measures: the coarsest topology
making `μ ↦ ∫ x, f x ∂μ` continuous for every `f : C_c(S, ℝ)`. -/
noncomputable abbrev vagueTopology (S : Type) [TopologicalSpace S] [MeasurableSpace S] :
    TopologicalSpace (LocallyFiniteMeasure S) :=
  ⨅ f : C_c(S, ℝ), TopologicalSpace.induced (fun μ => ∫ x, f x ∂μ.1) inferInstance

/-- Does the space of locally finite Borel measures on any Polish space `S`, equipped with
the vague topology, form a Polish space? -/
theorem main :
    ∀ (S : Type) [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S],
      @PolishSpace (LocallyFiniteMeasure S) (vagueTopology S) := by
  sorry

end OMA.S_mo_287648
