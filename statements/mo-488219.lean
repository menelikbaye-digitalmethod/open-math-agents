import Mathlib.Topology.Compactness.Paracompact

/-!
# A paracompact space with no σ-discrete locally finite open refinement for some open cover

Source: https://mathoverflow.net/questions/488219
Credit: @qxy2003

Jakobian asks for an example that separates paracompactness from the open-cover
property called almost full normality in the question.
-/

namespace OMA.S_mo_488219

/-- Each point has an open neighborhood meeting at most one member of the family. -/
def IsDiscreteFamily {X : Type*} [TopologicalSpace X] (F : Set (Set X)) : Prop :=
  ∀ x : X, ∃ W : Set X, IsOpen W ∧ x ∈ W ∧
    {s ∈ F | (s ∩ W).Nonempty}.Subsingleton

/-- Every open cover admits a locally finite open refinement which is a countable
union of discrete families. -/
def AlmostFullyNormal (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ U : Set (Set X), (∀ s ∈ U, IsOpen s) → ⋃₀ U = Set.univ →
    ∃ V : Set (Set X), (∀ s ∈ V, IsOpen s ∧ ∃ t ∈ U, s ⊆ t) ∧
      ⋃₀ V = Set.univ ∧ LocallyFinite (fun s : V => (s : Set X)) ∧
      ∃ F : ℕ → Set (Set X), V = (⋃ n, F n) ∧ ∀ n, IsDiscreteFamily (F n)

theorem main :
    ∃ (X : Type) (t : TopologicalSpace X),
      @ParacompactSpace X t ∧ ¬ @AlmostFullyNormal X t := by
  sorry

end OMA.S_mo_488219
