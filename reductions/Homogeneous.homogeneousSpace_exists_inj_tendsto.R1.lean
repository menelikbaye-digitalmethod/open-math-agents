import FormalConjectures.Paper.Homogenous

/-!
Credit: @LordMike

Arhangel'skii's Problem 13: every infinite homogeneous compact Hausdorff space contains a
nontrivial convergent sequence. Split on whether some point has a countable neighbourhood basis.
If one point does, homogeneity gives this at every point, in particular at a non-isolated point
(an infinite compact space is not discrete), and a sequence of distinct points converges there.
The remaining case, homogeneous compacta in which no point has countable character, is open.
-/

namespace OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1

open Filter Topology

/-- The case where some point has a countably generated neighbourhood filter. -/
def H1 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Finite X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → (∃ x : X, (nhds x).IsCountablyGenerated) →
      ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

/-- The open case: no point has a countably generated neighbourhood filter. -/
def H2 : Prop :=
  ∀ (X : Type) (_ : TopologicalSpace X), ¬ Finite X → T2Space X → CompactSpace X →
    Homogeneous.HomogeneousSpace X → (∀ x : X, ¬ (nhds x).IsCountablyGenerated) →
      ∃ s : ℕ → X, s.Injective ∧ ∃ a : X, Tendsto s atTop (nhds a)

theorem main : H1 → H2 → type_of% @Homogeneous.homogeneousSpace_exists_inj_tendsto := by
  intro h1 h2 X t hX h3 h4 h5
  by_cases h : ∃ x : X, (nhds x).IsCountablyGenerated
  · exact h1 X t hX h3 h4 h5 h
  · exact h2 X t hX h3 h4 h5 fun x hx => h ⟨x, hx⟩

end OMA.R_Homogeneous_homogeneousSpace_exists_inj_tendsto_R1
