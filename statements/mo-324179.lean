import Mathlib

/-!
# Topological dimension of the image of continuous surjective functions

Source: https://mathoverflow.net/questions/324179
Credit: @marcusbuffett
-/

namespace OMA.S_mo_324179

open scoped BigOperators

open Set

open Classical in
/-- Number of indexed covering sets containing a point. -/
noncomputable def multiplicity {X : Type*} {ι : Type} [Fintype ι]
    (U : ι → Set X) (x : X) : ℕ :=
  (Finset.univ.filter fun i => x ∈ U i).card

/-- For normal spaces, the finite open-cover characterization of Lebesgue
covering dimension at most d. -/
def CoverDimLE (X : Type*) [TopologicalSpace X] (d : ℕ) : Prop :=
  ∀ {ι : Type} [Fintype ι] (U : ι → Set X),
    (∀ i, IsOpen (U i)) → (∀ x, ∃ i, x ∈ U i) →
    ∃ (k : ℕ) (V : Fin k → Set X),
      (∀ j, IsOpen (V j)) ∧ (∀ x, ∃ j, x ∈ V j) ∧
      (∀ j, ∃ i, V j ⊆ U i) ∧ (∀ x, multiplicity V x ≤ d + 1)

/-- A sufficient condition for a continuous surjection to preserve the
dimension bound is a continuous section. -/
theorem main :
    ∀ {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [NormalSpace X] [NormalSpace Y]
      (f : X → Y), Continuous f →
      (∃ s : Y → X, Continuous s ∧ Function.RightInverse s f) →
      ∀ d : ℕ, CoverDimLE X d → CoverDimLE Y d := by
  sorry

end OMA.S_mo_324179
