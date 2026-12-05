import Mathlib
/-! # Spaces locally modeled on Cantor space
Source: https://mathoverflow.net/questions/368601

One alternative to Euclidean local models is Cantor space. Spaces with open
Cantor charts have a basis of compact open neighborhoods and no isolated points.
-/
namespace OMA.S_mo_368601
abbrev Cantor := ℕ → Bool
def CantorCharts (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ Cantor)
theorem main :
    CantorCharts Cantor ∧
    ∀ (X : Type*) [TopologicalSpace X] [T2Space X], CantorCharts X →
      (∀ x : X, ∀ V : Set X, IsOpen V → x ∈ V →
        ∃ K : Set X, x ∈ K ∧ K ⊆ V ∧ IsOpen K ∧ IsCompact K) ∧
      (∀ x : X, ¬ IsOpen ({x} : Set X)) := by sorry
end OMA.S_mo_368601
