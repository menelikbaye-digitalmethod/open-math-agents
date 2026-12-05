import Mathlib

/-! # Is the following generalization of piecewise continuity equivalent to any other common types of functions on metric spaces?
https://mathoverflow.net/questions/395373

We read the edited (3) literally: it asserts convergence of the sequence in X, not convergence of its image under f. Rooted trees are encoded by prefix-closed families of finite paths; branches are maximal prefix chains in the family.
-/
namespace OMA.S_mo_395373
open Set Filter Topology

def TreeContinuous {X Y : Type*} [MetricSpace X] [MetricSpace Y] (_f : X → Y) : Prop :=
  ∃ (A : Type) (T : Set (List A)) (G : List A → Set X),
    [] ∈ T ∧ (∀ p ∈ T, ∀ q, q <+: p → q ∈ T) ∧
    (∀ p ∈ T, IsOpen (G p)) ∧ Dense (G []) ∧
    (∀ p ∈ T, G p ⊆ closure (⋃ a : A, ⋃ (_ : p ++ [a] ∈ T), G (p ++ [a]))) ∧
    ∀ B : Set (List A), B ⊆ T → (∀ p ∈ B, ∀ q ∈ B, p <+: q ∨ q <+: p) →
      (∀ C, B ⊆ C → C ⊆ T → (∀ p ∈ C, ∀ q ∈ C, p <+: q ∨ q <+: p) → C = B) →
      ∀ x : X, (∀ p ∈ B, x ∈ closure (G p)) → ∀ u : ℕ → X,
        Tendsto u atTop (𝓝 x) → ∃ y : X, Tendsto u atTop (𝓝 y)

/-- Under the edited wording the class is unrestricted. -/
theorem main : ∀ {X Y : Type*} [MetricSpace X] [MetricSpace Y] (f : X → Y), TreeContinuous f := by sorry
end OMA.S_mo_395373
