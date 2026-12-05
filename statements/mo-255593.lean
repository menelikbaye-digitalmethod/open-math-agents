import Mathlib
/-! # Compatible reductions of the structure group of a principal fiber bundle
https://mathoverflow.net/questions/255593 -/
namespace OMA.S_mo_255593
/-- In a principal bundle chart, a reduction is a continuously varying coset
with local adapted frames. `X` can be any open trivializing neighborhood. -/
def Adapted {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] [Group G]
    (H : Subgroup G) (Q : X → Set G) : Prop := ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧
    ∃ f : X → G, ContinuousOn f U ∧ ∀ y ∈ U, ∀ g, g ∈ Q y ↔ (f y)⁻¹ * g ∈ H
/-- Local common frames, an intrinsic condition independent of the bundle chart. -/
def Common {X G : Type*} [TopologicalSpace X] [TopologicalSpace G] (Q R : X → Set G) : Prop :=
  ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∃ f : X → G, ContinuousOn f U ∧ ∀ y ∈ U, f y ∈ Q y ∩ R y
/-- Sections of the associated discrete coset bundle on the circle, expressed
on its universal cover with the monodromy descent equation. -/
def Reduction {G : Type} [Group G] (m : G) (H : Subgroup G) : Prop :=
  ∃ s : ℝ → G ⧸ H, IsLocallyConstant s ∧ ∀ t, s (t+1) = m • s t
theorem main : (∀ (X G : Type) [TopologicalSpace X] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A B : Subgroup G) (Q R : X → Set G), Adapted A Q → Adapted B R →
  (Common Q R ↔ Adapted (A ⊓ B) (fun x => Q x ∩ R x))) ∧
  ¬ (∀ (G : Type) [Group G] [Fintype G] (m : G) (A B : Subgroup G),
  A ≠ B → Reduction m A → Reduction m B → Reduction m (A ⊓ B)) := by sorry
end OMA.S_mo_255593
