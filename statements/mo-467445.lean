import Mathlib

/-! # Meaning of “the singletons of Γ are a basis for Γ”
Source: https://mathoverflow.net/questions/467445
-/
namespace OMA.S_mo_467445

/-- A point basis meets every nonempty member of the pointclass. -/
def IsPointBasis {X : Type*} (Γ : Set (Set X)) (D : Set X) : Prop :=
  ∀ A ∈ Γ, A.Nonempty → (A ∩ D).Nonempty

/-- Points whose singletons belong to the pointclass. -/
def singletonPoints {X : Type*} (Γ : Set (Set X)) : Set X :=
  {x | ({x} : Set X) ∈ Γ}

/-- A relation `S` uniformizes `R` if it is a subrelation and selects exactly
one output for each input at which `R` has an output. -/
def Uniformizes {X : Type*} (S R : Set (X × X)) : Prop :=
  S ⊆ R ∧ ∀ a : X, (∃ b : X, (a,b) ∈ R) → ∃! b : X, (a,b) ∈ S

/-- The basis assertion means that each nonempty Γ-set contains a point
whose singleton is a Γ-set. If it holds, these points are the unique least
point basis. In particular the assertion follows from uniformization in the
binary pointclass, provided that the pointclass admits cylinders and sections. -/
theorem main : ∀ {X : Type*} (Γ : Set (Set X)),
    (IsPointBasis Γ (singletonPoints Γ) ↔
      ∀ A ∈ Γ, A.Nonempty → ∃ x ∈ A, ({x} : Set X) ∈ Γ) ∧
    (∀ D : Set X, IsPointBasis Γ D → singletonPoints Γ ⊆ D) ∧
    ∀ Δ : Set (Set (X × X)),
      (∀ A ∈ Γ, Prod.snd ⁻¹' A ∈ Δ) →
      (∀ R ∈ Δ, ∀ a : X, (fun b : X => (a,b)) ⁻¹' R ∈ Γ) →
      (∀ R ∈ Δ, ∃ S ∈ Δ, Uniformizes S R) →
      IsPointBasis Γ (singletonPoints Γ) := by sorry

end OMA.S_mo_467445
