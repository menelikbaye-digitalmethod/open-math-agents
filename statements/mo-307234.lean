import Mathlib
/-! # A noncompact generalization of Hartogs' theorem
Source: https://mathoverflow.net/questions/307234
We derive a noncompact version from the classical compact Hartogs theorem.
A closed union of compact holes with pairwise disjoint open neighborhoods
is removable if each punctured neighborhood is connected.
-/
namespace OMA.S_mo_307234
theorem main :
  ∀ (n : ℕ), 2 ≤ n →
  (∀ (V L : Set (Fin n → ℂ)), IsOpen V → IsCompact L → L ⊆ V →
    IsConnected (V \ L) → ∀ f : (Fin n → ℂ) → ℂ,
    DifferentiableOn ℂ f (V \ L) → ∃ g, DifferentiableOn ℂ g V ∧ Set.EqOn g f (V \ L)) →
  ∀ (ι : Type) (D : Set (Fin n → ℂ)) (U K : ι → Set (Fin n → ℂ)),
  IsOpen D → (∀ i, IsOpen (U i)) → (∀ i, IsCompact (K i)) →
  (∀ i, K i ⊆ U i) → (∀ i, U i ⊆ D) →
  (∀ i j, i ≠ j → Disjoint (U i) (U j)) →
  IsClosed (⋃ i, K i) → (∀ i, IsConnected (U i \ K i)) →
  ∀ f : (Fin n → ℂ) → ℂ, DifferentiableOn ℂ f (D \ ⋃ i, K i) →
  ∃ g, DifferentiableOn ℂ g D ∧ Set.EqOn g f (D \ ⋃ i, K i) := by sorry
end OMA.S_mo_307234
