import Mathlib

/-! # Tate modules of Jacobian varieties isomorphic over Qbar but not over a number field K
https://mathoverflow.net/questions/334881

After transport by the geometric isomorphism, take A to be the group of linear automorphisms of the first Tate module, G the absolute Galois group, and H the subgroup of a finite Galois field of definition. The discrepancy is a cocycle on the finite quotient with values centralizing the restricted action. Equivalence is exactly triviality of its cohomology class. -/
namespace OMA.S_mo_334881

def discrepancy {G A : Type*} [Group G] [Group A] (r s : G →* A) (g : G) := s g * (r g)⁻¹

theorem main : ∀ {G A : Type*} [Group G] [Group A] (H : Subgroup G) [H.Normal] [H.FiniteIndex] (r s : G →* A), (∀ h ∈ H, r h = s h) →
  (∀ g h, h ∈ H → discrepancy r s (g*h) = discrepancy r s g) ∧
  (∀ g h, h ∈ H → Commute (discrepancy r s g) (r h)) ∧
  (∀ g k, discrepancy r s (g*k) = discrepancy r s g * (r g * discrepancy r s k * (r g)⁻¹)) ∧
  ((∃ a : A, ∀ g, s g = a * r g * a⁻¹) ↔ ∃ a : A, (∀ h ∈ H, Commute a (r h)) ∧ ∀ g, discrepancy r s g = a * r g * a⁻¹ * (r g)⁻¹) := by sorry
end OMA.S_mo_334881
