import Mathlib
/-! # Bracket map on image of Johnson homomorphisms
https://mathoverflow.net/questions/488767

Abstract Johnson filtration formulation: each image is identified by the first isomorphism theorem with the image of its level modulo the next level. -/
namespace OMA.S_mo_488767
universe u
structure Filtration (G : Type u) [Group G] where
  F : ℕ → Subgroup G
  normal : ∀ i, (F i).Normal
  descending : Antitone F
  estimate : ∀ i j, 2 ≤ i → 2 ≤ j → ∀ x ∈ F i, ∀ y ∈ F j, x*y*x⁻¹*y⁻¹ ∈ F (i+j-1)
instance {G} [Group G] (D : Filtration G) (i : ℕ) : (D.F i).Normal := D.normal i
def image {G} [Group G] (D : Filtration G) (i : ℕ) := (D.F i).map (QuotientGroup.mk' (D.F (i+1)))
def tau {G} [Group G] (D : Filtration G) (i : ℕ) (x : D.F i) : image D i := ⟨QuotientGroup.mk' _ x.val, ⟨x.val,x.property,rfl⟩⟩
theorem main : ∀ {G : Type u} [Group G] (D : Filtration G) (k l : ℕ) (hk : 2 ≤ k) (hl : 2 ≤ l),
  ∃! B : image D k → image D l → image D (k+l-1), ∀ (x : D.F k) (y : D.F l),
    B (tau D k x) (tau D l y) = tau D _ ⟨x.val*y.val*x.val⁻¹*y.val⁻¹,D.estimate k l hk hl _ x.property _ y.property⟩ := by sorry
end OMA.S_mo_488767
