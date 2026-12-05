import Mathlib

namespace OMA.S_mo_212907

open Function

/-- The restricted wreath product consists of the elements with finitely
supported base coordinate in the regular wreath product. -/
def restrictedWreath (G : Type) [Group G] : Subgroup (G ≀ᵣ Multiplicative ℤ) where
  carrier := {a | HasFiniteMulSupport a.left}
  one_mem' := hasFiniteMulSupport_fun_one
  mul_mem' {a b} ha hb := by
    change HasFiniteMulSupport a.left at ha
    change HasFiniteMulSupport b.left at hb
    change HasFiniteMulSupport (a * b).left
    rw [RegularWreathProduct.mul_left]
    refine ha.mul ?_
    change (mulSupport (b.left ∘ Equiv.mulLeft a.right⁻¹)).Finite
    rw [mulSupport_comp_eq_preimage]
    exact hb.preimage_embedding (Equiv.mulLeft a.right⁻¹).toEmbedding
  inv_mem' {a} ha := by
    change HasFiniteMulSupport a.left at ha
    change HasFiniteMulSupport a⁻¹.left
    rw [RegularWreathProduct.inv_left]
    change (mulSupport (a.left⁻¹ ∘ Equiv.mulLeft a.right)).Finite
    rw [mulSupport_comp_eq_preimage]
    exact ha.inv.preimage_embedding (Equiv.mulLeft a.right).toEmbedding

/-- The Følner condition for amenability of a discrete group. -/
def IsAmenable (G : Type) [Group G] : Prop := by
  classical
  exact ∀ (E : Finset G) (ε : ℝ), 0 < ε →
    ∃ F : Finset G, F.Nonempty ∧ ∀ g ∈ E,
      let gF := F.image (fun x => g * x)
      (((gF \ F) ∪ (F \ gF)).card : ℝ) ≤ ε * (F.card : ℝ)

/-- MathOverflow 212907. Does some finitely generated amenable group
contain its restricted wreath product with the integers? -/
theorem main :
    ∃ (G : Type) (_ : Group G), Group.FG G ∧ IsAmenable G ∧
      ∃ f : restrictedWreath G →* G, Injective f := by
  sorry

end OMA.S_mo_212907
