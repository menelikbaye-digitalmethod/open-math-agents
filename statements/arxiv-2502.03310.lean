import Mathlib.GroupTheory.Coset.Defs
import Mathlib.Algebra.Group.Subgroup.Map

namespace OMA.S_arxiv_2502_03310

variable {G : Type*} [Group G]

def fixedSubgroup (σ : G →* G) : Subgroup G where
  carrier := {g | σ g = g}
  one_mem' := map_one σ
  mul_mem' := fun {a b} ha hb => by
    change σ (a * b) = a * b
    rw [map_mul, ha, hb]
  inv_mem' := fun {a} ha => by
    change σ a⁻¹ = a⁻¹
    rw [map_inv, ha]

def coboundary (σ : G →* G) (g : G) : G := g⁻¹ * σ g

/-- Wagner, Lemma H.15, on fixed points of involutions on homogeneous spaces. -/
theorem main : ∀ {G : Type*} [Group G] (σ : G →* G) (hσ : Function.Involutive σ) (H : Subgroup G)
    (hH : ∀ g ∈ H, σ g ∈ H),
    ∃ descend : G ⧸ H → G ⧸ H,
      ∃ includeFixed : fixedSubgroup σ ⧸ H.comap (fixedSubgroup σ).subtype → G ⧸ H,
        (∀ g : G, descend (QuotientGroup.mk g) = QuotientGroup.mk (σ g)) ∧
        Function.Involutive descend ∧
        (∀ g : fixedSubgroup σ, includeFixed (QuotientGroup.mk g) =
          QuotientGroup.mk (g : G)) ∧
        Function.Injective includeFixed ∧
        (Set.range includeFixed = {q | descend q = q} ↔
          coboundary σ '' (H : Set G) = (H : Set G) ∩ Set.range (coboundary σ)) := by
  sorry

end OMA.S_arxiv_2502_03310
