import Mathlib

/-!
# A subgroup relation detected on cyclic subgroups

Source: https://mathoverflow.net/questions/111508

For subgroups `L` and `H`, the relation in the question holds exactly when each
element outside `L` has an integer power in `H` outside `L`. The proposed construction with restrictions on complementary coordinate sets
can fail, even for a two-element group and a two-coordinate product.
-/

namespace OMA.S_mo_111508

def detects {G : Type} [Group G] (L H : Subgroup G) : Prop :=
  ∀ K : Subgroup G, H ⊓ K ≤ L ⊓ K → K ≤ L

theorem main :
    (∀ (G : Type) [Group G] (L H : Subgroup G),
      detects L H ↔ ∀ x : G, x ∉ L → ∃ z : ℤ, x ^ z ∈ H ∧ x ^ z ∉ L) ∧
    ¬ detects
      (Subgroup.pi ({1} : Set (Fin 2)) (fun _ => (⊥ : Subgroup (Multiplicative (ZMod 2)))))
      (Subgroup.pi ({0} : Set (Fin 2)) (fun _ => (⊥ : Subgroup (Multiplicative (ZMod 2))))) := by
  sorry

end OMA.S_mo_111508
