import Mathlib

namespace OMA.S_mo_56416

def inclusionOrder {X : Type*} (F : Set (Set X)) (L : Lattice F) : Prop :=
  ∀ a b : F, L.le a b ↔ a.val ⊆ b.val

def primeSeparation (α : Type*) [Lattice α] : Prop :=
  ∀ a b : α, ¬ a ≤ b → ∃ J : Order.Ideal α, J.IsPrime ∧ b ∈ J ∧ a ∉ J

theorem main : ∀ {X : Type*} (F : Set (Set X)),
    (∀ A ∈ F, ∀ B ∈ F, A ∩ B ∈ F) →
    ((∃ D : DistribLattice F, inclusionOrder F D.toLattice) ↔
     ∃ L : Lattice F, inclusionOrder F L ∧ @primeSeparation F L) := by
  sorry

end OMA.S_mo_56416
