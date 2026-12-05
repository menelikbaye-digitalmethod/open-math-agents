import Mathlib

namespace OMA.S_mo_357665

def IsManifoldModeledOn (H M : Type*) [TopologicalSpace H] [TopologicalSpace M] : Prop :=
  ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ H)

universe u

theorem main :
    ∀ (H : Type u) [TopologicalSpace H] [Nonempty H]
      (κ : Cardinal.{u}),
      (∃ D : Set H, Dense D ∧ Cardinal.mk D = κ) →
      ∀ (ι : Type u) [TopologicalSpace ι] [DiscreteTopology ι],
      κ < Cardinal.mk ι →
      IsManifoldModeledOn H (ι × H) ∧
        ¬ ∃ U : Set H, IsOpen U ∧ Nonempty ((ι × H) ≃ₜ U) := by
  sorry

end OMA.S_mo_357665
