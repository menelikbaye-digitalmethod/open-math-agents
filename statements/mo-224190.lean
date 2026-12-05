import Mathlib

namespace OMA.S_mo_224190

abbrev genA : FreeGroup Bool := FreeGroup.of false
abbrev genB : FreeGroup Bool := FreeGroup.of true

def braidRels : Set (FreeGroup Bool) := {genA ^ 2 * (genB ^ 3)⁻¹}
def modRels : Set (FreeGroup Bool) := {genA ^ 2, genB ^ 3}

abbrev Braid3 := PresentedGroup braidRels
abbrev Modular := PresentedGroup modRels

abbrev a : Braid3 := PresentedGroup.of false
abbrev b : Braid3 := PresentedGroup.of true
abbrev s : Modular := PresentedGroup.of false
abbrev t : Modular := PresentedGroup.of true

def project : Braid3 →* Modular :=
  PresentedGroup.toGroup (f := fun k : Bool => if k then t else s) (by
    intro r hr
    have er : r = genA ^ 2 * (genB ^ 3)⁻¹ := Set.mem_singleton_iff.mp hr
    subst r
    have hA : s ^ 2 = 1 := by
      change (PresentedGroup.mk modRels genA) ^ 2 = 1
      rw [← map_pow (PresentedGroup.mk modRels) genA 2]
      exact PresentedGroup.one_of_mem (by simp [modRels])
    have hB : t ^ 3 = 1 := by
      change (PresentedGroup.mk modRels genB) ^ 3 = 1
      rw [← map_pow (PresentedGroup.mk modRels) genB 3]
      exact PresentedGroup.one_of_mem (by simp [modRels])
    simp [hA, hB])

def Lift {E : Type*} [Group E] (q : E →* Modular) :=
  { f : Braid3 →* E // q.comp f = project }

def CentralKernel {E : Type*} [Group E] (q : E →* Modular) : Prop :=
  ∀ z, q z = 1 → ∀ x, Commute z x

theorem main :
    Function.Surjective project ∧ CentralKernel project ∧
    ∀ (E : Type) [Group E] (q : E →* Modular),
      Function.Surjective q → CentralKernel q →
      (∃ f : Lift q,
        (∀ g : Lift q, ∃! c : E,
          q c = 1 ∧ g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b) ∧
        (∀ c : E, q c = 1 → ∃ g : Lift q,
          g.val a = c ^ 3 * f.val a ∧ g.val b = c ^ 2 * f.val b)) := by
  sorry

end OMA.S_mo_224190