import OMAStatements.S_mo_68787
import Mathlib
open OMA.S_mo_68787
 theorem OMA.solution : type_of% @OMA.S_mo_68787.main := by
  intro X _ K _ g V _ _ F hf
  let C : Lattice g V := { sec := fun _ => ⊤, full := by simp, change := by
                             intro U W _
                             apply le_antisymm _ le_top
                             intro v _
                             apply AddSubgroup.subset_closure
                             exact ⟨1, v, trivial, by simp⟩ }
  obtain ⟨h, hh, he⟩ := hf F C LinearMap.id LinearMap.id Function.injective_id (by intro U v _; trivial) (by intro U v hv; exact hv)
  have hid : h = LinearMap.id := by simpa using he
  subst h
  obtain ⟨⟨I,b⟩⟩ := Module.Free.exists_basis K V
  refine ⟨I,b.repr,?_⟩
  intro U
  apply Set.eq_univ_of_forall
  intro x
  exact ⟨b.repr.symm x, hh U _ (by trivial), b.repr.apply_symm_apply x⟩
