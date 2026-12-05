import OMAStatements.S_mo_136258
import Mathlib
open OMA.S_mo_136258
private theorem tailExact (A B : Type) [AddCommGroup A] [AddCommGroup B] : Exact (AddMonoidHom.id A) (0 : A →+ PUnit) ∧ Exact (0 : A →+ PUnit) (0 : PUnit →+ B) ∧ Exact (0 : PUnit →+ B) (AddMonoidHom.id B) := by
  refine ⟨?_,?_,?_⟩
  · unfold Exact; ext; simp
  · exact Subsingleton.elim _ _
  · unfold Exact; ext; simp

theorem OMA.solution : type_of% @OMA.S_mo_136258.main := by
  intro D E _ _ i j k h
  let I : ∀ s t, Dx D (OMA.S_mo_136258.next s) t →+ Dx D s t := fun s t => by
    cases s with
    | ofNat n => exact i n t
    | negSucc n => cases n <;> exact AddMonoidHom.id _
  let J : ∀ s t, Dx D s t →+ Ex E s t := fun s t => by
    cases s with
    | ofNat n => exact j n t
    | negSucc n => exact 0
  let K : ∀ s t, Ex E s t →+ Dx D (OMA.S_mo_136258.next s) (t-1) := fun s t => by
    cases s with
    | ofNat n => exact k n t
    | negSucc n => exact 0
  refine ⟨I,J,K,fun _ _ => ⟨rfl,rfl,rfl⟩,fun _ => rfl,fun _ _ => rfl, ?_⟩
  intro s t; cases s with
  | ofNat n => exact h n t
  | negSucc n => cases n <;> exact tailExact (D 0 t) (D 0 (t-1))
