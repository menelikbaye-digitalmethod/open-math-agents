import OMAStatements.S_mo_105026
import Mathlib

open OMA.S_mo_105026

private inductive T : Type | z | o | a | b deriving DecidableEq

private instance : Fintype T := ⟨{.z, .o, .a, .b}, fun x => by cases x <;> simp⟩
private instance : Zero T := ⟨.z⟩
private instance : One T := ⟨.o⟩
private instance : Add T := ⟨fun x y => if x = .o ∨ y = .o then .o else if x = .z then y else if y = .z then x else if x = .a ∨ y = .a then .a else .b⟩
private instance : Mul T := ⟨fun x y => if x = .o then y else if y = .o then x else .z⟩

private instance : CommSemiring T where
  add_assoc := by decide
  zero_add := by decide
  add_zero := by decide
  add_comm := by decide
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  zero_mul := by decide
  mul_zero := by decide
  left_distrib := by decide
  right_distrib := by decide
  mul_comm := by decide
  nsmul := nsmulRec
  npow := npowRec

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_105026.main) := by
  intro h
  have : Nontrivial T := ⟨⟨.z, .o, by decide⟩⟩
  let I : Ideal T :=
    { carrier := {x | x = .z ∨ x = .a}
      zero_mem' := .inl rfl
      add_mem' := by rintro _ _ (rfl | rfl) (rfl | rfl) <;> decide
      smul_mem' := by rintro (_ | _ | _ | _) _ (rfl | rfl) <;> decide }
  have hp (P : Ideal T) (hP : P.IsPrime) : IsSubtractive P := fun x y hxy _ => by
    have ho : T.o ∉ P := fun h1 => hP.ne_top ((Ideal.eq_top_iff_one P).2 h1)
    cases y with
    | z => exact P.zero_mem
    | o => cases x <;> exact (ho hxy).elim
    | a => exact (hP.mem_or_mem (show T.a * .a ∈ P from P.zero_mem)).elim id id
    | b => exact (hP.mem_or_mem (show T.b * .b ∈ P from P.zero_mem)).elim id id
  rcases h T hp I .a .b (.inr rfl) (.inr rfl) with h1 | h1 <;> exact absurd h1 (by decide)
