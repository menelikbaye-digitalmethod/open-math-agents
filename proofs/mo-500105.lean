import OMAStatements.S_mo_500105
import Mathlib

open CategoryTheory MonoidalCategory

private abbrev K : Type ⥤ Type := (Functor.const (Type)).obj Bool

private instance : K.LaxMonoidal where
  ε := ↾(fun _ => true)
  μ := fun _ _ => ↾(fun p : Bool × Bool => p.1 && p.2)
  μ_natural_left := by intros; rfl
  μ_natural_right := by intros; rfl
  associativity := by
    intro X Y Z
    ext p
    change ((p.1.1 && p.1.2) && p.2) = (p.1.1 && (p.1.2 && p.2))
    exact Bool.and_assoc _ _ _
  left_unitality := by
    intro X
    ext p
    change p.2 = (true && p.2)
    simp
  right_unitality := by
    intro X
    ext p
    change p.1 = (p.1 && true)
    simp

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500105.main) := by
  intro h
  obtain ⟨A, ha⟩ := h K
  obtain ⟨u⟩ := ha Bool
  have e : (true : Bool) = false := (u.uniq true).trans (u.uniq false).symm
  contradiction
