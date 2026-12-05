import OMAStatements.S_mo_342733
import Mathlib
open OMA.S_mo_342733
theorem OMA.solution : type_of% @OMA.S_mo_342733.main := by
  intro n a b c hab _
  have h : a ≠ b := by intro e; subst b; omega
  constructor
  · have h₁ : ((false,a) : Label n) ≠ (c,b) := by intro e; exact h (congrArg Prod.snd e)
    have h₂ : ((true,a) : Label n) ≠ (!c,b) := by intro e; exact h (congrArg Prod.snd e)
    simp [rep, Matrix.det_permutation, perm, Equiv.Perm.sign_swap h₁, Equiv.Perm.sign_swap h₂]
  constructor
  · rintro ⟨d,i⟩
    by_cases ha : i = a <;> by_cases hb : i = b <;> cases c <;> cases d <;> simp_all [perm, opp, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Ne.symm h]
  · intros t x
    obtain ⟨d,i⟩ := x
    by_cases ha : i = a <;> by_cases hb : i = b <;> cases c <;> cases d <;> simp_all [perm, val, reflect, Equiv.Perm.mul_apply, Equiv.swap_apply_def, Ne.symm h]
