import OMAStatements.S_mo_509992
import Mathlib

open OMA.S_mo_509992

private def p : ZMod 4 →+ ZMod 2 := (ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)).toAddMonoidHom

private def i : ZMod 2 →+ ZMod 4 where
  toFun := fun x => if x = 0 then 0 else 2
  map_zero' := by decide
  map_add' := by decide

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_509992.main) := by
  intro h
  have hi : Function.Injective i := by decide
  have hp : Function.Surjective p := by decide
  have h₁ : ExactAt i (i.comp p) := by unfold ExactAt; decide
  have h₂ : ExactAt (i.comp p) p := by unfold ExactAt; decide
  have h₃ : ExactAt i p := by unfold ExactAt; decide
  obtain ⟨s, hs⟩ := h (ZMod 2) (ZMod 4) (ZMod 4) (ZMod 2) (ZMod 4) i (i.comp p) p i p hi h₁ h₂ hp hi h₃ hp ⟨AddMonoidHom.id _, rfl⟩ ⟨AddMonoidHom.id _, rfl⟩
  have e : p (s 1) = 1 := DFunLike.congr_fun hs 1
  have f : s 1 + s 1 = 0 := by rw [← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
  have bad : ∀ x : ZMod 4, p x = 1 → x + x ≠ 0 := by decide
  exact bad _ e f
