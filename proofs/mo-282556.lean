import OMAStatements.S_mo_282556
import Mathlib
open OMA.S_mo_282556
private abbrev H := Multiplicative (ZMod 2 × ZMod 2)
private abbrev K := Multiplicative (ZMod 2)
private abbrev G := Equiv.Perm (ZMod 2 × ZMod 2)
private def i : H →* G where
  toFun h := Equiv.addLeft h.toAdd
  map_one' := by decide
  map_mul' := by decide
private def j : K →* G where
  toFun k := Equiv.addLeft (0,k.toAdd)
  map_one' := by decide
  map_mul' := by decide
private def a : Char H where
  toFun h := Multiplicative.ofAdd h.toAdd.1
  map_one' := by decide
  map_mul' := by decide
private def s : G := Equiv.prodComm _ _
private def x : H := Multiplicative.ofAdd (1,0)
private def y : H := Multiplicative.ofAdd (0,1)
private theorem bad (c : Char G) : a ≠ c.comp i := by
  intro e
  have h : s * i x = i y * s := by decide
  have f := congrArg c h
  simp only [map_mul] at f
  rw [mul_comm (c s)] at f
  have eq := mul_right_cancel f
  change (c.comp i) x = (c.comp i) y at eq
  rw [← e] at eq
  exact (by decide : a x ≠ a y) eq
private theorem inv (u v : Sum (Char H) (Char K)) (e : Relation.EqvGen (Edge i j) u v) : (u = .inl a ↔ v = .inl a) := by
  induction e with
  | rel u v h =>
    obtain ⟨c,rfl,rfl⟩ := h
    simp [Ne.symm (bad c)]
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ik => exact ih.trans ik

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_282556.main) := by
  intro t
  have e := t G H K i j (by decide) (by decide) a 1 (by decide)
  have h := (inv _ _ e).mp rfl
  cases h
