import OMAStatements.S_mo_15229
import Mathlib
open OMA.S_mo_15229
private def shear (a : ℚ) : Equiv.Perm (ℚ × ℚ) where
  toFun z := (z.1 + a*z.2,z.2)
  invFun z := (z.1 - a*z.2,z.2)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
private def shift (a : ℚ) : Equiv.Perm (ℚ × ℚ) where
  toFun z := (z.1,z.2 + a)
  invFun z := (z.1,z.2 - a)
  left_inv z := by ext <;> simp
  right_inv z := by ext <;> simp
private def u : QG →* Equiv.Perm (ℚ × ℚ) where
  toFun a := shear a.toAdd
  map_one' := by ext z <;> simp [shear]
  map_mul' a b := by ext z <;> simp [shear, add_mul] <;> ring
private def v : QG →* Equiv.Perm (ℚ × ℚ) where
  toFun a := shift a.toAdd
  map_one' := by ext z <;> simp [shift]
  map_mul' a b := by ext z <;> simp [shift] <;> ring

theorem OMA.solution : type_of% @OMA.S_mo_15229.main := by
  intro B _ i j h p hi hj hp
  obtain ⟨f,hu,hv⟩ := h _ u v
  let a := Multiplicative.ofAdd (1:ℚ)
  have e : i a * j a = j a * i a := hp (by simp [hi,hj])
  have e1 := DFunLike.congr_fun hu a
  have e2 := DFunLike.congr_fun hv a
  change f (i a) = u a at e1
  change f (j a) = v a at e2
  have he := congrArg f e
  rw [map_mul,map_mul,e1,e2] at he
  have bad := DFunLike.congr_fun he ((0,0) : ℚ × ℚ)
  norm_num [u,v,shear,shift,a] at bad
