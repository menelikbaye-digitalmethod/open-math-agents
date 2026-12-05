import OMAStatements.S_mo_84949
import Mathlib
open Matrix
noncomputable section
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev A : Matrix (Fin 3) (Fin 3) ℤ_[3] := !![3,1,1;0,1,1;0,0,3]
private abbrev B : Matrix (Fin 3) (Fin 3) ℤ_[3] := !![3,1,-1;0,1,1;0,0,3]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_84949.main) := by
  intro h
  have at' : A.BlockTriangular id := by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [A] at *
  have bt' : B.BlockTriangular id := by intro i j hij; fin_cases i <;> fin_cases j <;> norm_num [B] at *
  have ha : A.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [A, Matrix.cons_val]
  have hb : B.det ≠ 0 := by rw [Matrix.det_fin_three]; simp [B, Matrix.cons_val]
  obtain ⟨U,V,e⟩ := h 3 3 (by decide) A B ha hb at' bt' (by intro i j; fin_cases i <;> fin_cases j <;> simp [A,B])
  let f := (PadicInt.toZMod (p := 3))
  have f3 : f 3 = 0 := (map_natCast f (3 : ℕ)).trans (ZMod.natCast_self 3)
  have eqn := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℤ_[3] => M.map f) e
  simp only [Matrix.map_mul] at eqn
  let C : Matrix (Fin 3) (Fin 1) (ZMod 3) := !![1;1;0]
  let D : Matrix (Fin 1) (Fin 3) (ZMod 3) := !![0,1,1]
  have fac : A.map f = C * D := by ext i j; fin_cases i <;> fin_cases j <;> norm_num [A,C,D,f3,Matrix.mul_apply]
  rw [fac, ← Matrix.mul_assoc (U.val.map f) C, Matrix.mul_assoc] at eqn
  let X := U.val.map f * C
  let Y := D * V.val.map f
  change B.map f = X * Y at eqn
  have entry (i j : Fin 3) : f (B i j) = X i 0 * Y 0 j := by simpa [Matrix.mul_apply] using congrFun (congrFun eqn i) j
  have z : f (B 0 1) * f (B 1 2) = f (B 0 2) * f (B 1 1) := by simp only [entry]; ring
  change f 1 * f 1 = f (-1) * f 1 at z
  simp only [map_neg,map_one,mul_one] at z
  exact (by decide : (1 : ZMod 3) ≠ -1) z
