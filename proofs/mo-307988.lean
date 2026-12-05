import OMAStatements.S_mo_307988
import Mathlib
open OMA.S_mo_307988
private def a : Fin 4 → ℤ := ![0,0,-1,-1]
private def b : Fin 4 → ℤ := ![0,-1,0,-1]
private noncomputable def fs : List Factor := [(0,1,1/2),(2,3,1/2),(1,3,1/2),(1,2,1),(0,2,-1/2),(0,3,-1/4)]
private noncomputable def P : M := !![1,0,0,0;0,0,1,0;0,1,0,0;0,0,0,1]
private noncomputable def L := root 1 2 1 * P
private noncomputable def R := P * (1 + Matrix.single 0 1 1 + Matrix.single 2 3 1 : M)
set_option maxHeartbeats 0 in
private lemma factors : K L ∧ K R ∧ (fs.map mat).prod * tor b = L * tor a * R := by
  let Li := P * root 1 2 (-1)
  let Ri := (1 - Matrix.single 0 1 1 - Matrix.single 2 3 1 : M) * P
  have e01 : (0 : Fin 4) ≠ 1 := by decide
  have e02 : (0 : Fin 4) ≠ 2 := by decide
  have e03 : (0 : Fin 4) ≠ 3 := by decide
  have e12 : (1 : Fin 4) ≠ 2 := by decide
  have e13 : (1 : Fin 4) ≠ 3 := by decide
  have e23 : (2 : Fin 4) ≠ 3 := by decide
  have hp : P = Matrix.of (fun i j => if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 3) then 1 else 0) := by ext i j; fin_cases i <;> fin_cases j <;> rfl
  have ha : a = (fun i => if i = 0 ∨ i = 1 then 0 else -1) := by funext i; fin_cases i <;> rfl
  have hb : b = (fun i => if i = 0 ∨ i = 2 then 0 else -1) := by funext i; fin_cases i <;> rfl
  refine ⟨⟨?_, Li, ?_, ?_, ?_⟩, ⟨?_, Ri, ?_, ?_, ?_⟩, ?_⟩ <;> (first | intro i j | ext i j) <;> fin_cases i <;> fin_cases j <;> simp only [L,R,Li,Ri,root,fs,mat,tor,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,Matrix.mul_apply,Fin.sum_univ_four,Matrix.single_apply,Matrix.one_apply,Matrix.diagonal_apply,Matrix.add_apply,Matrix.sub_apply,hp,Matrix.of_apply,ha,hb,Prod.fst,Prod.snd] <;> norm_num [Fin.ext_iff, Fin.val_ofNat] <;> norm_num [Fin.ext_iff, Fin.val_ofNat]  
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_307988.main) := by
  intro h
  have ha : Antitone a := by intro i j; fin_cases i <;> fin_cases j <;> decide
  have hf : ∀ f ∈ fs, f.1 < f.2.1 ∧ f.2.2 ≠ 0 := by
    intro f hf
    simp [fs] at hf
    rcases hf with h|h|h|h|h|h <;> subst f <;> constructor <;> first | decide | norm_num
  have hn : (fs.map (fun f => (f.1,f.2.1))).Nodup := by decide
  have H := h a b fs ha hf hn ⟨L,R,factors⟩ (0,3,-1/4) (by simp [fs])
  change ‖(-1 : F) / 4‖ ≤ (2 : ℝ) ^ ((0 : ℤ) - (-1)) at H
  rw [norm_div, show (4 : F) = 2^2 by norm_num, norm_pow, show ‖(2 : F)‖ = (2 : ℝ)⁻¹ from Padic.norm_p (p := 2)] at H
  norm_num at H
