import OMAStatements.S_mo_488566
import Mathlib
open OMA.S_mo_488566
private noncomputable def G : M := !![-2,0,0; 0,1,0; 0,0,-(1/2)]
private def U : V := ![1,0,0]
private def W : V := ![0,0,1]
private theorem un : U ≠ 0 := by intro h; simpa [U] using congrFun h 0
private theorem wn : W ≠ 0 := by intro h; simpa [W] using congrFun h 2
private theorem ue : G.mulVec U = (-2 : ℂ) • U := by ext i; fin_cases i <;> norm_num [G,U,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
private theorem we : G.mulVec W = (-(1/2) : ℂ) • W := by ext i; fin_cases i <;> norm_num [G,W,Matrix.mulVec,dotProduct,Fin.sum_univ_succ]
private theorem hyp : hyperbolic G := by
  refine ⟨U,W,⟨un,?_, -2,ue⟩,⟨wn,?_,_,we⟩,?_,?_⟩
  · norm_num [U,J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.star_apply]
  · norm_num [W,J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.star_apply]
  · rintro ⟨c,h⟩; simpa [U,W] using congrFun h 0
  · rintro x ⟨hn,hj,a,ha⟩
    have h0 : -2 * x 0 = a * x 0 := by
      simpa [G,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun ha 0
    have h1 : x 1 = a * x 1 := by
      simpa [G,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun ha 1
    have h2 : -(1/2 : ℂ) * x 2 = a * x 2 := by
      simpa [G,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using congrFun ha 2
    by_cases z : x 0 = 0
    · have y : x 1 = 0 := by
        have : (x 1) * star (x 1) = 0 := by
          simpa [J,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Pi.star_apply,z] using hj
        simpa using this
      right; refine ⟨x 2,?_⟩; funext i; fin_cases i <;> simp [W,z,y]
    · have aa : a = -2 := by apply mul_right_cancel₀ z; linear_combination -h0
      rw [aa] at h1 h2
      have y : x 1 = 0 := by linear_combination (1/3 : ℂ) * h1
      have t : x 2 = 0 := by linear_combination (2/3 : ℂ) * h2
      left; refine ⟨x 0,?_⟩; funext i; fin_cases i <;> simp [U,y,t]
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_488566.main) := by
  intro h
  have n : G ≠ 1 := by intro e; norm_num [G] at e; have := congrFun (congrFun e 0) 0; norm_num [G] at this
  have d : G.det = 1 := by norm_num [G,Matrix.det_fin_three,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two]
  have j : G.conjTranspose * J * G = J := by ext i k; fin_cases i <;> fin_cases k <;> norm_num [G,J,Matrix.mul_apply,Fin.sum_univ_succ,Matrix.conjTranspose_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,map_ofNat]
  obtain ⟨r,hr,he⟩ := (h G n d j).mp hyp (-2) ⟨U,un,ue⟩
  have hh := congrArg Complex.re he
  norm_num at hh
  linarith
