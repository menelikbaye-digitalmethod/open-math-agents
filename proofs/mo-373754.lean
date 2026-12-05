import OMAStatements.S_mo_373754
import Mathlib
open OMA.S_mo_373754
private noncomputable def shear (t : ℝ) : E →ₗ[ℝ] E where
 toFun x := ![x 0 + t/2*x 2, x 1, Real.sqrt (1-(t/2)^2)*x 2]
 map_add' x y := by ext i; fin_cases i <;> dsimp <;> ring
 map_smul' r x := by ext i; fin_cases i <;> dsimp <;> ring
private lemma s0 (t : ℝ) (x : E) : shear t x 0 = x 0+t/2*x 2 := rfl
private lemma s1 (t : ℝ) (x : E) : shear t x 1 = x 1 := rfl
private lemma s2 (t : ℝ) (x : E) : shear t x 2 = Real.sqrt (1-(t/2)^2)*x 2 := rfl
private lemma p0 (i : Fin 3) (b : Bool) : p (i,b) 0 = if i=1 then 1 else 0 := rfl
private lemma p1 (i : Fin 3) (b : Bool) : p (i,b) 1 = if i=2 then 1 else 0 := rfl
private lemma p2 (i : Fin 3) (b : Bool) : p (i,b) 2 = if b then 1 else 0 := rfl
private lemma posi {t : ℝ} (h : t ∈ Set.Icc 0 1) : 0 < 1-(t/2)^2 := by
 have := h.1
 have := h.2
 nlinarith [mul_nonneg (show 0 ≤ 1-t by linarith) (show 0 ≤ 1+t by linarith)]
private lemma bound (a b : V) : ds (p a) (p b) ≤ 3 := by
 rcases a with ⟨i,k⟩; rcases b with ⟨j,l⟩
 simp only [ds,p0,p1,p2]; split_ifs <;> norm_num
theorem OMA.solution : type_of% @OMA.S_mo_373754.main := by
 refine ⟨shear, ?_, ?_, ?_, ?_, ?_⟩
 · intro x; apply Continuous.continuousOn; apply continuous_pi; intro i; fin_cases i
   · change Continuous (fun t : ℝ => x 0 + t/2*x 2); fun_prop
   · exact continuous_const
   · change Continuous (fun t : ℝ => Real.sqrt (1-(t/2)^2)*x 2); fun_prop
 · intro x; ext i; fin_cases i
   · change x 0 + (0:ℝ)/2*x 2 = x 0; norm_num
   · rfl
   · change Real.sqrt (1-((0:ℝ)/2)^2)*x 2 = x 2; norm_num
 · intro t ht
   have hn := (Real.sqrt_pos.2 (posi ht)).ne'
   constructor
   · intro x y h
     have hz : x 2 = y 2 := mul_left_cancel₀ hn (congrFun h 2)
     ext i; fin_cases i
     · change x 0 = y 0; have he := congrFun h 0; simpa only [s0,hz,add_left_inj] using he
     · exact congrFun h 1
     · exact hz
   · intro y
     refine ⟨![y 0-t/2*(y 2/Real.sqrt (1-(t/2)^2)),y 1,y 2/Real.sqrt (1-(t/2)^2)], ?_⟩
     ext i; fin_cases i
     · exact sub_add_cancel (y 0) (t/2*(y 2/Real.sqrt (1-(t/2)^2)))
     · rfl
     · exact mul_div_cancel₀ (y 2) hn
 · intro t ht ⟨i,b⟩ ⟨j,c⟩ h
   have hs := Real.sq_sqrt (posi ht).le
   rcases h with h|h
   · change i = j at h; subst j
     cases b <;> cases c <;> simp [ds,s0,s1,s2,p0,p1,p2] <;> nlinarith
   · change b = c at h; subst c; cases b <;> simp [ds,s0,s1,s2,p0,p1,p2] <;> ring
 · refine ⟨(2,false),(1,true),fun a b => lt_of_le_of_lt (bound a b) ?_⟩
   simp only [ds,s0,s1,s2,p0,p1,p2]; norm_num [show (2:Fin 3) ≠ 1 by decide, show (1:Fin 3) ≠ 2 by decide] <;> nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
