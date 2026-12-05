import OMAStatements.S_mo_291370
import Mathlib
open OMA.S_mo_291370

theorem OMA.solution : type_of% @OMA.S_mo_291370.main := by
 classical
 constructor
 · intro X _ e C f g a _ _ _ _ h hex
   letI := Fintype.ofFinite X
   let s := Finset.univ.filter (Other f g a)
   obtain ⟨b,hb⟩ := h
   have hs : s.Nonempty := ⟨b,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hb⟩⟩
   let q := fun i => (f i-f a)/(g a-g i)
   have eqn (i) (hi : Other f g a i) (t) (ht : Meet f g a i t) : q i = t := by
     unfold Meet at ht
     have hn : g a ≠ g i := by
       intro he
       rw [he] at ht
       rcases hi with hf | hg
       · exact hf (by linarith)
       · exact hg he.symm
     apply (div_eq_iff (sub_ne_zero.mpr hn)).2
     linarith only [ht, mul_sub t (g a) (g i), mul_comm t (g a), mul_comm t (g i)]
   obtain ⟨i,hi,hm⟩ := s.exists_min_image (fun i => |C-q i|) hs
   have hh : Other f g a i := (Finset.mem_filter.mp hi).2
   obtain ⟨t,ht⟩ := hex i hh
   refine ⟨i, hh, ?_, ?_⟩
   · change Meet f g a i (q i)
     rwa [eqn i hh t ht]
   · intro j u hj hu
     rw [← eqn j hj u hu]
     exact hm j (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hj⟩)
 · intro e C he
   let k := e+1+(e+1)/|C|
   have hk : e < k := by dsimp [k]; linarith [div_nonneg (show 0 ≤ e+1 by linarith) (abs_nonneg C)]
   have hk0 : 0 ≤ k := by linarith
   have hd (hc : C ≠ 0) : e < |C*k| := by
     rw [abs_mul,abs_of_nonneg hk0]
     have hq := div_mul_cancel₀ (e+1) (abs_ne_zero.mpr hc)
     dsimp [k]
     nlinarith [mul_nonneg (abs_nonneg C) (show 0 ≤ e+1 by linarith)]
   let f : Bool → ℝ := fun b => if b then |C*k|+C*k else |C*k|
   let g : Bool → ℝ := fun b => if b then 0 else k
   refine ⟨f,g,?_,?_,?_,Or.inr ?_,?_⟩
   · intro i; cases i
     · exact ⟨abs_nonneg _,hk0⟩
     · exact ⟨by change 0 ≤ |C*k|+C*k; linarith [neg_abs_le (C*k)],le_rfl⟩
   · have hne : k ≠ 0 := by linarith
     intro i j; cases i <;> cases j <;> simp [f,hne] <;> intro h <;> have hc : C ≠ 0 := by intro hc; simp [hc] at h
     all_goals simpa using hd hc
   · intro i j; cases i <;> cases j <;> simp [g,abs_of_nonneg hk0,hk,abs_neg]
   · simp [g]; linarith
   · simp [Meet,f,g,mul_comm]
