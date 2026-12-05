import OMAStatements.S_mo_433742
import Mathlib
open Matrix OMA.S_mo_433742

theorem OMA.solution : type_of% @OMA.S_mo_433742.main := by
 intro R _
 refine ⟨?_, ?_, ?_⟩
 · intro fix x y
   constructor
   · rintro ⟨g, ⟨hu,h,_⟩,rfl,rfl⟩
     have e : g.det = (g 0 0 + g 0 1) * (g 1 1 - g 0 1) := by
       rw [Matrix.det_fin_two]
       linear_combination (g 0 1) * h
     rw [e] at hu
     exact (IsUnit.mul_iff.mp hu).2
   · intro h
     refine ⟨!![1-x,x;1-y,y], ⟨?_, by simp, by simp⟩, rfl,rfl⟩
     simpa [Matrix.det_fin_two, sub_mul, mul_sub, mul_comm x y] using h
 · intro _ fix
   refine ⟨!![1,0;2,-1], ⟨?_, by norm_num, by simp⟩, rfl, ?_⟩
   · simp [Matrix.det_fin_two]
   · rintro ⟨l,n,⟨_,hl,_⟩,⟨ha,hb⟩,_,⟨hn₀,hn₁,_⟩,he⟩
     simp [ha,hb] at hl
     have h₀ := congrArg (fun m : Mat R => m 0 0) he
     have h₁ := congrArg (fun m : Mat R => m 1 1) he
     simp [Matrix.mul_apply, Fin.sum_univ_two,ha,hn₀,hl] at h₀
     simp [Matrix.mul_apply, Fin.sum_univ_two,hb,hn₁,← h₀] at h₁
     norm_num at h₁
 · intro S L N h g hg ⟨l,hl,n,hn,he⟩
   have hs := h g hg l hl n hn he
   refine ⟨l,⟨hs,hl⟩,n,⟨?_,hn⟩,he⟩
   simpa [he] using S.mul_mem (S.inv_mem hs) hg
