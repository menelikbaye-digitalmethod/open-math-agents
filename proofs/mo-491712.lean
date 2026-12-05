import OMAStatements.S_mo_491712
import Mathlib
open OMA.S_mo_491712

private lemma vanish {a b : ℝ} (h : a*a+b*b=0) : a=0 ∧ b=0 := by
  have ha : a*a=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
  have hb : b*b=0 := by nlinarith [sq_nonneg a,sq_nonneg b]
  simpa using And.intro ha hb

theorem OMA.solution : type_of% @OMA.S_mo_491712.main := by
  classical
  refine ⟨by ext <;> norm_num [gen], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨x,y⟩
    refine ⟨(x+y)/2,(x-y)/2, ?_⟩
    ext <;> simp [gen] <;> ring
  · rintro ⟨x,y⟩ h
    have hx := congrArg Prod.fst h
    have hy := congrArg Prod.snd h
    simp_all
  · ext i j; fin_cases i <;> fin_cases j <;> rfl
  · norm_num [gram, Matrix.det_fin_two]
  · simp [action, gen]
  · intro X a
    simp [action]
  · rintro ⟨f,h⟩
    let X : M := !![1,0;0,0]
    let Y : M := !![0,0;0,1]
    have hadj : Y.transpose * gram = gram * X := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Y,gram, Matrix.mul_apply,Fin.sum_univ_two]
    have hz : Y * X = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [X,Y,Matrix.mul_apply,Fin.sum_univ_two]
    have hh := congrArg f hz
    rw [map_mul, map_zero, h X Y hadj] at hh
    have he : f X = 0 := by
      ext i j
      have hj := congrFun (congrFun hh j) j
      simp [Matrix.mul_apply,Fin.sum_univ_two] at hj
      fin_cases i
      · exact (vanish hj).1
      · exact (vanish hj).2
    have hx : X = 0 := f.injective (he.trans (map_zero f).symm)
    have hx00 := congrFun (congrFun hx 0) 0
    norm_num [X] at hx00
