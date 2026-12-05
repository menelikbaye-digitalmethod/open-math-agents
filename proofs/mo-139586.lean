import OMAStatements.S_mo_139586
import Mathlib

open OMA.S_mo_139586

theorem OMA.solution : type_of% @OMA.S_mo_139586.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a b c d h
    constructor
    · rintro ⟨hf, h1, h2, h3, h4⟩
      have ht : a*b*c = 0 := by
        unfold F at hf
        linear_combination hf - d*h4
      by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> by_cases hc : c = 0 <;> by_cases hd : d = 0 <;> simp_all
    · rintro (⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩) <;> simp [singular, F]
  · intro x y z
    unfold F f
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro x
    constructor
    · intro h
      have hh : 3 + 3*x/(3-x) ≠ 0 := by
        intro e
        field_simp [h] at e
        have he : (9:ℂ) = 0 := by linear_combination e
        norm_num at he
      unfold S T
      field_simp [h, hh] <;> ring
    · intro h
      have hh : 3 - 3*x/(3+x) ≠ 0 := by
        intro e
        field_simp [h] at e
        have he : (9:ℂ) = 0 := by linear_combination e
        norm_num at he
      unfold S T
      field_simp [h, hh] <;> ring
  · intro x y z hx hy hz
    unfold f T
    field_simp [hx,hy,hz] <;> ring
  · refine ⟨!![1, Complex.I, Complex.I; 1, -Complex.I, Complex.I; 0, 0, -Complex.I], ?_, ?_⟩
    · rw [Matrix.det_fin_three]
      change (1:ℂ) * (-Complex.I) * (-Complex.I) - 1*Complex.I*0 - Complex.I*1*(-Complex.I) + Complex.I*Complex.I*0 + Complex.I*1*0 - Complex.I*(-Complex.I)*0 ≠ 0
      norm_num [Complex.I_mul_I]
    · intro u
      simp [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
      ring_nf
      simp [Complex.I_sq]
