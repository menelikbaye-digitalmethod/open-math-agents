import OMAStatements.S_mo_456483
import Mathlib

open OMA.S_mo_456483

theorem OMA.solution : type_of% @OMA.S_mo_456483.main := by
  let c : ℝ := Real.sqrt 16893240000
  let v : Fin 7 → ℝ := ![63240, 17591, c, 65641, Real.sqrt 20892537600, 131159, 145609]
  have hd : distances 63240 17591 c = v := by
    ext i; fin_cases i <;> simp [distances, v, c]
    · rw [show (63240 : ℝ) ^ 2 + 17591 ^ 2 = 65641 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · norm_num
    · rw [show (17591 : ℝ) ^ 2 + 16893240000 = 131159 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    · rw [show (63240 : ℝ) ^ 2 + 17591 ^ 2 + 16893240000 = 145609 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨63240, 17591, c, by norm_num, by norm_num, Real.sqrt_pos.2 (by norm_num), ?_, 2, 4, by decide, ?_, ?_⟩
  · rw [hd]; intro i j h
    have hs := congrArg (· ^ 2) h
    fin_cases i <;> fin_cases j <;> simp [v, c] at hs ⊢ <;> norm_num at hs
  · rw [hd]; refine ⟨18786768000, ?_⟩
    simp only [v, c, Matrix.cons_val, ← Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 16893240000)]
    rw [show (16893240000 : ℝ) * 20892537600 = 18786768000 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]; norm_num
  · intro k h2 h4; rw [hd]
    refine ⟨![63240, 17591, 0, 65641, 0, 131159, 145609] k, ?_⟩
    fin_cases k <;> first | contradiction | norm_num [v]
