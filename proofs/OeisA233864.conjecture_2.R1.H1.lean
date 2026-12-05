import OMAReductions.R_OeisA233864_conjecture_2_R1

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

lemma s : σ 1 1 = 1 ∧ σ 1 2 = 3 ∧ σ 1 4 = 7 ∧ σ 1 8 = 15 ∧ σ 1 9 = 13 ∧ σ 1 16 = 31 ∧
    σ 1 18 = 39 ∧ σ 1 32 = 63 ∧ σ 1 36 = 91 ∧ σ 1 49 = 57 ∧ σ 1 64 = 127 ∧ σ 1 72 = 195 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [sigma_one_apply] <;> decide

set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_OeisA233864_conjecture_2_R1.H1 := by
  intro n _ _
  interval_cases n <;> first
    | (use 1; norm_num [s]; done) | (use 2; norm_num [s]; done) | (use 4; norm_num [s]; done)
    | (use 8; norm_num [s]; done) | (use 9; norm_num [s]; done) | (use 18; norm_num [s]; done)
    | (use 16; norm_num [s]; done) | (use 32; norm_num [s]; done) | (use 49; norm_num [s]; done)
    | (use 36; norm_num [s]; done) | (use 72; norm_num [s]; done) | (use 64; norm_num [s])
