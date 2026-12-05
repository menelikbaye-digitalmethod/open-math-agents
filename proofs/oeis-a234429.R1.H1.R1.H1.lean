import OMAReductions.R_oeis_a234429_R1_H1_R1
import Mathlib

open OMA.S_oeis_a234429

theorem OMA.solution : OMA.R_oeis_a234429_R1_H1_R1.H1 := by
  intro m h0 h1 hN
  interval_cases m <;> (first
    | omega
    | exact ⟨19, by norm_num, by decide +kernel⟩
    | exact ⟨17, by norm_num, by decide +kernel⟩
    | exact ⟨163, by norm_num, by decide +kernel⟩
    | exact ⟨433, by norm_num, by decide +kernel⟩
    | exact ⟨883, by norm_num, by decide +kernel⟩
    | exact ⟨5167, by norm_num, by decide +kernel⟩
    | exact ⟨17317, by norm_num, by decide +kernel⟩
    | exact ⟨59833, by norm_num, by decide +kernel⟩
    | exact ⟨141067, by norm_num, by decide +kernel⟩
    | exact ⟨882433, by norm_num, by decide +kernel⟩
    | exact ⟨3143087, by norm_num, by decide +kernel⟩
    | exact ⟨12957083, by norm_num, by decide +kernel⟩
)
