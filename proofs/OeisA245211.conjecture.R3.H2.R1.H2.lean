import OMAReductions.R_OeisA245211_conjecture_R3_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R3_H2_R1.H2 := by
  intro x y hx hy hc hf
  exact OMA.R_OeisA245211_conjecture_R3.cut_gcd hx hy hc hf
