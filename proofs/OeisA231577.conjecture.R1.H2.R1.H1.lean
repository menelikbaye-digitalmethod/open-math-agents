import OMAReductions.R_OeisA231577_conjecture_R1_H2_R1

theorem OMA.solution : OMA.R_OeisA231577_conjecture_R1_H2_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 20001 24 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 20002 17 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 20003 6 (by norm_num) (by norm_num) (by norm_num)
  · exact OMA.R_OeisA231577_conjecture_R1.pos_of 20004 3 (by norm_num) (by norm_num) (by norm_num)
