import OMAReductions.R_Mathoverflow75792_complexity_two_pow_R1
-- Credit: @uchiha-asha

theorem OMA.solution : OMA.R_Mathoverflow75792_complexity_two_pow_R1.H1 := fun n hn => Mathoverflow75792.Reachable.pow 2 n (by norm_num) hn
