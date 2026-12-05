import OMAReductions.R_Erdos5_erdos_5_R1

-- Credit: @uchiha-asha

theorem OMA.solution : OMA.R_Erdos5_erdos_5_R1.H2 := fun x => (Erdos5.mem_limitPointSet_iff x).1
