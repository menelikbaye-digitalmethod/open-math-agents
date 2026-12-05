import OMAReductions.R_Arxiv_2507_17780_tx_graffiti_conjecture_1_R1_H1_R1
theorem OMA.solution : OMA.R_Arxiv_2507_17780_tx_graffiti_conjecture_1_R1_H1_R1.H2 := fun s => by
  induction s using SimpleGraph.residueAux.induct <;>
    simp_all [SimpleGraph.residueAux, SimpleGraph.havelHakimiStep_length_cons] <;> omega
