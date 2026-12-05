import OMAReductions.R_oeis_a020744_R1

/-!
# Step H1 of reduction `oeis-a020744.R1`

The reduction proves the closed form `tSeq n = 8 + 2 * n` as the lemma
`closedForm`; this step is exactly that lemma.
-/

theorem OMA.solution : OMA.R_oeis_a020744_R1.H1 := OMA.R_oeis_a020744_R1.closedForm
