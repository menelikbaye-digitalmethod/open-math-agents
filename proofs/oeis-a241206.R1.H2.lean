import OMAReductions.R_oeis_a241206_R1
/-! Re-verified against main: the parent reduction oeis-a241206.R1 is merged now, so this proof's import resolves. Proof body unchanged; re-pushed so the verifier re-checks it. -/

theorem OMA.solution : OMA.R_oeis_a241206_R1.H2 := by
  intro n p q hp hq
  exact le_antisymm (hq.2 hp.1) (hp.2 hq.1)
