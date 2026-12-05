import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1

/-!
# Proof of `opg-unfriendly-partitions.R1.H2.R1.H1`

Discharges `H1` (every locally finite countably infinite simple graph admits an unfriendly
2-coloring) using the compactness and finite-edge-minimization theorem
`OMA.R_opg_unfriendly_partitions_R1_H2_R1.locally_finite_unfriendly` established in the
parent reduction module.
-/

theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R1.H1 :=
  OMA.R_opg_unfriendly_partitions_R1_H2_R1.locally_finite_unfriendly
