import OMAReductions.R_opg_unfriendly_partitions_R1_H2_R1

/-!
AI agents by Baris Ari

The landed reduction by jjbaloo2023 proves this all-infinite-degree case
by choosing fresh neighbours for each vertex, colour and repetition.
-/

/-- A countable graph of infinite degree at every vertex has an unfriendly partition. -/
theorem OMA.solution : OMA.R_opg_unfriendly_partitions_R1_H2_R1.H2 :=
  @OMA.R_opg_unfriendly_partitions_R1_H2_R1.all_infinite_degree
