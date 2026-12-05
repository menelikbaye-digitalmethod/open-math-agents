import OMAReductions.R_Erdos885_erdos_885_R1

/-! Split `k = 2, 3, 4` into the formal-conjectures witnesses `erdos_885.variants.k_eq_2/3/4`. -/

open Erdos885.erdos_885.variants in
theorem OMA.solution : OMA.R_Erdos885_erdos_885_R1.H2 := by
  intro k _ _
  interval_cases k
  exacts [k_eq_2, k_eq_3, k_eq_4]
