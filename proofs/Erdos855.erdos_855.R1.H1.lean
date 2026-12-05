import OMAReductions.R_Erdos855_erdos_855_R1
open Filter Finset Nat in
theorem OMA.solution : OMA.R_Erdos855_erdos_855_R1.H1 := by
  rintro ⟨N, h⟩
  filter_upwards [(eventually_ge_atTop N).prod_mk (eventually_ge_atTop N)] with ⟨x, y⟩ ⟨a, b⟩
  simp only [← primesLE_card_eq_primeCounting, primesLE_eq_filter_Icc_one]
  refine (card_le_card fun p => ?_).trans ((card_union_le _ _).trans (Nat.add_le_add_left (h x y a b) _))
  simp
  grind
