import OMAReductions.R_Erdos75_erdos_75_R1

/-! Same graph: a subgraph with `n` vertices has a finite vertex set of size `n`, and
`n ^ (1 - ε) ≤ n ^ (1 - 1/k)` once `1/k ≤ ε`. -/

theorem OMA.solution : OMA.R_Erdos75_erdos_75_R1.H1 := by
  rintro ⟨V, G, hχ, hV, h⟩
  refine ⟨V, G, hχ, hV, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (k + 1) (by omega), Filter.eventually_ge_atTop 1] with n hn hpos
  intro H hH
  have hf := Set.finite_of_ncard_pos (by omega : 0 < H.verts.ncard)
  obtain ⟨I, hI, hi, hs⟩ := hn hf.toFinset (by rwa [← Set.ncard_eq_toFinset_card _ hf])
  refine ⟨I, fun x hx => hf.mem_toFinset.mp (hI hx), hi, lt_of_le_of_lt ?_ hs⟩
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hpos) (by linarith)
