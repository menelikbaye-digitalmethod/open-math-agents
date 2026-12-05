import OMAReductions.R_Erdos680_erdos_680_parts_ii_R1

/-! Choose a reciprocal integer below the prescribed error and compare the prime-factor bounds. -/

theorem OMA.solution : OMA.R_Erdos680_erdos_680_parts_ii_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  obtain ⟨C, hC⟩ := h (m+1) (by omega)
  refine ⟨(C : ℝ)+1, by positivity, ?_⟩
  intro hev
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n, hn, hall⟩ := hC N
  obtain ⟨k, hk, hgt⟩ := hN n hn
  obtain ⟨p, hp, hd, hle⟩ := hall k (by omega)
  have hmin : (Nat.minFac (n+k) : ℝ) ≤ p := by exact_mod_cast Nat.minFac_le_of_dvd hp.two_le hd
  push_cast at hle
  have hexp : Real.exp ((1+1/(m+1 : ℝ))*Real.sqrt k) ≤ Real.exp ((1+ε)*Real.sqrt k) := by
    gcongr
  linarith
