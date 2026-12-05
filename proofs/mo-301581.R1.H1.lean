import OMAReductions.R_mo_301581_R1

-- Original proof by @lettucrisp (commit ae0f2ef5ab839a12ec6987f2eabdd57204b79427).
-- For s = 2,3,4, choose central-binomial indices (s/4,s/3) = (0,0),(0,1),(1,1).
theorem OMA.solution : OMA.R_mo_301581_R1.H1 := by
  intro n ⟨s, hs2, hs4, hsn, hpf⟩
  obtain ⟨a, b, hab⟩ := Nat.eq_sq_add_sq_iff.mpr hpf
  refine ⟨a, b, s / 4, s / 3, ?_⟩
  interval_cases s <;> norm_num [Nat.centralBinom] <;> omega
