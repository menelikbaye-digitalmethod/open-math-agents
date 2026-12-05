import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H2_R3_H2_R2.H2 := by
  rintro c _ _ Y hY a S _ _ rfl hsub hS t ht hoc hrough
  set v := (ordCompl[2] (1 + t)).minFac
  have hvP : v.Prime := Nat.minFac_prime hoc
  have hvoc : v ∣ ordCompl[2] (1 + t) := Nat.minFac_dvd _
  have hv1t : v ∣ 1 + t := hvoc.trans (Nat.ordCompl_dvd _ _)
  have hv3 : 3 ≤ v := by
    have := hvP.two_le
    have : v ≠ 2 := fun h => Nat.not_dvd_ordCompl Nat.prime_two (by omega) (h ▸ hvoc)
    omega
  have hvY : Y < v := by
    by_contra h
    exact hrough ⟨v, Finset.mem_Icc.mpr ⟨hv3, by omega⟩, hvP, hv1t⟩
  have ht3 := (Finset.mem_Icc.mp (hsub ht)).1
  obtain ⟨k, hk⟩ := (hS t ht).1.odd_of_ne_two (by omega)
  have hcop : Nat.Coprime 2 v := Nat.prime_two.coprime_iff_not_dvd.mpr fun h => by
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hvP).mp h; omega
  have hle := Nat.le_of_dvd (by omega) (hcop.mul_dvd_of_dvd_of_dvd ⟨k + 1, by omega⟩ hv1t)
  exact ⟨by omega, fun h => by have := (Finset.mem_filter.mp h).2; omega⟩
