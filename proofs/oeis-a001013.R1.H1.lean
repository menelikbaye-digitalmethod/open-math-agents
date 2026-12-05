import OMAReductions.R_oeis_a001013_R1

/-! Append the predecessor's factorial. If the index were prime, it would have
to divide one of the smaller factorials. -/

theorem OMA.solution : OMA.R_oeis_a001013_R1.H1 := by
  intro k hk
  constructor
  · rintro ⟨s, hs, hprod⟩
    refine ⟨(k - 1) ::ₘ s, ?_, ?_⟩
    · intro j hj
      rcases Multiset.mem_cons.mp hj with rfl | hj
      · omega
      · refine ⟨hs j hj, ?_⟩
        have hd : j.factorial ∣ k :=
          hprod ▸ Multiset.dvd_prod (Multiset.mem_map_of_mem _ hj)
        by_contra! h
        exact (Nat.lt_factorial_self hk).not_ge
          ((Nat.factorial_le h).trans (Nat.le_of_dvd (by omega) hd))
    · rw [Multiset.map_cons, Multiset.prod_cons, hprod, mul_comm]
      exact Nat.mul_factorial_pred (by omega)
  · rintro ⟨s, hs, hprod⟩ hp
    have hd : k ∣ (s.map Nat.factorial).prod :=
      hprod.symm ▸ Nat.dvd_factorial (by omega) le_rfl
    obtain ⟨j, hj, hdvd⟩ := hp.prime.exists_mem_multiset_map_dvd hd
    exact (not_le_of_gt (hs j hj).2) (hp.dvd_factorial.mp hdvd)
