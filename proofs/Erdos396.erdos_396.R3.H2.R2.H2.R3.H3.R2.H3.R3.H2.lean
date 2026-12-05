import OMAReductions.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3

/-- For each exponent from one through L, adding one to n carries modulo the
corresponding prime power. Its residue is therefore large enough to count. -/
theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R2_H2_R3_H3_R2_H3_R3.H2 := by
  intro n p L hp hn hdiv
  have hlog : L ≤ Nat.log p (2 * n) :=
    Nat.le_log_of_pow_le hp.one_lt ((Nat.le_of_dvd (by omega) hdiv).trans (by omega))
  have sub : Finset.Icc 1 L ⊆
      (Finset.Icc 1 (Nat.log p (2 * n))).filter (fun j => p ^ j ≤ 2 * (n % p ^ j)) := by
    intro j hj
    obtain ⟨hj₁, hjL⟩ := Finset.mem_Icc.mp hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hj₁, hjL.trans hlog⟩, ?_⟩
    have hq : 1 < p ^ j := one_lt_pow₀ hp.one_lt (by omega)
    have hd : p ^ j ∣ n + 1 := (Nat.pow_dvd_pow p hjL).trans hdiv
    have hnd : ¬ p ^ j ∣ n := fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hq)
      (by simpa using Nat.dvd_sub hd h)
    have carry := Nat.le_mod_add_mod_of_dvd_add_of_not_dvd hd hnd
    rw [Nat.mod_eq_of_lt hq] at carry
    omega
  simpa using Finset.card_le_card sub
