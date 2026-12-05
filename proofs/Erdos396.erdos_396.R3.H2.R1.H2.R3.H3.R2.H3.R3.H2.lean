import OMAReductions.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3

lemma prod_range_add_one_eq_factorial (m : ℕ) :
    (∏ i ∈ Finset.range m, (i + 1)) = Nat.factorial m := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.mul_comm]

lemma padicValNat_sub_pow_mul_eq {p m c j : ℕ} (hp : p.Prime) (hc : 0 < c) (hj : 0 < j)
    (hjm : j < p ^ m) : padicValNat p (p ^ m * c - j) = padicValNat p j := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hpc : 0 < p ^ m * c := Nat.mul_pos (pow_pos hp.pos m) hc
  have hlt : j < p ^ m * c := lt_of_lt_of_le hjm (Nat.le_mul_of_pos_right _ hc)
  have hne1 : p ^ m * c - j ≠ 0 := by omega
  have hne2 : j ≠ 0 := by omega
  have hvlt : padicValNat p j < m := by
    have h1 : p ^ padicValNat p j ∣ j := by
      rw [padicValNat_dvd_iff_le hne2]
    have h2 : p ^ padicValNat p j ≤ j := Nat.le_of_dvd hj h1
    by_contra h
    push_neg at h
    have h3 : p ^ m ≤ p ^ padicValNat p j := Nat.pow_le_pow_right hp.pos h
    omega
  have hdj : p ^ padicValNat p j ∣ j := by rw [padicValNat_dvd_iff_le hne2]
  have hdc : p ^ padicValNat p j ∣ p ^ m * c :=
    Dvd.dvd.mul_right (pow_dvd_pow p (le_of_lt hvlt)) c
  refine le_antisymm ?_ ?_
  · by_contra hcon
    rw [not_le] at hcon
    have hdvd : p ^ (padicValNat p j + 1) ∣ p ^ m * c - j := by
      rw [padicValNat_dvd_iff_le hne1]
      omega
    have hv1m : padicValNat p j + 1 ≤ m := hvlt
    have hd1 : p ^ (padicValNat p j + 1) ∣ p ^ m * c :=
      Dvd.dvd.mul_right (pow_dvd_pow p hv1m) c
    have hd2' : p ^ (padicValNat p j + 1) ∣ p ^ m * c - (p ^ m * c - j) :=
      Nat.dvd_sub hd1 hdvd
    rw [show p ^ m * c - (p ^ m * c - j) = j by omega] at hd2'
    rw [padicValNat_dvd_iff_le hne2] at hd2'
    omega
  · exact (padicValNat_dvd_iff_le hne1).mp (Nat.dvd_sub hdc hdj)

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R3_H2_R1_H2_R3_H3_R2_H3_R3.H2 := by
  intro k n p hp hkn hpk hdvd
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨c, hc⟩ := hdvd
  have hcpos : 0 < c := by
    rcases Nat.eq_zero_or_pos c with h | h
    · rw [h, mul_zero] at hc
      omega
    · exact h
  have hterm : ∀ i ∈ Finset.range (k + 1), padicValNat p (n - i) = padicValNat p (i + 1) := by
    intro i hi
    have hi_lt : i < k + 1 := Finset.mem_range.mp hi
    have hj_pos : 0 < i + 1 := Nat.succ_pos i
    have hjm : i + 1 < p ^ (k + 1) := by
      have h1 : i + 1 ≤ k + 1 := by omega
      have h2 : k + 1 < 2 ^ (k + 1) := Nat.lt_two_pow_self
      have h3 : (2 : ℕ) ^ (k + 1) ≤ p ^ (k + 1) := Nat.pow_le_pow_left hp.two_le (k + 1)
      omega
    have hsub : n - i = p ^ (k + 1) * c - (i + 1) := by
      have h1 : n + 1 = p ^ (k + 1) * c := hc
      omega
    rw [hsub]
    exact padicValNat_sub_pow_mul_eq hp hcpos hj_pos hjm
  rw [Finset.sum_congr rfl hterm]
  have hfac : ∑ i ∈ Finset.range (k + 1), padicValNat p (i + 1)
      = padicValNat p (Nat.factorial (k + 1)) := by
    have h1 := Nat.factorization_prod_apply (p := p) (S := Finset.range (k + 1))
      (g := fun i => i + 1) (fun i _ => Nat.succ_ne_zero i)
    rw [prod_range_add_one_eq_factorial (k + 1)] at h1
    simp only [Nat.factorization_def _ hp] at h1
    exact h1.symm
  rw [hfac]
  exact padicValNat_factorial_le p (k + 1)
