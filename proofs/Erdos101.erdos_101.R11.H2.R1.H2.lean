import OMAReductions.R_Erdos101_erdos_101_R11_H2_R1

open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R1.H2 := by
  intro η hη
  let K := ⌈1 / η⌉₊ + 1
  have hK0 : (0 : ℝ) < K := by positivity
  refine ⟨η / (2 * K), by positivity, K, fun Z Q hN hcap hlow => ?_⟩
  let d z := (Q.filter (fun F => z ∈ F)).card
  have hZpos : 0 < Z.card := lt_of_lt_of_le (Nat.succ_pos _) hN
  have hZ0 : (0 : ℝ) < Z.card := by exact_mod_cast hZpos
  let L := Nat.log 2 Z.card
  let I := Finset.Ico (L + 1 - K) (L + 1)
  have hKη : 1 ≤ (⌈1 / η⌉₊ : ℝ) * η := (div_le_iff₀ hη).mp (Nat.le_ceil _)
  have hmem : ∀ z ∈ Z, Nat.log 2 (d z) ∈ I := fun z hz => by
    have hdzZ : d z < Z.card := by have : 3 * d z ≤ Z.card - 1 := hcap z hz; omega
    refine Finset.mem_Ico.mpr ⟨?_, Nat.lt_succ_of_le (Nat.log_mono_right hdzZ.le)⟩
    by_contra! hlt
    have hpow : d z * 2 ^ ⌈1 / η⌉₊ < Z.card := calc
      d z * 2 ^ ⌈1 / η⌉₊ < 2 ^ (Nat.log 2 (d z) + 1) * 2 ^ ⌈1 / η⌉₊ :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _) (by positivity)
      _ = 2 ^ (Nat.log 2 (d z) + K) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ Z.card := Nat.pow_log_le_self 2 hZpos.ne'
    have h2c : (⌈1 / η⌉₊ : ℝ) ≤ 2 ^ ⌈1 / η⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
    have : (Z.card : ℝ) ≤ d z * 2 ^ ⌈1 / η⌉₊ := by nlinarith [hlow z hz]
    exact not_le_of_gt (by exact_mod_cast hpow) this
  have hsum : ∑ k ∈ I, ((Z.card : ℝ) / K) ≤ ∑ k ∈ I, ((Z.filter (fun z => Nat.log 2 (d z) = k)).card : ℝ) := by
    calc ∑ _k ∈ I, ((Z.card : ℝ) / K) = I.card * ((Z.card : ℝ) / K) := by simp
      _ ≤ K * ((Z.card : ℝ) / K) := mul_le_mul_of_nonneg_right (by rw [Nat.card_Ico]; exact_mod_cast (by omega : L + 1 - (L + 1 - K) ≤ K)) (by positivity)
      _ = Z.card := mul_div_cancel₀ _ hK0.ne'
      _ = _ := by exact_mod_cast Finset.card_eq_sum_card_fiberwise hmem
  obtain ⟨k, -, hW⟩ := Finset.exists_le_of_sum_le ⟨L, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩ hsum
  let W := Z.filter (fun z => Nat.log 2 (d z) = k)
  have hWpos : (0 : ℝ) < W.card := lt_of_lt_of_le (div_pos hZ0 hK0) hW
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by exact_mod_cast hWpos)
  obtain ⟨hwZ, _⟩ := Finset.mem_filter.mp hw
  have hbnd : ∀ z ∈ W, 2 ^ k ≤ d z ∧ d z < 2 * 2 ^ k := fun z hz => by
    obtain ⟨hzZ, hzk⟩ := Finset.mem_filter.mp hz
    have hdz0 : d z ≠ 0 := by
      have : (0 : ℝ) < d z := lt_of_lt_of_le (by positivity) (hlow z hzZ)
      exact_mod_cast this.ne'
    exact ⟨hzk ▸ Nat.pow_log_le_self 2 hdz0,
      by simpa [hzk, pow_succ'] using Nat.lt_pow_succ_log_self (by decide : 1 < 2) (d z)⟩
  have hη1 : η ≤ 1 := by
    have h1 : (d w : ℝ) < Z.card := by exact_mod_cast (show d w < Z.card by have : 3 * d w ≤ Z.card - 1 := hcap w hwZ; omega)
    nlinarith [hlow w hwZ]
  have hD : η / 2 * Z.card ≤ (2 ^ k : ℕ) := by
    have : (d w : ℝ) < 2 * (2 ^ k : ℕ) := by exact_mod_cast (hbnd w hw).2
    linarith [hlow w hwZ]
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.succ_pos _
  refine ⟨W, 2 ^ k, Finset.filter_subset _ _, ?_, ?_, ?_, ?_, hbnd⟩
  · rw [show η / (2 * (K : ℝ)) * Z.card = η / 2 * (Z.card / K) by ring]
    nlinarith [(by positivity : (0 : ℝ) ≤ (Z.card : ℝ) / K)]
  · rw [show η / (2 * (K : ℝ)) * Z.card = (η / 2 * Z.card) / K by ring]
    exact (div_le_self (by positivity) hK1).trans hD
  · have : 2 ^ k ≤ d w := (hbnd w hw).1; have : 3 * d w ≤ Z.card - 1 := hcap w hwZ; omega
  · rw [show η / (2 * (K : ℝ)) * (Z.card : ℝ) ^ 2 = ((Z.card : ℝ) / K) * (η / 2 * Z.card) by ring]
    exact mul_le_mul hW hD (by positivity) hWpos.le
