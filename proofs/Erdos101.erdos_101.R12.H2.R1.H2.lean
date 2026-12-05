import OMAReductions.R_Erdos101_erdos_101_R12_H2_R1

open EuclideanGeometry Finset
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R12_H2_R1.H2 := fun η hη => by
  let K := ⌈1 / η⌉₊ + 1
  have hK0 : (0 : ℝ) < K := by positivity
  refine ⟨η / (2 * K), by positivity, K, fun S Q hN hcap hlow => ?_⟩
  let d (p : ℝ²) := (Q.filter fun q => p = q.1 ∨ p = q.2.1 ∨ p = q.2.2.1 ∨ p = q.2.2.2).card
  have hZpos : 0 < S.card := (Nat.succ_pos _).trans_le hN
  have hZ0 : (0 : ℝ) < S.card := by exact_mod_cast hZpos
  let L := Nat.log 2 S.card
  let I := Ico (L + 1 - K) (L + 1)
  have hKη : 1 ≤ (⌈1 / η⌉₊ : ℝ) * η := (div_le_iff₀ hη).1 (Nat.le_ceil _)
  have hmem : ∀ z ∈ S, Nat.log 2 (d z) ∈ I := fun z hz => by
    have hdzZ : d z < S.card := by have : 3 * d z ≤ S.card - 1 := hcap z hz; omega
    refine mem_Ico.2 ⟨?_, Nat.lt_succ_of_le (Nat.log_mono_right hdzZ.le)⟩
    by_contra!
    have hpow : d z * 2 ^ ⌈1 / η⌉₊ < S.card := calc
      d z * 2 ^ ⌈1 / η⌉₊ < 2 ^ (Nat.log 2 (d z) + 1) * 2 ^ ⌈1 / η⌉₊ :=
        Nat.mul_lt_mul_of_pos_right (Nat.lt_pow_succ_log_self (by decide) _) (by positivity)
      _ = 2 ^ (Nat.log 2 (d z) + K) := by rw [← pow_add]; congr 1; omega
      _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ S.card := Nat.pow_log_le_self 2 hZpos.ne'
    have : (⌈1 / η⌉₊ : ℝ) ≤ 2 ^ ⌈1 / η⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
    exact not_le_of_gt (by exact_mod_cast hpow : (d z * 2 ^ ⌈1 / η⌉₊ : ℝ) < S.card) (by nlinarith [hlow z hz])
  have hsum : ∑ _ ∈ I, ((S.card : ℝ) / K) ≤ ∑ k ∈ I, ((S.filter fun z => Nat.log 2 (d z) = k).card : ℝ) := calc
    _ = I.card * ((S.card : ℝ) / K) := by simp
    _ ≤ K * ((S.card : ℝ) / K) := mul_le_mul_of_nonneg_right
        (by rw [Nat.card_Ico]; exact_mod_cast (by omega : L + 1 - (L + 1 - K) ≤ K)) (by positivity)
    _ = S.card := mul_div_cancel₀ _ hK0.ne'
    _ = _ := by exact_mod_cast card_eq_sum_card_fiberwise hmem
  obtain ⟨k, -, hW⟩ := exists_le_of_sum_le ⟨L, mem_Ico.2 ⟨by omega, by omega⟩⟩ hsum
  let W := S.filter fun z => Nat.log 2 (d z) = k
  have hWpos : (0 : ℝ) < W.card := (div_pos hZ0 hK0).trans_le hW
  obtain ⟨w, hw⟩ := card_pos.1 (by exact_mod_cast hWpos)
  have hwZ := (mem_filter.1 hw).1
  have hbnd : ∀ z ∈ W, 2 ^ k ≤ d z ∧ d z < 2 * 2 ^ k := fun z hz => by
    obtain ⟨hzZ, rfl⟩ := mem_filter.1 hz
    have hdz : (0 : ℝ) < d z := lt_of_lt_of_le (by positivity) (hlow z hzZ)
    exact ⟨Nat.pow_log_le_self 2 (by exact_mod_cast hdz.ne'),
      by simpa [pow_succ'] using Nat.lt_pow_succ_log_self (by decide) (d z)⟩
  have hwc : 3 * d w ≤ S.card - 1 := hcap w hwZ
  have hη1 : η ≤ 1 := by
    have : (d w : ℝ) < S.card := by exact_mod_cast (by omega : d w < S.card)
    nlinarith [hlow w hwZ]
  have hD : η / 2 * S.card ≤ (2 ^ k : ℕ) := by
    have : (d w : ℝ) < 2 * (2 ^ k : ℕ) := by exact_mod_cast (hbnd w hw).2
    linarith [hlow w hwZ]
  refine ⟨W, 2 ^ k, filter_subset _ _, ?_, ?_, by have := (hbnd w hw).1; omega, ?_, hbnd⟩
  · rw [show η / (2 * (K : ℝ)) * S.card = η / 2 * (S.card / K) by ring]
    nlinarith [div_nonneg hZ0.le hK0.le]
  · rw [show η / (2 * (K : ℝ)) * S.card = η / 2 * S.card / K by ring]
    exact (div_le_self (by positivity) (by exact_mod_cast Nat.succ_pos _)).trans hD
  · rw [show η / (2 * (K : ℝ)) * S.card ^ 2 = S.card / K * (η / 2 * S.card) by ring]
    exact mul_le_mul hW hD (by positivity) hWpos.le
