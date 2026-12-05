import OMAReductions.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3

lemma oma_aux_pow (K : ℕ) : ∀ L : ℕ, 2 * K + 1 ≤ L → K * (L + 1) + 1 ≤ 2 ^ L := by
  intro L hL
  induction L, hL using Nat.le_induction with
  | base =>
    have hK : K + 1 ≤ 2 ^ K := K.lt_two_pow_self
    have h2 : 2 ^ (2 * K + 1) = 2 * (2 ^ K) * (2 ^ K) := by
      rw [show 2 * K + 1 = K + K + 1 by ring, pow_succ, pow_add]; ring
    rw [h2]
    nlinarith [Nat.mul_le_mul hK hK]
  | succ L hL ih =>
    have h2 : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    rw [h2]
    have h3 : K ≤ K * (L + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos L)
    nlinarith

lemma oma_key_bound (p K n : ℕ) (hp : 2 ≤ p) (hn : K * (2 * K + 2) + 1 ≤ n) :
    K * (Nat.log p (n + 1) + 1) ≤ n := by
  have hL : Nat.log p (n + 1) ≤ Nat.log 2 (n + 1) := Nat.log_anti_left (by norm_num) hp
  have hpow : 2 ^ (Nat.log 2 (n + 1)) ≤ n + 1 := Nat.pow_log_le_self 2 (by omega)
  have h1 : K * (Nat.log p (n + 1) + 1) ≤ K * (Nat.log 2 (n + 1) + 1) :=
    Nat.mul_le_mul_left K (by omega)
  by_cases hc : Nat.log 2 (n + 1) ≤ 2 * K + 1
  · have h2 : K * (Nat.log 2 (n + 1) + 1) ≤ K * (2 * K + 2) :=
      Nat.mul_le_mul_left K (by omega)
    omega
  · have h3 := oma_aux_pow K (Nat.log 2 (n + 1)) (by omega)
    omega

theorem OMA.solution : OMA.R_OeisA105751_conjecture_variants_moll_p_mod_4_eq_1_R1_H3_R3.H2 := by
  intro p hp _ ε hε
  obtain ⟨K, hK⟩ := exists_nat_ge (2 * ((p : ℚ) - 1) / ε)
  have hK' : 2 * ((p : ℚ) - 1) ≤ ε * K := by
    rw [div_le_iff₀ hε] at hK
    linarith
  rw [Filter.eventually_atTop]
  refine ⟨K * (2 * K + 2) + 1, fun n hn => ?_⟩
  have hkey : K * (Nat.log p (n + 1) + 1) ≤ n := oma_key_bound p K n hp.two_le hn
  have hnpos : (0 : ℚ) < (n : ℚ) := by
    have : 1 ≤ n := by omega
    exact_mod_cast this
  set L := Nat.log p (n + 1) with hL
  have hkeyQ : (K : ℚ) * ((L : ℚ) + 1) ≤ (n : ℚ) := by exact_mod_cast hkey
  rw [div_le_iff₀ hnpos]
  have hL0 : (0 : ℚ) ≤ (L : ℚ) + 1 := by positivity
  have h3 : 2 * ((p : ℚ) - 1) * ((L : ℚ) + 1) ≤ ε * K * ((L : ℚ) + 1) :=
    mul_le_mul_of_nonneg_right hK' hL0
  have h4 : ε * ((K : ℚ) * ((L : ℚ) + 1)) ≤ ε * (n : ℚ) :=
    mul_le_mul_of_nonneg_left hkeyQ hε.le
  nlinarith [h3, h4]
