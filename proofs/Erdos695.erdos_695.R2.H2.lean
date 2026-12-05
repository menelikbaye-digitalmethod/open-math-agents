import OMAReductions.R_Erdos695_erdos_695_R2

namespace A7Erdos695

lemma key (B C : ℕ) (hB : 1 ≤ B) (hC : 1 ≤ C) (q : ℕ → ℕ) (hq : Monotone q)
    (h0 : B * C ≤ q 0) (n : ℕ)
    (hwin : ∀ i j : ℕ, i + j ≤ n →
      (∀ t < j, q (i + t + 1) < (q (i + t)) ^ 2) → B ^ j ≤ C * q (i + j)) :
    ∀ m, m ≤ n → ∃ i, i ≤ m ∧ B ^ i * C ≤ q i ^ 2 ∧
      ∀ t < m - i, q (i + t + 1) < (q (i + t)) ^ 2 := by
  intro m
  induction m with
  | zero =>
    intro _
    refine ⟨0, le_rfl, ?_, fun t ht => by omega⟩
    have hq0 : C ≤ q 0 := le_trans (Nat.le_mul_of_pos_left C (by omega)) h0
    have h1 : 1 ≤ q 0 := le_trans hC hq0
    simp only [pow_zero, one_mul]
    calc C ≤ q 0 := hq0
      _ = q 0 * 1 := by ring
      _ ≤ q 0 * q 0 := Nat.mul_le_mul_left _ h1
      _ = q 0 ^ 2 := by ring
  | succ m ih =>
    intro hm
    obtain ⟨i, hi, hiB, hiw⟩ := ih (by omega)
    by_cases hlt : q (m + 1) < q m ^ 2
    · refine ⟨i, by omega, hiB, fun t ht => ?_⟩
      by_cases ht' : t < m - i
      · exact hiw t ht'
      · have : i + t = m := by omega
        rw [this]
        exact hlt
    · push_neg at hlt
      refine ⟨m + 1, le_rfl, ?_, fun t ht => by omega⟩
      have hw := hwin i (m - i) (by omega) hiw
      have him : i + (m - i) = m := by omega
      rw [him] at hw
      have hqi : q i ≤ q m := hq hi
      have hBC : B * C ≤ q m := le_trans h0 (hq (Nat.zero_le m))
      have hpow : B ^ (m + 1) = B * B ^ i * B ^ (m - i) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      calc B ^ (m + 1) * C = B * (B ^ i * C) * B ^ (m - i) := by rw [hpow]; ring
        _ ≤ B * (q i ^ 2) * (C * q m) := by
          apply Nat.mul_le_mul (Nat.mul_le_mul_left _ hiB) hw
        _ = (B * C) * q i ^ 2 * q m := by ring
        _ ≤ q m * q m ^ 2 * q m := by
          apply Nat.mul_le_mul_right
          exact Nat.mul_le_mul hBC (Nat.pow_le_pow_left hqi 2)
        _ = (q m ^ 2) ^ 2 := by ring
        _ ≤ q (m + 1) ^ 2 := Nat.pow_le_pow_left hlt 2

end A7Erdos695

theorem OMA.solution : OMA.R_Erdos695_erdos_695_R2.H2 := by
  intro B C hB hC q hq h0 n hwin
  obtain ⟨i, hi, hiB, hiw⟩ := A7Erdos695.key B C hB hC q hq h0 n hwin n le_rfl
  have hw := hwin i (n - i) (by omega) hiw
  have hin : i + (n - i) = n := by omega
  rw [hin] at hw
  have hqi : q i ≤ q n := hq hi
  have hpow : B ^ n = B ^ i * B ^ (n - i) := by
    rw [← pow_add]
    congr 1
    omega
  have hmain : C * B ^ n ≤ C * q n ^ 3 := by
    calc C * B ^ n = (B ^ i * C) * B ^ (n - i) := by rw [hpow]; ring
      _ ≤ q i ^ 2 * (C * q n) := Nat.mul_le_mul hiB hw
      _ ≤ q n ^ 2 * (C * q n) := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hqi 2)
      _ = C * q n ^ 3 := by ring
  exact Nat.le_of_mul_le_mul_left hmain (by omega)
