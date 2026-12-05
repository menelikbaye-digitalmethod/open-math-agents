import OMAStatements.S_oeis_a364608

-- Reduction oeis-a364608.R1 of A364608
-- Credit: @DevinWatson
-- Proves all Mersenne odd bases 2^m - 1 (m >= 2) via squaring,
-- reducing non-Mersenne odd bases to bounded (n < 1000) and tail (n >= 1000) cases.

namespace OMA.R_oeis_a364608_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → (¬ ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1) → n < 1000 →
    ∃ k : ℕ, 1 ≤ k ∧
      (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1

def H2 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → (¬ ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1) →
    ∃ k : ℕ, 1 ≤ k ∧
      (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1


lemma digits_two_pow_sub_one (k : ℕ) :
    Nat.digits 2 (2 ^ k - 1) = List.replicate k 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpos : 0 < 2 ^ k := by positivity
    have hmul : 2 ^ (k + 1) - 1 = 1 + 2 * (2 ^ k - 1) := by
      rw [pow_succ']
      omega
    rw [hmul, Nat.digits_add 2 (by norm_num) 1 (2 ^ k - 1) (by norm_num) (Or.inl (by norm_num))]
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    · have hne : 2 ^ k - 1 ≠ 0 := by
        have : 2 ≤ 2 ^ k := Nat.le_self_pow hk 2
        omega
      simp [hne, ih, List.replicate_succ]

lemma digits_two_two_mul_add_zero (n : ℕ) (hn : 0 < n) :
    Nat.digits 2 (2 * n) = 0 :: Nat.digits 2 n := by
  exact Nat.digits_base_mul (by norm_num) hn

lemma digits_two_pow_mul_exact (r n : ℕ) (hn : 0 < n) :
    Nat.digits 2 (2 ^ r * n) = List.replicate r 0 ++ Nat.digits 2 n := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', mul_assoc, digits_two_two_mul_add_zero _ (by positivity), ih,
      List.replicate_succ, List.cons_append]

theorem mersenne_balanced_square (m : ℕ) (hm : 2 ≤ m) :
    let n := 2 ^ (m - 1) - 1
    (Nat.digits 2 ((2 * n + 1) ^ 2)).count 0 =
      (Nat.digits 2 ((2 * n + 1) ^ 2)).count 1 := by
  intro n
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have hk : k + 2 - 1 = k + 1 := by omega
  have hn_eq : n = 2 ^ (k + 1) - 1 := by dsimp [n]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
    omega
  have hbase : 2 * n + 1 = 2 ^ (k + 2) - 1 := by
    rw [hn_eq, show 2 ^ (k + 2) = 2 * 2 ^ (k + 1) by rw [pow_succ']]
    omega
  have hsq : (2 * n + 1) ^ 2 = 1 + 2 * (2 ^ (k + 2) * n) := by
    rw [hbase, hn_eq]
    have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ 2 ^ (k + 2) := Nat.one_le_pow _ _ (by norm_num)
    zify [h1, h2]
    have hpow : (2 : ℤ) ^ (k + 2) = 2 * (2 : ℤ) ^ (k + 1) := by rw [pow_succ']
    rw [hpow]
    ring
  have hdig : Nat.digits 2 ((2 * n + 1) ^ 2) =
      1 :: (List.replicate (k + 2) 0 ++ List.replicate (k + 1) 1) := by
    rw [hsq, Nat.digits_add 2 (by norm_num) 1 (2 ^ (k + 2) * n) (by norm_num) (Or.inl (by norm_num))]
    rw [digits_two_pow_mul_exact (k + 2) n hn_pos, hn_eq, digits_two_pow_sub_one (k + 1)]
  rw [hdig]
  simp [List.count_append, List.count_replicate]



theorem main : H1 → H2 → type_of% @OMA.S_oeis_a364608.main := by
  intro h1 h2 n hn
  by_cases hm : ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1
  · obtain ⟨m, hm_eq⟩ := hm
    have hm2 : 2 ≤ m := by
      by_contra hlt
      have hm_le : m = 0 ∨ m = 1 := by omega
      rcases hm_le with rfl | rfl
      · simp at hm_eq
      · simp at hm_eq; omega
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm2
    have hms := mersenne_balanced_square (k + 2) hm2
    dsimp only at hms
    have h2m : 2 * (2 ^ (k + 1) - 1) + 1 = 2 * n + 1 := by
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      have hpow : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ']
      omega
    refine ⟨2, by norm_num, ?_⟩
    simpa [h2m] using hms
  · by_cases hlt : n < 1000
    · exact h1 n hn hm hlt
    · exact h2 n (by omega) hm

end OMA.R_oeis_a364608_R1
