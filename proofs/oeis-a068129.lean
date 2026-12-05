import OMAStatements.S_oeis_a068129

-- Disproof at T = 1. A number with decimal digit sum 1 is a power of 10, and 10^j is
-- triangular only for j = 0, 1: if m(m+1) = 2 * 10^j = 2^(j+1) * 5^j with j >= 2, the
-- coprime factors m and m+1 split 2^(j+1) and 5^j, which forces 5^j = 2^(j+1) + 1 or
-- m + 1 <= 2^(j+1) < 5^j <= m, both impossible. So only 1 and 10 are triangular numbers with
-- digit sum 1, a finite set.

namespace OMA.P12_a068129

theorem digitSum_zero : ∀ k : ℕ, (Nat.digits 10 k).sum = 0 → k = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hs
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · exact h0
    · rw [Nat.digits_def' (by norm_num) hk, List.sum_cons] at hs
      have h1 : k / 10 = 0 := ih (k / 10) (Nat.div_lt_self hk (by norm_num)) (by omega)
      omega

theorem digitSum_one : ∀ k : ℕ, (Nat.digits 10 k).sum = 1 → ∃ j : ℕ, k = 10 ^ j := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hs
    rcases Nat.eq_zero_or_pos k with h0 | hk
    · subst h0
      simp at hs
    · rw [Nat.digits_def' (by norm_num) hk, List.sum_cons] at hs
      have hlt : k / 10 < k := Nat.div_lt_self hk (by norm_num)
      by_cases hr : k % 10 = 1
      · have h1 : k / 10 = 0 := digitSum_zero (k / 10) (by omega)
        exact ⟨0, by rw [pow_zero]; omega⟩
      · obtain ⟨j, hj⟩ := ih (k / 10) hlt (by omega)
        refine ⟨j + 1, ?_⟩
        rw [pow_succ]
        omega

theorem sp (q e m : ℕ) (hq : q.Prime) (hd : q ^ e ∣ m * (m + 1)) : q ^ e ∣ m ∨ q ^ e ∣ m + 1 := by
  by_cases h : q ∣ m
  · exact .inl ((Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.2 fun h' => hq.not_dvd_one ((Nat.dvd_add_right h).1 h'))).dvd_of_dvd_mul_right hd)
  · exact .inr ((Nat.Coprime.pow_left e (hq.coprime_iff_not_dvd.2 h)).dvd_of_dvd_mul_left hd)

theorem not_tri_pow (j m : ℕ) (hj : 2 ≤ j) : m * (m + 1) ≠ 2 * 10 ^ j := by
  have i2 : 2 ^ (j + 1) + 1 < 5 ^ j := by
    induction j, hj using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [pow_succ, pow_succ 5]
      omega
  intro h
  have h10 : 2 * 10 ^ j = 2 ^ (j + 1) * 5 ^ j := by
    rw [show (10 : ℕ) = 2 * 5 by norm_num, mul_pow, pow_succ]
    ring
  rw [h10] at h
  have hA : 0 < 2 ^ (j + 1) := by positivity
  have hB : 0 < 5 ^ j := by positivity
  have hm0 : 0 < m := Nat.pos_of_ne_zero fun h0 => by simp [h0] at h
  have h5 := sp 5 j m (by norm_num) ⟨2 ^ (j + 1), by rw [h]; ring⟩
  have h2 := sp 2 (j + 1) m (by norm_num) ⟨5 ^ j, h⟩
  have hc25 : Nat.Coprime (2 ^ (j + 1)) (5 ^ j) :=
    Nat.Coprime.pow _ _ (by norm_num)
  generalize 2 ^ (j + 1) = A at h i2 hA h2 hc25
  generalize 5 ^ j = B at h i2 hB h5 hc25
  rcases h5 with h5 | h5 <;> rcases h2 with h2 | h2
  · have hAB : A * B ∣ m := hc25.mul_dvd_of_dvd_of_dvd h2 h5
    have := Nat.le_of_dvd hm0 hAB
    nlinarith
  · have hm : B ≤ m := Nat.le_of_dvd hm0 h5
    have hle : (m + 1) * B ≤ A * B := by nlinarith
    have := Nat.le_of_mul_le_mul_right hle hB
    omega
  · have hm : A ≤ m := Nat.le_of_dvd hm0 h2
    have hm1 : B ≤ m + 1 := Nat.le_of_dvd (by omega) h5
    have hle : A * (m + 1) ≤ A * B := by nlinarith
    have hm1' : m + 1 ≤ B := Nat.le_of_mul_le_mul_left hle hA
    have heq : m + 1 = B := le_antisymm hm1' hm1
    subst heq
    have : m = A := Nat.eq_of_mul_eq_mul_right (by omega : 0 < m + 1) h
    omega
  · have hAB : A * B ∣ m + 1 := hc25.mul_dvd_of_dvd_of_dvd h2 h5
    have := Nat.le_of_dvd (by omega) hAB
    nlinarith

end OMA.P12_a068129

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a068129.main) := by
  intro h
  have hinf := h 1 le_rfl ⟨1, by norm_num⟩
  apply hinf
  apply (Set.finite_le_nat 10).subset
  rintro k ⟨⟨m, rfl⟩, hs⟩
  show m * (m + 1) / 2 ≤ 10
  obtain ⟨j, hj⟩ := OMA.P12_a068129.digitSum_one _ hs
  by_contra hc
  have hj2 : 2 ≤ j := by
    by_contra hlt
    push Not at hlt
    interval_cases j <;> simp at hj <;> omega
  have := Nat.even_iff.1 (Nat.even_mul_succ_self m)
  exact OMA.P12_a068129.not_tri_pow j m hj2 (by omega)
