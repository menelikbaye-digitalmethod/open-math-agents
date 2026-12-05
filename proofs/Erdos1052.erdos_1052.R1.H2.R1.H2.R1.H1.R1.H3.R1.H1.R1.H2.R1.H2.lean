import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1

/-! The components at 19 and 3967 together force a square factor at 5. -/

-- Step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H3.R1.H1.R1.H2.R1
-- Credit: @asieke
-- H2 := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →     ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →     (∀ z ∈ S, z ≠ 3967 → 7756 ≤ z) →     ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →     3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n → 31 ∣ n → 223 ∣ n → 607 ∣ n → 3967 ∈ S → S.card ≤ 4 →     (∀ q : ℕ, q.Prime → q ∣ n → q < 2224 →       q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607) →     (∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → q % 3 = 2 → q ∣ n →       q ∈ S ∧ Even (n.factorization q) ∧ 7756 ≤ q) →     (64 ∣ padicValNat 2 n ∨       (padicValNat 2 n % 32 = 16 ∧ 65537 ∣ n ∧ 0 < n.factorization 65537 ∧ 128 ∣ n.factorization 65537)) →     (padicValNat 2 n % 32 = 16 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 7 ∣ padicValNat 2 n ∧ ¬ 17 ∣ padicValNat 2 n) →     (padicValNat 2 n % 128 = 64 → ¬ 3 ∣ padicValNat 2 n ∧ ¬ 13 ∣ padicValNat 2 n) →     n.factorization 3967 % 4 = 2 →     1573709 ∈ S → Even (n.factorization 1573709) →     (∀ d ∈ ({3, 7, 11, 13} : Finset ℕ), ¬ d ∣ n.factorization 3967) →     padicValNat 2 n ≤ A

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
  refine ⟨0, ?_⟩
  intro n h _ S hS hfloor _ _ _ _ h19 _ _ _ h3967 _ _ _ _ _ _ hmod _ _ _
  have hn : n ≠ 0 := h.2.ne'
  have small_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hsmall : p < 3967) :
      ¬ p ^ 2 ∣ n := by
    intro hd
    exact (not_le_of_gt (hsmall.trans (by decide : 3967 < 7756)))
      (hfloor p ((hS p).mpr ⟨hp, hp2, hd⟩) hsmall.ne)
  have hp19 : Nat.Prime 19 := by norm_num
  have he19 : n.factorization 19 = 1 := by
    have hpos := hp19.factorization_pos_of_dvd hn h19
    have hlt := mt (hp19.pow_dvd_iff_le_factorization hn).mpr
      (small_sq hp19 (by decide) (by decide))
    exact Nat.le_antisymm (Nat.le_of_lt_succ (Nat.lt_of_not_ge hlt)) hpos
  have hf19 : 5 ∣ 1 + 19 ^ n.factorization 19 := by rw [he19]; decide
  have hf3967 : 5 ∣ 1 + 3967 ^ n.factorization 3967 :=
    dvd_trans (by decide : 5 ∣ 1 + 3967 ^ 2)
      (Erdos1052H3H1H2R1.one_add_pow_dvd_of_odd_mul (d := 2) hmod)
  obtain ⟨hp3967, _, hsq3967⟩ := (hS 3967).mp h3967
  have hm3967 : 3967 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp3967, dvd_trans (by decide : 3967 ∣ 3967 ^ 2) hsq3967, hn⟩
  have hm19 : 19 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp19, h19, hn⟩
  have h25 : 5 * 5 ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R1_H2_R1.prod_eq_two_mul h,
      ← Finset.mul_prod_erase _ _ hm19,
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨by decide, hm3967⟩), ← mul_assoc]
    exact Dvd.dvd.mul_right (mul_dvd_mul hf19 hf3967) _
  have hcop : Nat.Coprime (5 * 5) 2 := by decide
  exact False.elim (small_sq (p := 5) (by norm_num) (by decide) (by decide)
    (hcop.dvd_of_dvd_mul_left h25))

