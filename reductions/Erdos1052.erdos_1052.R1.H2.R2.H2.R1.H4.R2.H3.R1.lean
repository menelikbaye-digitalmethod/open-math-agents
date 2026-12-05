import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H2.R1.H4.R2.H3.R1
-- Closes padicValNat 2 n ≤ 2 unconditionally via A ≥ 2 (upgrading to 6 ≤ padicValNat 2 n since
-- padicValNat 2 n % 4 = 2), proves 5 ∣ 2 ^ padicValNat 2 n + 1 and ¬ 3 ∣ 2 ^ padicValNat 2 n + 1,
-- and splits cleanly by the parity of n.factorization 5:
-- (1) H1: Odd (n.factorization 5), proving 3 ∣ 1 + 5 ^ n.factorization 5;
-- (2) H2: Even (n.factorization 5), forcing 2 ≤ n.factorization 5, 25 ∣ n, and 5 ∈ R.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1

open scoped Classical

private lemma five_dvd_and_not_three_dvd_of_mod_four_eq_two {a : ℕ} (ha : a % 4 = 2) :
    5 ∣ 2 ^ a + 1 ∧ ¬ 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, a = 4 * k + 2 := ⟨a / 4, by omega⟩
  clear ha
  have hmod5 : 2 ^ (4 * k + 2) % 5 = 4 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add, Nat.mul_mod, ih]
      decide
  have hmod3 : 2 ^ (4 * k + 2) % 3 = 1 := by
    clear hmod5
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 4 * (k + 1) + 2 = (4 * k + 2) + 4 by omega, pow_add, Nat.mul_mod, ih]
      decide
  refine ⟨Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod5]), ?_⟩
  intro h3
  have h0 : (2 ^ (4 * k + 2) + 1) % 3 = 0 := Nat.mod_eq_zero_of_dvd h3
  rw [Nat.add_mod, hmod3] at h0
  omega

private lemma three_dvd_one_add_five_pow_odd {e : ℕ} (he : Odd e) : 3 ∣ 1 + 5 ^ e := by
  obtain ⟨k, rfl⟩ := he
  have hmod3 : 5 ^ (2 * k + 1) % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod3])

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 6 ≤ padicValNat 2 n →
    5 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    5 ∣ n → Odd (n.factorization 5) → 3 ∣ 1 + 5 ^ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    5 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    padicValNat 2 n % 4 = 2 → 6 ≤ padicValNat 2 n →
    5 ∣ 2 ^ padicValNat 2 n + 1 → ¬ 3 ∣ 2 ^ padicValNat 2 n + 1 →
    25 ∣ n → Even (n.factorization 5) → 2 ≤ n.factorization 5 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 4 = 1) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    5 ∈ R →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    5 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2.H3 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max 2 (max A1 A2), ?_⟩
  intro n hUP hnsq hmod4 h5n hqr
  dsimp only
  intro hRne _h2a h5mem hcard hdvd1 hRdiv hlow hhigh hSprod
  by_cases ha6 : 6 ≤ padicValNat 2 n
  · obtain ⟨h5pow, hnot3pow⟩ := five_dvd_and_not_three_dvd_of_mod_four_eq_two hmod4
    rcases Nat.even_or_odd (n.factorization 5) with hEven5 | hOdd5
    · have hne : n ≠ 0 := Nat.ne_of_gt hUP.2
      have h5p : Nat.Prime 5 := by norm_num
      have hge1 : 1 ≤ n.factorization 5 := (h5p.dvd_iff_one_le_factorization hne).mp h5n
      obtain ⟨k, hk⟩ := hEven5
      have hge2 : 2 ≤ n.factorization 5 := by omega
      have h25n : 25 ∣ n := by
        have h5sq : 5 ^ 2 ∣ n := (h5p.pow_dvd_iff_le_factorization hne).mpr hge2
        simpa using h5sq
      have h5R : 5 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
        Finset.mem_filter.mpr ⟨h5mem, by decide, by omega⟩
      have hle2 := hA2 n hUP hnsq hmod4 ha6 h5pow hnot3pow h25n ⟨k, hk⟩ hge2 hqr h5R
        hRne h5mem hcard hdvd1 hRdiv hlow hhigh hSprod
      exact le_trans hle2 (le_trans (le_max_right A1 A2) (le_max_right 2 _))
    · have h3_5 := three_dvd_one_add_five_pow_odd hOdd5
      have hle1 := hA1 n hUP hnsq hmod4 ha6 h5pow hnot3pow h5n hOdd5 h3_5 hqr
        hRne h5mem hcard hdvd1 hRdiv hlow hhigh hSprod
      exact le_trans hle1 (le_trans (le_max_left A1 A2) (le_max_right 2 _))
  · have hle2 : padicValNat 2 n ≤ 2 := by omega
    exact le_trans hle2 (le_max_left 2 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H2_R1_H4_R2_H3_R1
