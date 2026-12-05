import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R3.H4.R2.H3.R1
-- Closes padicValNat 2 n ≤ 3 unconditionally via A ≥ 3 (upgrading to 5 ≤ padicValNat 2 n and
-- discharging the 3 ≤ padicValNat 2 n guard on the 4/3 product lower bound), proves
-- 3 ∣ 2 ^ padicValNat 2 n + 1, and splits cleanly by the parity of n.factorization 3:
-- (1) H1: Odd (n.factorization 3);
-- (2) H2: Even (n.factorization 3), forcing 2 ≤ n.factorization 3 and 9 ∣ n.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1

open scoped Classical

private lemma three_dvd_two_pow_odd_add_one {a : ℕ} (ha : Odd a) : 3 ∣ 2 ^ a + 1 := by
  obtain ⟨k, rfl⟩ := ha
  have hmod : 2 ^ (2 * k + 1) % 3 = 2 := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by omega, pow_add, Nat.mul_mod, ih]
      decide
  exact Nat.dvd_of_mod_eq_zero (by rw [Nat.add_mod, hmod])

def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    3 ∣ n → Odd (n.factorization 3) →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    ((1 : ℚ) + ((2 : ℚ) ^ padicValNat 2 n)⁻¹) *
      ((1 : ℚ) + ((3 : ℚ) ^ n.factorization 3)⁻¹) *
      (∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹)) = 2 →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    n.primeFactors.card ≤ padicValNat 2 n + 2 →
    (4 / 3 : ℚ) ≤ ∏ p ∈ (n.primeFactors.erase 2).erase 3, (1 + ((p : ℚ) ^ n.factorization p)⁻¹) →
    (4 / 3 : ℚ) ≤
      (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) →
    (∏ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
        (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) *
      (∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + (p : ℚ)⁻¹)) < 2 →
    ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), (1 + p) <
      2 * ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1), p →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2.H3 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max 3 (max A1 A2), ?_⟩
  intro n hUP hnsq hOdd h3n hqr heuler hsub hcard h43imp hlow hhigh hSprod
  by_cases ha5 : 5 ≤ padicValNat 2 n
  · have h3pow : 3 ∣ 2 ^ padicValNat 2 n + 1 := three_dvd_two_pow_odd_add_one hOdd
    have h43 := h43imp (by omega)
    rcases Nat.even_or_odd (n.factorization 3) with hEven3 | hOdd3
    · have hne : n ≠ 0 := Nat.ne_of_gt hUP.2
      have h3p : Nat.Prime 3 := by norm_num
      have hge1 : 1 ≤ n.factorization 3 := (h3p.dvd_iff_one_le_factorization hne).mp h3n
      obtain ⟨k, hk⟩ := hEven3
      have hge2 : 2 ≤ n.factorization 3 := by omega
      have h9n : 9 ∣ n := by
        have h3sq : 3 ^ 2 ∣ n := (h3p.pow_dvd_iff_le_factorization hne).mpr hge2
        simpa using h3sq
      have hle2 := hA2 n hUP hnsq hOdd ha5 h3pow h9n ⟨k, hk⟩ hge2 hqr heuler hsub hcard h43
        hlow hhigh hSprod
      exact le_trans hle2 (le_trans (le_max_right A1 A2) (le_max_right 3 _))
    · have hle1 := hA1 n hUP hnsq hOdd ha5 h3pow h3n hOdd3 hqr heuler hsub hcard h43
        hlow hhigh hSprod
      exact le_trans hle1 (le_trans (le_max_left A1 A2) (le_max_right 3 _))
  · obtain ⟨k, hk⟩ := hOdd
    have hle3 : padicValNat 2 n ≤ 3 := by omega
    exact le_trans hle3 (le_max_left 3 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R3_H4_R2_H3_R1
