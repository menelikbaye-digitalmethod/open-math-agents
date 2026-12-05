import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R2.H1.R1.H4.R1.H3.R1
-- Closes padicValNat 2 n ≤ 3 unconditionally via A ≥ 3 (upgrading to 5 ≤ padicValNat 2 n),
-- proves 3 ∣ 2 ^ padicValNat 2 n + 1 from Odd (padicValNat 2 n), and splits cleanly by
-- the parity of n.factorization 3:
-- (1) H1: Odd (n.factorization 3);
-- (2) H2: Even (n.factorization 3), forcing 2 ≤ n.factorization 3, 9 ∣ n, and 3 ∈ R.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1_H3_R1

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
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A

def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    Odd (padicValNat 2 n) → 5 ≤ padicValNat 2 n → 3 ∣ 2 ^ padicValNat 2 n + 1 →
    9 ∣ n → Even (n.factorization 3) → 2 ≤ n.factorization 3 →
    (∀ q : ℕ, q.Prime → q ∣ 2 ^ padicValNat 2 n + 1 → q % 8 = 1 ∨ q % 8 = 3) →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    3 ∈ R →
    (∃ r ∈ n.primeFactors, r ≠ 2 ∧ 2 ≤ n.factorization r) →
    3 ∈ n.primeFactors →
    S.card + R.card ≤ padicValNat 2 n + 1 →
    2 ^ padicValNat 2 n + 1 ∣ n / 2 ^ padicValNat 2 n →
    (∀ q ∈ R, q ^ n.factorization q ∣
      (1 + 2 ^ padicValNat 2 n) * (∏ r ∈ R.erase q, (1 + r ^ n.factorization r)) * (∏ p ∈ S, (1 + p))) →
    (2 ^ padicValNat 2 n + 1).primeFactors ⊆ n.primeFactors.erase 2 →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1.H3 := by
  intro h1 h2
  obtain ⟨A1, hA1⟩ := h1
  obtain ⟨A2, hA2⟩ := h2
  refine ⟨max 3 (max A1 A2), ?_⟩
  intro n hUP hnsq hOdd h3n hqr
  dsimp only
  intro hRne _h1a h3mem hcard hdvd1 hRdiv _hdvd2 hsub _h3le
  by_cases ha5 : 5 ≤ padicValNat 2 n
  · have h3pow : 3 ∣ 2 ^ padicValNat 2 n + 1 := three_dvd_two_pow_odd_add_one hOdd
    rcases Nat.even_or_odd (n.factorization 3) with hEven3 | hOdd3
    · have hne : n ≠ 0 := Nat.ne_of_gt hUP.2
      have h3p : Nat.Prime 3 := by norm_num
      have hge1 : 1 ≤ n.factorization 3 := (h3p.dvd_iff_one_le_factorization hne).mp h3n
      obtain ⟨k, hk⟩ := hEven3
      have hge2 : 2 ≤ n.factorization 3 := by omega
      have h9n : 9 ∣ n := by
        have h3sq : 3 ^ 2 ∣ n := (h3p.pow_dvd_iff_le_factorization hne).mpr hge2
        simpa using h3sq
      have h3R : 3 ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1) :=
        Finset.mem_filter.mpr ⟨h3mem, by decide, by omega⟩
      have hle2 := hA2 n hUP hnsq hOdd ha5 h3pow h9n ⟨k, hk⟩ hge2 hqr h3R
        hRne h3mem hcard hdvd1 hRdiv hsub
      exact le_trans hle2 (le_trans (le_max_right A1 A2) (le_max_right 3 _))
    · have hle1 := hA1 n hUP hnsq hOdd ha5 h3pow h3n hOdd3 hqr
        hRne h3mem hcard hdvd1 hRdiv hsub
      exact le_trans hle1 (le_trans (le_max_left A1 A2) (le_max_right 3 _))
  · obtain ⟨k, hk⟩ := hOdd
    have hle3 : padicValNat 2 n ≤ 3 := by omega
    exact le_trans hle3 (le_max_left 3 _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R2_H1_R1_H4_R1_H3_R1
