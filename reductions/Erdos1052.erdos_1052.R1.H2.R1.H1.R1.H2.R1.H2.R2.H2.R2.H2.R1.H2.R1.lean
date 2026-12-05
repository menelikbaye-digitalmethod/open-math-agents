import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H2.R2.H2.R2.H2.R1.H2.R1
-- Unconditionally closes two regimes of primes p ∈ n.primeFactors with p % 4 = 3:
-- (1) all p ≤ B, since (p + 1).factorization 2 ≤ p ≤ B ≤ V;
-- (2) all p % 8 = 3, since 4 ∣ p + 1 and ¬ 8 ∣ p + 1 force (p + 1).factorization 2 = 2 ≤ V.
-- For the remaining primes (B < p with 5 ≤ B and p % 8 = 7, so 8 ∣ p + 1 and p ≠ 3),
-- splits cleanly by p mod 3 into H1 (p % 24 = 7, ¬ 3 ∣ p + 1) vs H2 (p % 24 = 23, 24 ∣ p + 1).

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1

open Finset
open scoped Classical

private lemma fac2_succ_le_self (p : ℕ) : (p + 1).factorization 2 ≤ p := by
  have hdvd : 2 ^ (p + 1).factorization 2 ∣ p + 1 := Nat.ordProj_dvd (p + 1) 2
  have hle : 2 ^ (p + 1).factorization 2 ≤ p + 1 := Nat.le_of_dvd (Nat.succ_pos p) hdvd
  have hlt : (p + 1).factorization 2 < 2 ^ (p + 1).factorization 2 := Nat.lt_two_pow_self
  omega

private lemma fac2_succ_eq_two_of_mod_eight_eq_three {p : ℕ} (hp : p % 8 = 3) :
    (p + 1).factorization 2 = 2 := by
  have hne : p + 1 ≠ 0 := Nat.succ_ne_zero p
  have h2p : Nat.Prime 2 := Nat.prime_two
  have h4 : 2 ^ 2 ∣ p + 1 := by
    have : 4 ∣ p + 1 := by omega
    simpa using this
  have hge : 2 ≤ (p + 1).factorization 2 := (h2p.pow_dvd_iff_le_factorization hne).mp h4
  have hle : (p + 1).factorization 2 ≤ 2 := by
    by_contra hgt
    have hge3 : 3 ≤ (p + 1).factorization 2 := by omega
    have h8 : 2 ^ 3 ∣ p + 1 := (h2p.pow_dvd_iff_le_factorization hne).mpr hge3
    have : 8 ∣ p + 1 := by simpa using h8
    omega
  omega

def H1 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 →
  ∀ U : Set ℕ, U.Infinite → q ∈ U → (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) →
    (∀ T : ℕ,
      let S := (range (2 ^ T + 1)).filter (· ∈ U)
      let gap : ℚ := 1 - (∏ p ∈ S, (1 + 1 / (p : ℚ))) / (625 / 313)
      0 < gap ∧ gap ≤ (2 * (T : ℚ) + 11) / 2 ^ T) →
    (∃ E : Finset ℕ, ∀ p ∈ U, p ∉ E → ∃ c ∈ U, ∃ k : ℕ, 0 < k ∧ p + 1 = 2 ^ k * c) →
    ∃ B V : ℕ, 5 ≤ B ∧ ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) ∧ n.factorization 5 = 4 ∧
  Even (padicValNat 2 n) ∧ 128 ≤ padicValNat 2 n ∧
  (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
    padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧ q ∣ n) →
      (∀ p ≤ B, p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ)) ↔ p ∈ U) →
      ∀ p ∈ n.primeFactors, B < p → p % 24 = 7 → (p + 1).factorization 2 ≤ V

def H2 : Prop :=
  ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 → 3 ∣ q + 1 →
  ∀ U : Set ℕ, U.Infinite → q ∈ U → (∀ p ∈ U, p.Prime ∧ p ≠ 2 ∧ p ≠ 5) →
    (∀ T : ℕ,
      let S := (range (2 ^ T + 1)).filter (· ∈ U)
      let gap : ℚ := 1 - (∏ p ∈ S, (1 + 1 / (p : ℚ))) / (625 / 313)
      0 < gap ∧ gap ≤ (2 * (T : ℚ) + 11) / 2 ^ T) →
    (∃ E : Finset ℕ, ∀ p ∈ U, p ∉ E → ∃ c ∈ U, ∃ k : ℕ, 0 < k ∧ p + 1 = 2 ^ k * c) →
    ∃ B V : ℕ, 5 ≤ B ∧ ∀ n : ℕ, (Erdos1052.IsUnitaryPerfect n ∧
  (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 5) ∧ n.factorization 5 = 4 ∧
  Even (padicValNat 2 n) ∧ 128 ≤ padicValNat 2 n ∧
  (∀ r ∈ ({2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,21,22,23,25,26,27,28,29,30,31,32} : Finset ℕ),
    padicValNat 2 n % 2 ^ (r + 1) ≠ 2 ^ r) ∧ q ∣ n) →
      (∀ p ≤ B, p ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ)) ↔ p ∈ U) →
      ∀ p ∈ n.primeFactors, B < p → p % 24 = 23 → (p + 1).factorization 2 ≤ V

theorem main : H1 → H2 →
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1.H2 := by
  intro h1 h2 q hq hq2 hq5 hq3 U hUinf hqU hUp hgap hTail
  obtain ⟨B1, V1, hB1ge, hH1⟩ := h1 q hq hq2 hq5 hq3 U hUinf hqU hUp hgap hTail
  obtain ⟨B2, V2, hB2ge, hH2⟩ := h2 q hq hq2 hq5 hq3 U hUinf hqU hUp hgap hTail
  let B := max B1 B2
  let V := max B (max V1 V2)
  refine ⟨B, V, ?_⟩
  intro n hn hagree p hp hp4
  by_cases hpB : p ≤ B
  · have hle := fac2_succ_le_self p
    have hBV : B ≤ V := le_max_left B _
    omega
  · push Not at hpB
    have hp8 : p % 8 = 3 ∨ p % 8 = 7 := by omega
    rcases hp8 with h8_3 | h8_7
    · have hfac2 : (p + 1).factorization 2 = 2 := fac2_succ_eq_two_of_mod_eight_eq_three h8_3
      have hB5 : 5 ≤ B := le_trans hB1ge (le_max_left B1 B2)
      have hBV : B ≤ V := le_max_left B _
      omega
    · have hpprime : p.Prime := Nat.prime_of_mem_primeFactors hp
      have hB5 : 5 ≤ B := le_trans hB1ge (le_max_left B1 B2)
      have hp_not3 : p % 3 ≠ 0 := by
        intro h0
        rcases hpprime.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0) with h1' | h3'
        · omega
        · omega
      have h24 : p % 24 = 7 ∨ p % 24 = 23 := by omega
      rcases h24 with h24_7 | h24_23
      · have hagree1 : ∀ r ≤ B1, r ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ)) ↔ r ∈ U :=
          fun r hr => hagree r (le_trans hr (le_max_left B1 B2))
        have hB1lt : B1 < p := lt_of_le_of_lt (le_max_left B1 B2) hpB
        have hle1 := hH1 n hn hagree1 p hp hB1lt h24_7
        exact le_trans hle1 (le_trans (le_max_left V1 V2) (le_max_right B _))
      · have hagree2 : ∀ r ≤ B2, r ∈ (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({5} : Finset ℕ)) ↔ r ∈ U :=
          fun r hr => hagree r (le_trans hr (le_max_right B1 B2))
        have hB2lt : B2 < p := lt_of_le_of_lt (le_max_right B1 B2) hpB
        have hle2 := hH2 n hn hagree2 p hp hB2lt h24_23
        exact le_trans hle2 (le_trans (le_max_right V1 V2) (le_max_right B _))

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H2_R1_H2_R2_H2_R2_H2_R1_H2_R1
