import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R3.H1.R1 of step Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H3.R1.H3.R1.H2.R3.H1
-- Credit: @m-miyawaki-m

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1

def H1 : Prop := ∀ (a : ℕ) (S : Finset ℕ), (∃ k ∈ ({14, 26, 34, 50, 74} : Finset ℕ), a % (2*k) = k) →
    (∀ c : ℕ, c.Prime → c % 3 = 2 → c ∣ 2^a + 1 → c ∈ S) → 3 ≤ S.card

def H2 : Prop := ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) → S.card = 2 →
    ¬ ((∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) ∧
      ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097) →
    n.factorization 3 = 1 → padicValNat 2 n % 2 = 0 →
    (∃ q ∈ n.primeFactors, q % 3 = 2 ∧ n.factorization q % 2 = 1 ∧ q % 9 ≠ 8 ∧
      n.factorization q % 3 ≠ 0 ∧ 5 ≤ n.factorization q ∧
      (n.factorization q % 6 = 5 → ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ n.factorization q) ∧
      (∀ d : ℕ, d.Prime → d ∣ n.factorization q → d % 3 = 2 →
        ∃ r ∈ S, r ≠ q ∧ r % 3 = 2 ∧ r ∣ 1 + q ^ d) ∧
      (∀ q' ∈ n.primeFactors, q' % 3 = 2 → n.factorization q' % 2 = 1 → q' = q) ∧
      (∃ c, c.Prime ∧ c % 3 = 2 ∧ c ∣ 2 ^ padicValNat 2 n + 1 ∧ (c = q ∨ c ∈ S)) ∧
      (∀ c, c.Prime → c % 3 = 2 → c ∣ 2 ^ padicValNat 2 n + 1 → c = q ∨ c ∈ S) ∧
      (padicValNat 2 n % 8 = 4 → 17 ∈ S) ∧ (padicValNat 2 n % 32 = 16 → 65537 ∈ S) ∧
      (n.primeFactors.card % 2 = 0 ↔ (1 + q ^ n.factorization q) % 9 = 3) ∧
      (∀ r ∈ S, r ≠ q → ∀ d j : ℕ, d.Prime → d % 3 = 2 →
        d ^ (j+1) ∣ n.factorization q →
        (r = d ∨ (orderOf (-(q : ZMod r)) = d ^ (j+1) ∧ d ^ (j+1) ∣ r-1)))) →
    (∀ z ∈ S, z ^ 2 ∣ 2 ^ padicValNat 2 n + 1 ∨
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ p ≠ z ∧ z ∣ 1 + p ^ n.factorization p) →
    ¬ (∃ k ∈ ({14, 26, 34, 50, 74} : Finset ℕ), padicValNat 2 n % (2*k) = k) →
    padicValNat 2 n ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3.H1 := by
  rintro h₁ ⟨A, hA⟩
  refine ⟨A, ?_⟩
  intro n hn S hs hcard hbad hthree ha hw hsrc
  by_cases hclass : (∃ k ∈ ({14, 26, 34, 50, 74} : Finset ℕ), padicValNat 2 n % (2*k) = k)
  · obtain ⟨q, hq, _, he, _, _, hfive, _, _, _, _, hall, _⟩ := hw
    have hp := Nat.prime_of_mem_primeFactors hq
    have hqS : q ∈ S := (hs q).2 ⟨hp,
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1.q_ne_two ha he,
      (hp.pow_dvd_iff_le_factorization hn.2.ne').2 (by omega)⟩
    have hlarge := h₁ _ S hclass (fun c hc hm hd =>
      (hall c hc hm hd).elim (fun h => h ▸ hqS) id)
    omega
  · exact hA n hn S hs hcard hbad hthree ha hw hsrc hclass

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R3_H1_R1
