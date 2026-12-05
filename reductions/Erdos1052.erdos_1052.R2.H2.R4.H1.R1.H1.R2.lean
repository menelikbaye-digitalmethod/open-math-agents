import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1

-- Reduction Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1.R2 of step Erdos1052.erdos_1052.R2.H2.R4.H1.R1.H1
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2

def H1 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ k : ℕ, 0 < k →
      let y := 2^(2^k-1 : ℕ)+1
      ∀ r : ℕ, (T y).factorization r =
        (12 : ℕ).factorization r + (T (y/3)).factorization r

def H2 : Prop :=
  ∀ (T : ℕ →* ℕ), T 2 = 2 →
    (∀ p, Nat.Prime p → 3 ≤ p → T p = p * T (1+p)) →
    ∀ A B : ℕ, {k : ℕ | let x := 2^(2^k : ℕ)+1
      let q := (2^(2^k-1 : ℕ)+1)/3
      Nat.Prime x ∧ 4 * 2^(T q).factorization 2 ≤ A * x ∧
        (T q).factorization 3 ≤ B.factorization 3 ∧
        ∀ r, Nat.Prime r → r ≠ 2 → r ≠ 3 →
          (T q).factorization r ≤ 1 + B.factorization r}.Finite

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1.H1 := by
  intro peel cof T htwo hs A B
  apply ((Set.finite_singleton 0).union (cof T htwo hs A B)).subset
  intro k hk
  by_cases h : k = 0
  · exact Or.inl h
  right
  obtain ⟨hp, hb, hr⟩ := hk
  have hv := peel T htwo hs k (by omega)
  dsimp only at hv
  rw [hv 2, pow_add] at hb
  have hthree := hr 3 (by decide) (by decide)
  rw [hv 3] at hthree
  have vtwo : (12 : ℕ).factorization 2 = 2 := by
    rw [Nat.factorization_eq_card_pow_dvd_of_lt Nat.prime_two (by decide) (b := 4) (by decide)]
    decide
  have vthree : (12 : ℕ).factorization 3 = 1 := by
    rw [Nat.factorization_eq_card_pow_dvd_of_lt (by decide) (by decide) (b := 3) (by decide)]
    decide
  rw [vthree] at hthree
  refine ⟨hp, by simpa only [vtwo, show (2 : ℕ)^2 = 4 by decide] using hb, by omega, ?_⟩
  intro r hprime hne _
  have hh := hr r hprime hne
  rw [hv r] at hh
  omega

end OMA.R_Erdos1052_erdos_1052_R2_H2_R4_H1_R1_H1_R2
