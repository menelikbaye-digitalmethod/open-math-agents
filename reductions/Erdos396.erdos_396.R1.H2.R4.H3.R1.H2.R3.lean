import OMAReductions.R_Erdos396_erdos_396_R1_H2_R4_H3_R1

-- Reduction Erdos396.erdos_396.R1.H2.R4.H3.R1.H2.R3 of step Erdos396.erdos_396.R1.H2.R4.H3.R1.H2
-- Credit: @Alewawa

namespace OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R3

/-- A bounded offset below an aligned multiple supplies the valuation at each small prime. -/
def H1 : Prop :=
  ∀ K n r p : ℕ, 0 < r → r ≤ K → p.Prime → p ≤ K →
    (2 * K).factorial ^ 2 ∣ n + r →
    n.factorization p ≤ n.centralBinom.factorization p

/-- Find an aligned block with sufficient digit-sum drop at its large prime factors. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ a : ℕ, (2 * K).factorial ^ 2 ∣ a + K + 1 ∧
    ∀ j < K, ∀ p : ℕ, p.Prime → K < p →
      let n := a + 1 + j
      p ∣ n → (p - 1) * n.factorization p ≤
        (p.digits n).sum + (p.digits n).sum - (p.digits (2 * n)).sum

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1.H2 := by
  intro hsmall hlarge K
  obtain ⟨a, halign, hdigits⟩ := hlarge K
  refine ⟨a, fun j hj => ?_⟩
  let n := a + 1 + j
  have hn : n ≠ 0 := by dsimp [n]; omega
  apply (Nat.factorization_le_iff_dvd hn (Nat.centralBinom_ne_zero n)).mp
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p ≤ K
    · apply hsmall K n (K - j) p (by omega) (Nat.sub_le _ _) hp hpk
      simpa only [show n + (K - j) = a + K + 1 by dsimp [n]; omega] using halign
    · by_cases hpn : p ∣ n
      · have : Fact p.Prime := ⟨hp⟩
        have hcarry := sub_one_mul_padicValNat_choose_eq_sub_sum_digits'
          (p := p) (n := n) (k := n)
        rw [← two_mul, ← Nat.centralBinom_eq_two_mul_choose,
          ← Nat.factorization_def _ hp] at hcarry
        have h := hdigits j hj p hp (lt_of_not_ge hpk) hpn
        change (p - 1) * n.factorization p ≤
          (p.digits n).sum + (p.digits n).sum - (p.digits (2 * n)).sum at h
        rw [← hcarry] at h
        exact Nat.le_of_mul_le_mul_left h (Nat.sub_pos_of_lt hp.one_lt)
      · simp [Nat.factorization_eq_zero_of_not_dvd hpn]
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end OMA.R_Erdos396_erdos_396_R1_H2_R4_H3_R1_H2_R3
