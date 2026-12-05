import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2

/- Bound the number of bases outside the forced prime divisors. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    (n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors).card ≤ C

/- Only odd exponents can propagate a deep congruence to minus one. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n P : ℕ, Erdos1052.IsUnitaryPerfect n → P ∈ n.primeFactors →
    (∀ q ∈ n.primeFactors, q ≤ P) → P ∣ 2 ^ padicValNat 2 n + 1 →
    ∀ p ∈ n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors,
      Odd (n.factorization p) → padicValNat 2 (p + 1) ≤ D

/- For odd exponents the alternating geometric quotient is odd.
For positive even exponents an odd base gives a square congruent to one
modulo four, while an even base contributes zero valuation. -/
def H3 : Prop :=
  ∀ p e : ℕ, 0 < e → padicValNat 2 (p ^ e + 1) ≤
    if Odd e then padicValNat 2 (p + 1) else 1

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3.H3 := by
  rintro ⟨C, hC⟩ ⟨D, hD⟩ hpow
  refine ⟨C * (D + 1), ?_⟩
  intro n P hn hP hm hd
  let S := n.primeFactors \ (2 ^ padicValNat 2 n + 1).primeFactors
  have hc : S.card ≤ C := hC n P hn hP hm hd
  change (∑ p ∈ S, _) ≤ _
  calc
    _ ≤ ∑ _p ∈ S, (D + 1) := by
      apply Finset.sum_le_sum
      intro p hp
      have hmem : p ∈ n.primeFactors := (Finset.mem_sdiff.mp hp).1
      have he : 0 < n.factorization p := by
        exact Nat.pos_of_ne_zero (by simpa [← Nat.support_factorization] using hmem)
      have hv := hpow p (n.factorization p) he
      by_cases ho : Odd (n.factorization p)
      · rw [if_pos ho] at hv
        exact hv.trans ((hD n P hn hP hm hd p hp ho).trans (Nat.le_succ D))
      · rw [if_neg ho] at hv
        omega
    _ = S.card * (D + 1) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ hc

end OMA.R_Erdos1052_erdos_1052_R3_H2_R14_H2_R3_H3_R2
