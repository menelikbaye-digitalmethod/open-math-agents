import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul card_primeFactors_le)

/-- Bound the indices of Fermat numbers dividing the unitary divisor product. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → q ∈ n.primeFactors →
    p ^ 2 ∣ 1 + q ^ n.factorization q →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    ∀ b : ℕ, 2 ^ (2 ^ b) + 1 ∣ 2 * n → b ≤ B

/-- Bound odd exponents whose alternating geometric cofactor divides the product. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n p q : ℕ, Erdos1052.IsUnitaryPerfect n → p ∈ n.primeFactors → p ≠ 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → p ≤ r) → q ∈ n.primeFactors →
    p ^ 2 ∣ 1 + q ^ n.factorization q →
    (∀ r ∈ n.primeFactors, r ≠ q → ¬ p ∣ 1 + r ^ n.factorization r) →
    ∀ x m : ℕ, 2 ≤ x → Odd m → (x ^ m + 1) / (x + 1) ∣ 2 * n → m ≤ M

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1.H1 := by
  rintro ⟨B, hB⟩ ⟨M, hM⟩
  refine ⟨2 ^ B * M + 2, ?_⟩
  intro n p q hn hp hp2 hmin hq hsq hrest
  apply (card_primeFactors_le hn).trans
  apply Nat.add_le_add_right
  by_cases ha : padicValNat 2 n = 0
  · simp [ha]
  obtain ⟨b, m, hm, he⟩ := Nat.exists_eq_two_pow_mul_odd ha
  have hf := Nat.factorization_def n Nat.prime_two
  have htwo : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff, hf]
    exact ha
  have hd : 1 + 2 ^ n.factorization 2 ∣ 2 * n := by
    rw [← prod_eq_two_mul hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) htwo
  rw [hf, he, pow_mul, add_comm] at hd
  let x : ℕ := 2 ^ (2 ^ b)
  have hx : 2 ≤ x := by dsimp [x]; exact Nat.le_self_pow (by positivity) _
  have hdiv : x + 1 ∣ x ^ m + 1 := by
    simpa using hm.nat_add_dvd_pow_add_pow x 1
  have hb := hB n p q hn hp hp2 hmin hq hsq hrest b (hdiv.trans hd)
  have hl := hM n p q hn hp hp2 hmin hq hsq hrest x m hx hm
    ((Nat.div_dvd_of_dvd hdiv).trans hd)
  rw [he]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) hb) hl

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H3_R1_H1_R1
