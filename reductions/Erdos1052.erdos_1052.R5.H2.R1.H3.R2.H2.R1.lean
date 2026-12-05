import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1

/-- The uniformity question for the number of distinct prime divisors. -/
def H1 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → n.primeFactors.card ≤ k

/-- At fixed length, the product equation bounds the entries of any tuple.
Sorting the entries turns distinct solutions into an antichain for the
coordinatewise order, since each factor ratio decreases strictly. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ B : ℕ, ∀ S : Finset ℕ, S.card ≤ k → ∀ x : ℕ → ℕ,
    (∀ p ∈ S, 0 < x p) →
    (∏ p ∈ S, (1 + x p)) = 2 * (∏ p ∈ S, x p) →
    ∀ p ∈ S, x p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2.H2 := by
  rintro ⟨k, hk⟩ h
  obtain ⟨B, hB⟩ := h k
  refine ⟨B, ?_⟩
  intro n hn ha q _ _ _ _
  have hn0 := hn.2.ne'
  have hprod := OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2.upw1052_formula n hn
  have hb := hB n.primeFactors (hk n hn) (fun p => p ^ n.factorization p)
    (fun p hp => pow_pos (Nat.mem_primeFactors.mp hp).1.pos _) (by
      rw [← Nat.prod_primeFactors_pow_factorization hn0]
      exact hprod)
  have hd : 2 ∣ n := dvd_trans (dvd_pow_self 2 (by omega : padicValNat 2 n ≠ 0))
    (pow_padicValNat_dvd (p := 2) (n := n))
  have hb2 := hb 2 (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, hn0⟩)
  rw [Nat.factorization_def n Nat.prime_two] at hb2
  have := Nat.lt_two_pow_self (n := padicValNat 2 n)
  omega

end OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R2_H2_R1
