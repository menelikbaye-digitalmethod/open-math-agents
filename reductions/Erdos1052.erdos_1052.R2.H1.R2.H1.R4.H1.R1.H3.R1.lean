import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H3_R1

-- Bound the power of two dividing the least exponent giving minus one.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ 1 + 2 ^ n.factorization 2 →
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ q ∣ 1 + r ^ n.factorization r) →
      ∀ d : ℕ, q ∣ 1 + 2 ^ d → (∀ e < d, ¬ q ∣ 1 + 2 ^ e) →
        2 ^ d.factorization 2 ≤ A

-- Bound the odd part of the least exponent giving minus one.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    ∀ q ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1),
      (∀ t ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), t ≤ q) →
      q ∣ 1 + 2 ^ n.factorization 2 →
      (∃ r ∈ n.primeFactors, r ≠ 2 ∧ q ∣ 1 + r ^ n.factorization r) →
      ∀ d : ℕ, q ∣ 1 + 2 ^ d → (∀ e < d, ¬ q ∣ 1 + 2 ^ e) →
        d / (2 ^ d.factorization 2) ≤ A

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1.H3 := by
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨1 + 2 ^ (B * C), ?_⟩
  intro n hn hc q hq hm ha hr
  have hex : ∃ d : ℕ, q ∣ 1 + 2 ^ d := ⟨_, ha⟩
  let d := Nat.find hex
  have hd : q ∣ 1 + 2 ^ d := Nat.find_spec hex
  have hmin : ∀ e < d, ¬ q ∣ 1 + 2 ^ e := fun _ he => Nat.find_min hex he
  have hpow := hB n hn hc q hq hm ha hr d hd hmin
  have hodd := hC n hn hc q hq hm ha hr d hd hmin
  have hmul := Nat.mul_le_mul hpow hodd
  have hle : d ≤ B * C := by
    simpa only [show 2 ^ d.factorization 2 * (d / 2 ^ d.factorization 2) = d from
      Nat.ordProj_mul_ordCompl_eq_self d 2] using hmul
  exact (Nat.le_of_dvd (by positivity) hd).trans
    (Nat.add_le_add_left (Nat.pow_le_pow_right (by decide) hle) 1)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R2_H1_R4_H1_R1_H3_R1
