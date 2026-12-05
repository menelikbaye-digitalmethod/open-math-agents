import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1

-- Local lifting of the exponent, including the vanishing cases.
def H1 : Prop :=
  ∀ q e : ℕ, 0 < e →
    (1 + q ^ e).factorization 3 =
      if q % 3 = 2 ∧ Odd e then (q + 1).factorization 3 + e.factorization 3 else 0

-- Number of prime powers contributing a factor of three.
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q % 3 = 2 ∧ Odd (n.factorization q))).card ≤ C

-- Depth of the two congruences at an individual contributing prime power.
def H3 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q % 3 = 2 → Odd (n.factorization q) →
      (q + 1).factorization 3 + (n.factorization q).factorization 3 ≤ D

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3.H1 := by
  rintro hlift ⟨C, hc⟩ ⟨D, hd⟩
  refine ⟨C * D, fun n hn => ?_⟩
  have h := congrArg (fun m : ℕ => m.factorization 3)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (3 : ℕ) ∣ 2), zero_add] at h
  rw [← h]
  calc
    _ ≤ ∑ q ∈ n.primeFactors, (if q % 3 = 2 ∧ Odd (n.factorization q) then D else 0) := by
      apply Finset.sum_le_sum
      intro q hq
      have he := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
        hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
      rw [hlift q _ he]
      split_ifs with hcong
      · exact hd n hn q hq hcong.1 hcong.2
      · exact le_rfl
    _ ≤ C * D := by
      rw [← Finset.sum_filter]
      simpa using Nat.mul_le_mul_right D (hc n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R3_H1_R1
