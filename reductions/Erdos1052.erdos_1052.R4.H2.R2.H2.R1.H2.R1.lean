import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1

-- Reduction Erdos1052.erdos_1052.R4.H2.R2.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R4.H2.R2.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1

open scoped BigOperators

-- Bound the number of prime powers contributing a factor of five.
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun p => 5 ∣ 1 + p ^ n.factorization p)).card ≤ C

-- Exclude a single sufficiently deep congruence for every individual prime power.
def H2 : Prop :=
  ∃ k : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ p ∈ n.primeFactors, ¬ 5 ^ k ∣ 1 + p ^ n.factorization p

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1.H2 := by
  rintro ⟨C, hc⟩ ⟨k, hk⟩
  refine ⟨C * k, fun n hn => ?_⟩
  let f := fun p : ℕ => 1 + p ^ n.factorization p
  let S := n.primeFactors.filter (fun p => 5 ∣ f p)
  have hbal := congrArg (fun m : ℕ => m.factorization 5)
    (OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn)
  rw [Nat.factorization_prod (fun _ _ => by positivity), Finsupp.finsetSum_apply,
    Nat.factorization_mul (by decide : (2 : ℕ) ≠ 0) hn.2.ne', Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ (5 : ℕ) ∣ 2), zero_add] at hbal
  calc
    n.factorization 5 = ∑ p ∈ n.primeFactors, (f p).factorization 5 := hbal.symm
    _ = ∑ p ∈ S, (f p).factorization 5 := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro p hp hout
      apply Nat.factorization_eq_zero_of_not_dvd
      exact fun hd => hout (Finset.mem_filter.mpr ⟨hp, hd⟩)
    _ ≤ ∑ _p ∈ S, k := by
      apply Finset.sum_le_sum
      intro p hp
      have h := hk n hn p (Finset.mem_filter.mp hp).1
      have hprime : Nat.Prime 5 := by decide
      have hpos : f p ≠ 0 := by dsimp [f]; positivity
      exact Nat.le_of_lt (lt_of_not_ge fun hle =>
        h ((hprime.pow_dvd_iff_le_factorization hpos).mpr hle))
    _ = S.card * k := by simp
    _ ≤ C * k := Nat.mul_le_mul_right k (hc n hn)

end OMA.R_Erdos1052_erdos_1052_R4_H2_R2_H2_R1_H2_R1
