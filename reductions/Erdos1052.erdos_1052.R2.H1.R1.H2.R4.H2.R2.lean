import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4

-- Reduction Erdos1052.erdos_1052.R2.H1.R1.H2.R4.H2.R2 of step Erdos1052.erdos_1052.R2.H1.R1.H2.R4.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2

def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    ∀ p ∈ S, ∀ q : ℕ, q.Prime → q ∣ c → q ∣ ordCompl[2] (p + 1) → q ≤ K

def H2 : Prop :=
  ∀ q : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let c := ∏ p ∈ R, p ^ n.factorization p
    let T := S.filter (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1)))
    4 ≤ S.card → 2 ≤ R.card → 5 ≤ n.factorization 2 →
    q.Prime → ∀ k : ℕ, q ^ k ∣ c → q ^ k ∣ ∏ p ∈ T, ordCompl[2] (p + 1) →
      q ^ k ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4.H2 := by
  rintro ⟨K, hK⟩ h
  choose B hB using h
  refine ⟨∏ q ∈ Finset.range (K + 1), (B q + 1), ?_⟩
  intro n hn S R c hS hR ha
  let T := S.filter (fun p => ¬ Nat.Coprime c (ordCompl[2] (p + 1)))
  let P := ∏ p ∈ T, ordCompl[2] (p + 1)
  let d := Nat.gcd c P
  have hc : c ≠ 0 := Finset.prod_ne_zero_iff.mpr fun p hp =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero
  have hd : d ≠ 0 := (Nat.gcd_pos_of_pos_left P (Nat.pos_of_ne_zero hc)).ne'
  have sub : d.primeFactors ⊆ Finset.range (K + 1) := by
    intro q hq
    have prime := Nat.prime_of_mem_primeFactors hq
    have dvd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hp, hqp⟩ := (prime.prime.dvd_finsetProd_iff _).mp
      (show q ∣ ∏ p ∈ T, ordCompl[2] (p + 1) from dvd.trans (Nat.gcd_dvd_right c P))
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hK n hn hS hR ha p
      (Finset.mem_filter.mp hp).1 q prime (dvd.trans (Nat.gcd_dvd_left c P)) hqp))
  change d ≤ _
  calc
    d = ∏ q ∈ d.primeFactors, q ^ d.factorization q :=
      (OMA.R_Erdos1052_erdos_1052_R2.prod_primeFactors_pow_self hd).symm
    _ ≤ ∏ q ∈ d.primeFactors, (B q + 1) := by
      apply Finset.prod_le_prod'
      intro q hq
      have dvd := Nat.ordProj_dvd d q
      exact (hB q n hn hS hR ha (Nat.prime_of_mem_primeFactors hq) _
        (dvd.trans (Nat.gcd_dvd_left c P)) (dvd.trans (Nat.gcd_dvd_right c P))).trans
          (Nat.le_succ _)
    _ ≤ _ := Finset.prod_le_prod_of_subset_of_one_le' sub (fun _ _ _ => by omega)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H2_R4_H2_R2
