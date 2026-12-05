import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R4.H2.R1.H2
-- Credit: @bennybuoy

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1

open scoped BigOperators

-- For odd e the quotient is integral. For q at least three and e at
-- least three, q ^ e dominates (1 + q) ^ 2, giving the square bound.
def H1 : Prop :=
  ∀ (T : Finset ℕ) (e : ℕ → ℕ),
    (∀ q ∈ T, 3 ≤ q ∧ 3 ≤ e q ∧ Odd (e q)) →
    (∏ q ∈ T, q ^ e q) ≤ (∏ q ∈ T, ((1 + q ^ e q) / (1 + q))) ^ 2

def H2 : Prop :=
  ∃ B₂ : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R_odd := n.primeFactors.filter
      (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
    let c_odd := ∏ q ∈ R_odd, q ^ n.factorization q
    4 ≤ S.card → 3 ∈ R_odd → 5 ≤ n.factorization 2 →
    (∏ q ∈ R_odd, (1 + q)) ∣ (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) →
    (∏ q ∈ R_odd, (1 + q ^ n.factorization q)).factorization 2 =
      ∑ q ∈ R_odd, (1 + q).factorization 2 →
    225 * (∏ q ∈ R_odd, (1 + q ^ n.factorization q)) ≤ 238 * c_odd →
    (∏ q ∈ R_odd, ((1 + q ^ n.factorization q) / (1 + q))) ≤ B₂

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1.H2 := by
  intro hsize hbound
  obtain ⟨B, hB⟩ := hbound
  refine ⟨B ^ 2, fun n hn hs hthree htwo hd hv ha => ?_⟩
  let T := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q))
  apply (hsize T n.factorization ?_).trans
  · exact Nat.pow_le_pow_left (hB n hn hs hthree htwo hd hv ha) 2
  · intro q hq
    obtain ⟨hp, hne, he, ho⟩ := Finset.mem_filter.mp hq
    have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
    refine ⟨by omega, ?_, ho⟩
    obtain ⟨k, hk⟩ := ho
    omega

end OMA.R_Erdos1052_erdos_1052_R2_H1_R4_H2_R1_H2_R1
