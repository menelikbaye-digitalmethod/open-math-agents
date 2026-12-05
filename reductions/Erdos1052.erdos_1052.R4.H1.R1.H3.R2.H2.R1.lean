import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2

/-! Group the simple odd prime divisors of a component successor by the
multiplicative order of its base modulo each prime. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1

/-- Bound the divisor count of twice the exponent of a repeated odd component. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      (2 * n.factorization q).divisors.card ≤ K

/-- Bound the number of simple odd prime components with a given order
of the base, for each order dividing twice the exponent. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
      ∀ d ∈ (2 * n.factorization q).divisors,
        (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1 ∧
          orderOf (q : ZMod p) = d)).card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨B, hB⟩
  refine ⟨K * B, fun n hn q hq ho he => ?_⟩
  let a := 1 + q ^ n.factorization q
  have ha : a ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem (fun r => 1 + r ^ n.factorization r) hq
  let D := (2 * n.factorization q).divisors
  let F := fun d : ℕ => n.primeFactors.filter (fun p => p ≠ 2 ∧
    n.factorization p = 1 ∧ orderOf (q : ZMod p) = d)
  apply le_trans (Finset.card_le_card (t := D.biUnion F) ?_)
  · exact (Finset.card_biUnion_le_card_mul D F B (hB n hn q hq ho he)).trans
      (Nat.mul_le_mul_right B (hK n hn q hq ho he))
  · intro p h
    obtain ⟨hp, hodd, hval, hc⟩ := Finset.mem_filter.mp h
    obtain ⟨hprime, hd, _⟩ := Nat.mem_primeFactors.mp hp
    have hs := (OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2.simple_prime_in_factor
      hn.2.ne' ha hprime hodd hd).mpr ⟨hval, hc⟩
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    change ((1 + q ^ n.factorization q : ℕ) : ZMod p) = 0 at hz
    push_cast at hz
    have hm : (q : ZMod p) ^ n.factorization q = -1 := by linear_combination hz
    have hpow : (q : ZMod p) ^ (2 * n.factorization q) = 1 := by
      rw [Nat.mul_comm, pow_mul, hm]
      ring
    apply Finset.mem_biUnion.mpr
    refine ⟨_, Nat.mem_divisors.mpr ⟨orderOf_dvd_of_pow_eq_one hpow, by omega⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
      ⟨hprime, (hprime.dvd_iff_one_le_factorization hn.2.ne').mpr (by omega), hn.2.ne'⟩,
      hodd, hs, rfl⟩

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H2_R1
