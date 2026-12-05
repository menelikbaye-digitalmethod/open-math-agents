import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1

/-! Odd multiplicity in the unitary divisor product detects a prime in either
the linear factor or the complementary factor of a prime-power successor. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H1_R2

/-- Control the odd-multiplicity prime divisors of the linear factors. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q ∈ n.primeFactors, Odd (n.factorization q) →
    ∀ p : ℕ, p % 12 = 7 → Odd ((q + 1).factorization p) → padicValNat 2 (p + 1) ≤ B

/-- Control the odd-multiplicity prime divisors of the complementary factors. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q ∈ n.primeFactors, Odd (n.factorization q) →
    ∀ p : ℕ, p % 12 = 7 →
      Odd (((1 + q ^ n.factorization q) / (q + 1)).factorization p) →
      padicValNat 2 (p + 1) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1.H1 := by
  rintro ⟨A, ha⟩ ⟨B, hb⟩
  refine ⟨max A B, ?_⟩
  intro n hn h3 h5 p hp hm he
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hp2 : 2 ≠ p := by omega
  let f := fun q : ℕ => 1 + q ^ n.factorization q
  have hf (q : ℕ) : f q ≠ 0 := by dsimp [f]; omega
  have hprod : ∏ q ∈ n.primeFactors, f q = 2 * n :=
    OMA.R_Erdos1052_erdos_1052_R6_H3_R2.prod_eq_two_mul hn
  have hsum : ∑ q ∈ n.primeFactors, (f q).factorization p = n.factorization p := by
    rw [← Nat.factorization_prod_apply (fun q _ => hf q), hprod,
      Nat.factorization_mul (by decide) hn.2.ne', Finsupp.add_apply,
      Nat.prime_two.factorization, Finsupp.single_apply]
    simp [hp2]
  have hex : ∃ q ∈ n.primeFactors, Odd ((f q).factorization p) := by
    by_contra! h
    apply (Nat.not_even_iff_odd.mpr he)
    rw [← hsum]
    apply even_iff_two_dvd.mpr
    exact Finset.dvd_sum fun q hq => even_iff_two_dvd.mp (Nat.not_odd_iff_even.mp (h q hq))
  obtain ⟨q, hq, hv⟩ := hex
  have hd : p ∣ f q := by
    by_contra h
    simp [Nat.factorization_eq_zero_of_not_dvd h] at hv
  have ho : Odd (n.factorization q) := by
    let : Fact p.Prime := ⟨hprime⟩
    by_contra h
    obtain ⟨j, hj⟩ := Nat.not_odd_iff_even.mp h
    change p ∣ 1 + q ^ n.factorization q at hd
    have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at hz
    rw [hj, pow_add] at hz
    apply ZMod.exists_sq_eq_neg_one_iff.mp _ (by omega : p % 4 = 3)
    exact ⟨(q : ZMod p) ^ j, by linear_combination -hz⟩
  have hlin : q + 1 ∣ f q := by
    simpa [f, add_comm] using ho.nat_add_dvd_pow_add_pow q 1
  have hsplit := Nat.div_mul_cancel hlin
  have hnon : f q / (q + 1) ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hsplit
    exact hf q hsplit.symm
  rw [← hsplit, Nat.factorization_mul hnon (by omega), Finsupp.add_apply] at hv
  rcases Nat.even_or_odd ((q + 1).factorization p) with hl | hl
  · have hc : Odd ((f q / (q + 1)).factorization p) := by
      rw [Nat.odd_iff] at hv ⊢
      rw [Nat.even_iff] at hl
      omega
    exact (hb n hn h3 h5 q hq ho p hm hc).trans (le_max_right _ _)
  · exact (ha n hn h3 h5 q hq ho p hm hl).trans (le_max_left _ _)

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H1_R2
