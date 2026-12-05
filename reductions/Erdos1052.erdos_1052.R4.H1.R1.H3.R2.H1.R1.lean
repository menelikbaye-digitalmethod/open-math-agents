import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2

/-! Multiplicative orders distinguish the linear and higher-order prime divisors of a successor. -/

namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1

open scoped Classical

-- A divisor of the balance misses the retained part only if it uses a deleted prime.
def H1 : Prop :=
  ∀ n a : ℕ, n ≠ 0 → a ∣ 2 * n →
    (¬ a ∣ 2 * ∏ r ∈ n.primeFactors.filter (fun r => r = 2 ∨ 2 ≤ n.factorization r),
      r ^ n.factorization r) →
    ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧ p ∣ a

-- The linear factor accounts for sources in the residue class minus one.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧
        Odd (n.factorization q) ∧ p ∣ 1 + q)).card ≤ B

-- Higher orders divide twice the exponent but do not divide the exponent.
def H3 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (n.primeFactors.filter (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧
      ∃ p ∈ n.primeFactors, p ≠ 2 ∧ n.factorization p = 1 ∧
        ∃ d : ℕ, d = orderOf (q : ZMod p) ∧ 2 < d ∧
          d ∣ 2 * n.factorization q ∧ ¬ d ∣ n.factorization q)).card ≤ C

lemma split_order {p q e : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (he : 0 < e)
    (hd : p ∣ 1 + q ^ e) :
    (Odd e ∧ p ∣ 1 + q) ∨
    ∃ d : ℕ, d = orderOf (q : ZMod p) ∧ 2 < d ∧ d ∣ 2 * e ∧ ¬ d ∣ e := by
  let : Fact p.Prime := ⟨hp⟩
  have hz := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast at hz
  have hpow : (q : ZMod p) ^ e = -1 := by linear_combination hz
  have htwo : (2 : ZMod p) ≠ 0 := by
    change ((2 : ℕ) : ZMod p) ≠ 0
    exact fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      ((ZMod.natCast_eq_zero_iff _ _).mp h))
  have hne : (q : ZMod p) ^ e ≠ 1 := by
    intro h
    apply htwo
    linear_combination hpow - h
  have hnd : ¬ orderOf (q : ZMod p) ∣ e := fun h => hne (by obtain ⟨k, rfl⟩ := h; rw [pow_mul, pow_orderOf_eq_one, one_pow])
  have hdbl : orderOf (q : ZMod p) ∣ 2 * e := by
    apply orderOf_dvd_of_pow_eq_one
    rw [mul_comm, pow_mul, hpow]
    norm_num
  by_cases h : 2 < orderOf (q : ZMod p)
  · exact Or.inr ⟨_, rfl, h, hdbl, hnd⟩
  · have hd2 : orderOf (q : ZMod p) = 2 := by
      rcases Nat.lt_or_ge (orderOf (q : ZMod p)) 2 with hh | hh
      · interval_cases k : orderOf (q : ZMod p) <;> simp_all
      · omega
    rw [hd2] at hnd
    have ho : Odd e := ⟨e / 2, by omega⟩
    have hsq := pow_orderOf_eq_one (q : ZMod p)
    rw [hd2] at hsq
    left
    refine ⟨ho, (ZMod.natCast_eq_zero_iff _ _).mp ?_⟩
    obtain ⟨k, rfl⟩ := ho
    rw [pow_succ, pow_mul, hsq, one_pow, one_mul] at hpow
    push_cast
    rw [hpow]
    simp

theorem main : H1 → H2 → H3 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2.H1 := by
  intro hw
  rintro ⟨B, hB⟩ ⟨C, hC⟩
  refine ⟨B + C, fun n hn => ?_⟩
  apply le_trans _ (Nat.add_le_add (hB n hn) (hC n hn))
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro q hq
  obtain ⟨hm, hodd, he, hf⟩ := Finset.mem_filter.mp hq
  have hd : 1 + q ^ n.factorization q ∣ 2 * n := by
    rw [← OMA.R_Erdos1052_erdos_1052_R4.balance_eq hn]
    exact Finset.dvd_prod_of_mem _ hm
  obtain ⟨p, hp, hp2, hs, hd⟩ := hw n _ hn.2.ne' hd hf
  rcases split_order (Nat.prime_of_mem_primeFactors hp) hp2 (by omega) hd with h | h
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hm, hodd, he, p, hp, hp2, hs, h⟩)
  · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hm, hodd, he, p, hp, hp2, hs, h⟩)

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H3_R2_H1_R1
