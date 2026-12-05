import OMAReductions.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1

/-! Split the component sum using the odd part of the exponent. -/

namespace OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → B < padicValNat 2 n →
    ∀ q ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ q) →
    ∀ p ∈ n.primeFactors.erase 2, p < q → ∀ t m : ℕ, Odd m →
    n.factorization p = 2 ^ t * m → 2 ≤ n.factorization p →
    q ∣ p ^ (2 ^ t) + 1 → q ≤ 2 * padicValNat 2 n

def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → B < padicValNat 2 n →
    ∀ q ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ q) →
    ∀ p ∈ n.primeFactors.erase 2, p < q → ∀ t m : ℕ, Odd m →
    n.factorization p = 2 ^ t * m → 2 ≤ n.factorization p →
    q ∣ ((p ^ (2 ^ t)) ^ m + 1) / (p ^ (2 ^ t) + 1) → q ≤ 2 * padicValNat 2 n

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1.H2 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  refine ⟨max A B, ?_⟩
  intro n hn hab q hq hmax hlarge p hp hlt he hd
  have hprime := Nat.prime_of_mem_primeFactors hq
  let : Fact q.Prime := ⟨hprime⟩
  let e := n.factorization p
  let t := e.factorization 2
  let m := e / (2 ^ t)
  have hfac : e = 2 ^ t * m := (Nat.ordProj_mul_ordCompl_eq_self e 2).symm
  have hm : Odd m := Nat.coprime_two_left.mp (Nat.coprime_ordCompl Nat.prime_two (by dsimp [e]; omega))
  have hs : ((p : ZMod q) ^ e) ^ 2 = 1 := by
    rw [← pow_mul, mul_comm e]
    exact orderOf_dvd_iff_pow_eq_one.mp hd
  rcases sq_eq_one_iff.mp hs with h | h
  · exact orderOf_dvd_of_pow_eq_one h
  have hz : ((p ^ e + 1 : ℕ) : ZMod q) = 0 := by push_cast; rw [h]; simp
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz
  rw [hfac, pow_mul] at hdiv
  let x := p ^ (2 ^ t)
  have hbase : x + 1 ∣ x ^ m + 1 := by
    simpa using (hm.nat_add_dvd_pow_add_pow (x := x) (y := 1))
  have hprod : q ∣ (x ^ m + 1) / (x + 1) * (x + 1) := by
    rwa [Nat.div_mul_cancel hbase]
  rcases hprime.dvd_mul.mp hprod with hc | hb
  · exact (Nat.not_le_of_gt hlarge (hB n hn (lt_of_le_of_lt (le_max_right _ _) hab)
      q hq hmax p hp hlt t m hm hfac he hc)).elim
  · exact (Nat.not_le_of_gt hlarge (hA n hn (lt_of_le_of_lt (le_max_left _ _) hab)
      q hq hmax p hp hlt t m hm hfac he hb)).elim

end OMA.R_Erdos1052_erdos_1052_R5_H2_R1_H3_R1_H2_R1
