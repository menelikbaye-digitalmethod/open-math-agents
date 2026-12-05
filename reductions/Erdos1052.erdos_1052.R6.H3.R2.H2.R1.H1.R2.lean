import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1

/-! The largest odd prime divisor must divide the Euler factor at two or at a repeated odd prime. -/
namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R2

-- Prime divisors supplied by the Euler factor at two.
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    ∀ q : ℕ, q.Prime → q ∣ 1 + 2 ^ padicValNat 2 n → q ≤ B

-- Odd prime divisors supplied by Euler factors at repeated odd primes.
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    50 ≤ padicValNat 2 n → padicValNat 2 n % 20 = 10 →
    (∀ p ∈ n.primeFactors, p ≠ 2 → p ^ n.factorization p % 3 = 1) →
    25 ∣ n → 41 ^ 2 ∣ n →
    ∀ p ∈ n.primeFactors, p ≠ 2 → 2 ≤ n.factorization p →
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ 1 + p ^ n.factorization p → q ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1.H1 := by
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let M := max 2 (max A B)
  refine ⟨M + 1, ?_⟩
  intro n hn ha hr hm h25 h41
  apply le_trans (Finset.card_le_card (t := Finset.range (M + 1)) ?_) (by simp)
  intro r hmem
  let q := n.primeFactors.max' ⟨r, hmem⟩
  have hq : q ∈ n.primeFactors := Finset.max'_mem _ _
  have hmax : ∀ p ∈ n.primeFactors, p ≤ q := fun p hp => Finset.le_max' _ p hp
  have prime := Nat.prime_of_mem_primeFactors hq
  suffices q ≤ M by exact Finset.mem_range.mpr (by have := hmax r hmem; omega)
  by_cases small : q = 2
  · simp [small, M]
  have hd := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) 2
  rw [← OMA.R_Erdos1052_erdos_1052_R6_H3_R2.prod_eq_two_mul hn] at hd
  obtain ⟨p, hp, hdiv⟩ := (prime.prime.dvd_finsetProd_iff _).mp hd
  change q ∣ 1 + p ^ n.factorization p at hdiv
  by_cases two : p = 2
  · subst p
    rw [Nat.factorization_def n Nat.prime_two] at hdiv
    exact (hA n hn ha hr hm h25 h41 q prime hdiv).trans
      ((le_max_left A B).trans (le_max_right 2 _))
  by_cases rep : 2 ≤ n.factorization p
  · exact (hB n hn ha hr hm h25 h41 p hp two rep q prime small hdiv).trans
      ((le_max_right A B).trans (le_max_right 2 _))
  have pp := Nat.prime_of_mem_primeFactors hp
  have pos := pp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
  rw [show n.factorization p = 1 by omega, pow_one] at hdiv
  have bound := Nat.le_of_dvd (by omega : 0 < 1 + p) hdiv
  have lower := hmax p hp
  have po := Nat.odd_iff.mp (pp.odd_of_ne_two two)
  have qo := Nat.odd_iff.mp (prime.odd_of_ne_two small)
  have eq : q = p := by omega
  subst p
  have one : q ∣ 1 := (Nat.dvd_add_iff_left (dvd_refl q)).mpr hdiv
  exact (prime.not_dvd_one one).elim

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H2_R1_H1_R2
