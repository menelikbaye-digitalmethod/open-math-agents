import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1

/-! Bound the largest prime factor by tracking which component sum supplies it. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H1_R1

open OMA.R_Erdos1052_erdos_1052_R1

/-- Uniform smoothness of the component sum at two. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    Odd (n.factorization 2) → ¬ 3 ∣ n.factorization 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    ∀ p : ℕ, p.Prime → p ∣ 1 + 2 ^ n.factorization 2 → p ≤ B

/-- Bound the larger prime divisors supplied by repeated odd prime powers. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) → n.factorization 3 = 1 →
    Odd (n.factorization 2) → ¬ 3 ∣ n.factorization 2 →
    (∀ r ∈ n.primeFactors, r ≠ 2 → ¬ 3 ∣ 1 + r ^ n.factorization r) →
    ∀ q ∈ n.primeFactors, q ≠ 2 → 2 ≤ n.factorization q →
    ∀ p : ℕ, p.Prime → q < p → p ∣ 1 + q ^ n.factorization q → p ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1.H1 := by
  classical
  rintro ⟨A, hA⟩ ⟨B, hB⟩
  let M := max 3 (max A B)
  refine ⟨M + 1, ?_⟩
  intro n hn hs h3 ho ha hu
  have hsub : n.primeFactors ⊆ Finset.range (M + 1) := by
    intro r hr
    let P := n.primeFactors.max' ⟨r, hr⟩
    have hP : P ∈ n.primeFactors := Finset.max'_mem _ _
    have hle (q) (hq : q ∈ n.primeFactors) : q ≤ P := Finset.le_max' _ q hq
    have hp := Nat.prime_of_mem_primeFactors hP
    suffices P ≤ M by
      exact Finset.mem_range.mpr (by have := hle r hr; omega)
    by_cases small : P ≤ 3
    · exact small.trans (le_max_left _ _)
    have hd : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
      rw [prod_eq_two_mul hn]
      exact (Nat.dvd_of_mem_primeFactors hP).mul_left _
    obtain ⟨q, hq, hdq⟩ := (hp.prime.dvd_finsetProd_iff _).mp hd
    by_cases ht : q = 2
    · subst q
      exact (hA n hn hs h3 ho ha hu P hp hdq).trans
        ((le_max_left A B).trans (le_max_right _ _))
    have he := (Nat.prime_of_mem_primeFactors hq).factorization_pos_of_dvd
      hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
    have hlt : q < P := by
      apply lt_of_le_of_ne (hle q hq)
      rintro rfl
      have hpow : P ∣ P ^ n.factorization P := dvd_pow_self _ (by omega)
      exact hp.not_dvd_one ((Nat.dvd_add_left hpow).mp hdq)
    have he2 : 2 ≤ n.factorization q := by
      by_contra! h
      have he1 : n.factorization q = 1 := by omega
      rw [he1, pow_one] at hdq
      have hbound := Nat.le_of_dvd (by omega : 0 < 1 + q) hdq
      have heq : P = 1 + q := by omega
      have hodd := (Nat.prime_of_mem_primeFactors hq).odd_of_ne_two ht
      have hpodd := hp.odd_of_ne_two (by omega)
      obtain ⟨i, hi⟩ := hodd
      obtain ⟨j, hj⟩ := hpodd
      omega
    exact (hB n hn hs h3 ho ha hu q hq ht he2 P hp hlt hdq).trans
      ((le_max_right A B).trans (le_max_right _ _))
  simpa using Finset.card_le_card hsub

end OMA.R_Erdos1052_erdos_1052_R1_H2_R5_H2_R1_H1_R1
