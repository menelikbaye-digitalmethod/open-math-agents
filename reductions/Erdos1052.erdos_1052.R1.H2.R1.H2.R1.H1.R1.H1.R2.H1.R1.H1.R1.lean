import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1
import Mathlib

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1

-- In this branch the largest prime is supplied by the component at 2.
/-- Bound the number of distinct prime factors when the largest divides the binary component plus one. -/
def H1 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ 1783 ∣ p+1 ∧ 131941 ≤ p) → 
    ∀ P ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ P) → 131941 ≤ P →
    P ∣ 2 ^ n.factorization 2 + 1 → n.primeFactors.card ≤ K

/-- Bound the number of distinct prime factors when a repeated smaller odd prime supplies the largest. -/
def H2 : Prop := ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ padicValNat 2 n → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ padicValNat 2 n + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ padicValNat 2 n → padicValNat 2 n % 64 ≠ 32 →
    31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 152 → q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31) →
    223 ∣ n →
    ((1783 ∈ n.primeFactors ∧ 223 ∣ 1783^n.factorization 1783+1 ∧
      Odd (n.factorization 1783) ∧ ¬ 223 ∣ n.factorization 1783)) →
    (∃ p ∈ n.primeFactors, 1783 ∣ p^n.factorization p+1 ∧ Odd (n.factorization p) ∧
      ¬ 1783 ∣ n.factorization p ∧ p % 3 = 1 ∧ 1783 ∣ p+1 ∧ 131941 ≤ p) → 
    ∀ P ∈ n.primeFactors, (∀ r ∈ n.primeFactors, r ≤ P) → 131941 ≤ P →
    (∃ q ∈ S, q + 1 < P ∧ P ∣ q ^ n.factorization q + 1) → n.primeFactors.card ≤ K

theorem valuation_bound_of_card (K : ℕ) :
    ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
      n.primeFactors.card ≤ K → padicValNat 2 n ≤ A := by
  let U : Set ℕ := ⋃ k ∈ Set.Iic K, {n : ℕ | Erdos1052.IsUnitaryPerfect n ∧ n.primeFactors.card = k}
  have hU : U.Finite := (Set.finite_Iic K).biUnion fun k _ =>
    OMA.R_Erdos1052_erdos_1052_R1.finite_card_primeFactors k
  obtain ⟨A, hA⟩ := (hU.image (padicValNat 2)).bddAbove
  refine ⟨A, ?_⟩
  intro n hn hk
  apply hA
  refine ⟨n, ?_, rfl⟩
  exact Set.mem_biUnion (x := n.primeFactors.card) (Set.mem_Iic.mpr hk) ⟨hn, rfl⟩

theorem largest_source {n P : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ q, q ∈ S ↔ q.Prime ∧ q ≠ 2 ∧ q ^ 2 ∣ n)
    (hP : P ∈ n.primeFactors) (hmax : ∀ r ∈ n.primeFactors, r ≤ P) (hbig : 2 < P) :
    P ∣ 2 ^ n.factorization 2 + 1 ∨
      ∃ q ∈ S, q + 1 < P ∧ P ∣ q ^ n.factorization q + 1 := by
  have pp := Nat.prime_of_mem_primeFactors hP
  have hpfull : P ∣ ∏ q ∈ n.primeFactors, (1 + q ^ n.factorization q) := by
    rw [OMA.R_Erdos1052_erdos_1052_R1.prod_eq_two_mul hn]
    exact (Nat.dvd_of_mem_primeFactors hP).mul_left _
  obtain ⟨q, hq, hd⟩ := (Nat.Prime.prime pp).dvd_finsetProd_iff _ |>.mp hpfull
  rw [Nat.add_comm] at hd
  by_cases htwo : q = 2
  · exact Or.inl (htwo ▸ hd)
  right
  have qp := Nat.prime_of_mem_primeFactors hq
  have he := qp.factorization_pos_of_dvd hn.2.ne' (Nat.dvd_of_mem_primeFactors hq)
  have hne : q ≠ P := by
    intro heq
    subst P
    have hone : q ∣ 1 := by
      simpa using Nat.dvd_sub hd (dvd_pow_self q he.ne')
    exact qp.not_dvd_one hone
  have hle := hmax q hq
  have hqo := Nat.odd_iff.mp (qp.odd_of_ne_two htwo)
  have hpo := Nat.odd_iff.mp (pp.odd_of_ne_two (by omega))
  have hgap : q + 1 < P := by omega
  have hrepeat : 2 ≤ n.factorization q := by
    by_contra! h
    have hone : n.factorization q = 1 := by omega
    rw [hone, pow_one] at hd
    have := Nat.le_of_dvd (Nat.succ_pos q) hd
    omega
  exact ⟨q, (hS q).mpr ⟨qp, htwo, (qp.pow_dvd_iff_le_factorization hn.2.ne').mpr hrepeat⟩,
    hgap, hd⟩

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1.H1 := by
  rintro ⟨K₁, h₁⟩ ⟨K₂, h₂⟩
  obtain ⟨A, hA⟩ := valuation_bound_of_card (max K₁ K₂)
  refine ⟨A, ?_⟩
  intro n hn nsq S hS hsize hprod h4 h3 h5 h7 h19 hsieve h16 h64 h31 hsmall h223 h1783 hdon
  have large_prime : ∃ p ∈ n.primeFactors, 131941 ≤ p := by
    obtain ⟨p, hp, _, _, _, _, _, hpmin⟩ := hdon
    exact ⟨p, hp, hpmin⟩
  obtain ⟨p, hp, hpmin⟩ := large_prime
  have nonempty : n.primeFactors.Nonempty := ⟨p, hp⟩
  let P := n.primeFactors.max' nonempty
  have hP : P ∈ n.primeFactors := Finset.max'_mem _ _
  have hmax : ∀ r ∈ n.primeFactors, r ≤ P := fun r hr => Finset.le_max' _ r hr
  have hbig := hpmin.trans (hmax p hp)
  apply hA n hn
  rcases largest_source hn hS hP hmax (by omega) with hb | ho
  · exact (h₁ n hn nsq S hS hsize hprod h4 h3 h5 h7 h19 hsieve h16 h64 h31 hsmall h223
      h1783 hdon P hP hmax hbig hb).trans (le_max_left _ _)
  · exact (h₂ n hn nsq S hS hsize hprod h4 h3 h5 h7 h19 hsieve h16 h64 h31 hsmall h223
      h1783 hdon P hP hmax hbig ho).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R2_H1_R1_H1_R1

