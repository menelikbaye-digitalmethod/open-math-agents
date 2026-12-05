import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1

open scoped BigOperators

/-- The unitary divisor-sum product for a unitary perfect number. -/
def H1 : Prop :=
  ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n

/-- Bound the order of an identity submatrix of the prime divisibility
matrix, using rows from the given valuation level. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ S ⊆ n.primeFactors,
      (∀ p ∈ S, ∃ q ∈ n.primeFactors,
        q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
        (1 + q).factorization 2 = j ∧
        ∀ r ∈ S, (q ∣ 1 + r ^ n.factorization r ↔ r = p)) → S.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2.H1 := by
  classical
  intro hprod hbound j
  obtain ⟨B, hB⟩ := hbound j
  refine ⟨B, fun n hn hns => ?_⟩
  let Q := n.primeFactors.filter fun q =>
    q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Odd (n.factorization q) ∧
      (1 + q).factorization 2 = j
  let Covers := fun S : Finset ℕ =>
    ∀ q ∈ Q, ∃ r ∈ S, q ∣ 1 + r ^ n.factorization r
  let covers := n.primeFactors.powerset.filter Covers
  have full : Covers n.primeFactors := by
    intro q hq
    have hm := (Finset.mem_filter.mp hq).1
    have hd := Nat.dvd_of_mem_primeFactors hm
    have hd' : q ∣ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
      rw [hprod n hn]
      exact dvd_mul_of_dvd_right hd 2
    exact ((Nat.prime_of_mem_primeFactors hm).prime.dvd_finsetProd_iff _).mp hd'
  have nonempty : covers.Nonempty :=
    ⟨_, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ h => h), full⟩⟩
  obtain ⟨S, hS, hmin⟩ := covers.exists_min_image Finset.card nonempty
  obtain ⟨hsub, hcov⟩ := Finset.mem_filter.mp hS
  have hs := Finset.mem_powerset.mp hsub
  refine ⟨S, hs, hB n hn hns S hs ?_, ?_⟩
  · intro p hp
    have hfail : ¬ Covers (S.erase p) := by
      intro he
      have hmem : S.erase p ∈ covers := Finset.mem_filter.mpr
        ⟨Finset.mem_powerset.mpr (Finset.Subset.trans (Finset.erase_subset _ _) hs), he⟩
      exact (Finset.card_erase_lt_of_mem hp).not_ge (hmin _ hmem)
    change ¬ (∀ q ∈ Q, ∃ r ∈ S.erase p, q ∣ 1 + r ^ n.factorization r) at hfail
    push_neg at hfail
    obtain ⟨q, hq, hmiss⟩ := hfail
    obtain ⟨hm, hne, he, ho, hj⟩ := Finset.mem_filter.mp hq
    have unique : ∀ r ∈ S, q ∣ 1 + r ^ n.factorization r → r = p := by
      intro r hr hd
      by_contra h
      exact hmiss r (Finset.mem_erase.mpr ⟨h, hr⟩) hd
    obtain ⟨r, hr, hd⟩ := hcov q hq
    have hrp := unique r hr hd
    subst r
    exact ⟨q, hm, hne, he, ho, hj, fun r hr => ⟨unique r hr, fun h => h ▸ hd⟩⟩
  · intro q hm hne he ho hj
    apply ((Nat.prime_of_mem_primeFactors hm).prime.dvd_finsetProd_iff _).mpr
    exact hcov q (Finset.mem_filter.mpr ⟨hm, hne, he, ho, hj⟩)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H3_R2_H1_R2_H1_R1
