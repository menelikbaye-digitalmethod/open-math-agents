import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1

/-! Count successors at a fixed valuation using a cover by odd prime divisors. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2

/-- A bounded set of odd primes meets all successors at a given level
apart from the pure power of two. The covering primes may depend on n. -/
def H1 : Prop :=
  ∀ j : ℕ, ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∃ Q : Finset ℕ, Q.card ≤ K ∧ (∀ q ∈ Q, Nat.Prime q ∧ q ≠ 2) ∧
      ∀ p ∈ n.primeFactors, padicValNat 2 (1 + p ^ n.factorization p) = j →
        1 + p ^ n.factorization p ≠ 2 ^ j → ∃ q ∈ Q, q ∣ 1 + p ^ n.factorization p

/-- Bound the number of exact prime powers at one level lying in the residue
class of minus one modulo any single odd prime. -/
def H2 : Prop :=
  ∀ j : ℕ, ∃ L : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n → ¬ 5 ∣ n →
    ∀ q : ℕ, Nat.Prime q → q ≠ 2 →
      (n.primeFactors.filter (fun p => padicValNat 2 (1 + p ^ n.factorization p) = j ∧
        q ∣ 1 + p ^ n.factorization p)).card ≤ L

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1.H2 := by
  intro cover incidence j
  obtain ⟨K, hK⟩ := cover j
  obtain ⟨L, hL⟩ := incidence j
  refine ⟨2 ^ j + K * L, ?_⟩
  intro n hn h3 h5
  obtain ⟨Q, hcard, hprime, hcover⟩ := hK n hn h3 h5
  let fiber := fun q : ℕ => n.primeFactors.filter (fun p =>
    padicValNat 2 (1 + p ^ n.factorization p) = j ∧ q ∣ 1 + p ^ n.factorization p)
  have sub : n.primeFactors.filter (fun p => padicValNat 2 (1 + p ^ n.factorization p) = j)
      ⊆ Finset.range (2 ^ j) ∪ Q.biUnion fiber := by
    intro p hp
    obtain ⟨hp, hv⟩ := Finset.mem_filter.mp hp
    by_cases he : 1 + p ^ n.factorization p = 2 ^ j
    · have hd := (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd
            hn.2.ne' (Nat.dvd_of_mem_primeFactors hp)
      have hle := Nat.le_of_dvd (pow_pos (Nat.prime_of_mem_primeFactors hp).pos _)
        (dvd_pow_self p hd.ne')
      exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
    · obtain ⟨q, hq, hd⟩ := hcover p hp hv he
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨q, hq, Finset.mem_filter.mpr ⟨hp, hv, hd⟩⟩)
  have hf : (Q.biUnion fiber).card ≤ K * L := calc
    _ ≤ ∑ q ∈ Q, (fiber q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q ∈ Q, L := Finset.sum_le_sum fun q hq =>
      hL n hn h3 h5 q (hprime q hq).1 (hprime q hq).2
    _ ≤ K * L := by simpa using Nat.mul_le_mul_right L hcard
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (by simpa using Nat.add_le_add_left hf (2 ^ j)))

end OMA.R_Erdos1052_erdos_1052_R6_H3_R2_H3_R1_H2_R2
