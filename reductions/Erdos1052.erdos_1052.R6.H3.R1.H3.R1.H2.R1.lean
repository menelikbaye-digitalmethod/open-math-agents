import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1

/-! Prime indices and their multiplicities give a finite product bound for the odd cofactor. -/

namespace OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1

-- Bound the prime indices of the shifted powers dividing the two-part plus one.
def H1 : Prop :=
  ∀ t : ℕ, ∃ B : ℕ, ∀ n u q : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ 3 ∣ n →
    Odd u → padicValNat 2 n = 2 ^ t * u → q.Prime →
    2 ^ (2 ^ t * q) + 1 ∣ 2 ^ padicValNat 2 n + 1 → q ≤ B

-- For each individual prime, bound its multiplicity in the odd cofactor.
def H2 : Prop :=
  ∀ t q : ℕ, q.Prime → ∃ e : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
    ¬ 3 ∣ n → Odd u → padicValNat 2 n = 2 ^ t * u → u.factorization q ≤ e

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1.H2 := by
  classical
  intro hs hm t
  obtain ⟨B, hB⟩ := hs t
  have bounds (q : ℕ) : ∃ e : ℕ, ∀ n u : ℕ, Erdos1052.IsUnitaryPerfect n →
      ¬ 3 ∣ n → Odd u → padicValNat 2 n = 2 ^ t * u → u.factorization q ≤ e := by
    by_cases hp : q.Prime
    · obtain ⟨e, he⟩ := hm t q hp
      exact ⟨e, he⟩
    · exact ⟨0, fun n u _ _ _ _ => by simp [Nat.factorization_eq_zero_of_not_prime _ hp]⟩
  choose e he using bounds
  refine ⟨∏ q ∈ (Finset.range (B+1)).filter Nat.Prime, q ^ e q, ?_⟩
  intro n u hn h3 hu ha
  have hsub : u.primeFactors ⊆ (Finset.range (B+1)).filter Nat.Prime := by
    intro q hq
    have hp := Nat.prime_of_mem_primeFactors hq
    obtain ⟨v, hv⟩ := Nat.dvd_of_mem_primeFactors hq
    have hodd : Odd v := (Nat.odd_mul.mp (hv ▸ hu)).2
    have hd : 2 ^ (2 ^ t * q) + 1 ∣ 2 ^ padicValNat 2 n + 1 := by
      rw [ha, hv, ← Nat.mul_assoc, pow_mul 2 (2 ^ t * q) v]
      simpa using hodd.nat_add_dvd_pow_add_pow (x := 2 ^ (2 ^ t * q)) (y := 1)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      (hB n u q hn h3 hu ha hp hd)), hp⟩
  calc
    u = ∏ q ∈ u.primeFactors, q ^ u.factorization q :=
      R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1.prod_primeFactors_pow_self
        (by rintro rfl; simp at hu) |>.symm
    _ ≤ ∏ q ∈ u.primeFactors, q ^ e q := by
      apply Finset.prod_le_prod'
      intro q hq
      have hp := Nat.prime_of_mem_primeFactors hq
      exact Nat.pow_le_pow_right hp.pos (he q n u hn h3 hu ha)
    _ ≤ _ := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro q hq _
      exact Nat.one_le_pow _ _ (Finset.mem_filter.mp hq).2.pos

end OMA.R_Erdos1052_erdos_1052_R6_H3_R1_H3_R1_H2_R1
