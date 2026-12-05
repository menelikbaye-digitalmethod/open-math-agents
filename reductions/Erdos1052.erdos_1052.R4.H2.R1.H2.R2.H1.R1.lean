import OMAReductions.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2

namespace OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1

/-- Choose one edge per image point. The resulting graph has maximum degree
two, so a greedy matching keeps at least one edge in three. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (f : ℕ → ℕ), (∀ q ∈ S, f q ≠ q) →
    ∃ T ⊆ S, Set.InjOn f (T : Set ℕ) ∧ Disjoint T (T.image f) ∧
      (S.image f).card ≤ 3 * T.card

/-- Bound families of quotient assignments in which all prime endpoints
are distinct, both within and across the two sides. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let f := fun q : ℕ => ((1 + q ^ n.factorization q) / (1 + q)).minFac
    ∀ T : Finset ℕ, T ⊆ n.primeFactors →
      (∀ q ∈ T, q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q)) →
      Set.InjOn f (T : Set ℕ) → Disjoint T (T.image f) → T.card ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2.H1 := by
  rintro hmatch ⟨B, hB⟩
  refine ⟨3 * B, fun n hn => ?_⟩
  let S := n.primeFactors.filter
    (fun q => q ≠ 2 ∧ 3 ≤ n.factorization q ∧ Odd (n.factorization q))
  let f := fun q : ℕ => ((1 + q ^ n.factorization q) / (1 + q)).minFac
  have hne (q : ℕ) (hq : q ∈ S) : f q ≠ q := by
    obtain ⟨hm, h2, he, ho⟩ := Finset.mem_filter.mp hq
    have hp := Nat.prime_of_mem_primeFactors hm
    have hd : f q ∣ 1 + q ^ n.factorization q :=
      (OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2.quotient_prime hp h2 he ho).2.2
    intro heq
    rw [heq] at hd
    have hpow : q ∣ q ^ n.factorization q := dvd_pow_self _ (by omega)
    exact hp.not_dvd_one ((Nat.dvd_add_iff_left hpow).mpr hd)
  obtain ⟨T, hT, hi, hd, hc⟩ := hmatch S f hne
  exact hc.trans (Nat.mul_le_mul_left 3 (hB n hn T
    (hT.trans (Finset.filter_subset _ _))
    (fun q hq => (Finset.mem_filter.mp (hT hq)).2) hi hd))

end OMA.R_Erdos1052_erdos_1052_R4_H2_R1_H2_R2_H1_R1
