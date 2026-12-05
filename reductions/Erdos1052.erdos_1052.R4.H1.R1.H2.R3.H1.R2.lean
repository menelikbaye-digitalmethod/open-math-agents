import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3

/-! A maximal separated family covers all eligible primes by multiplicative neighborhoods. -/
namespace OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2

/-- Uniform local density in a multiplicative neighborhood. -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      let S := (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      ∀ x ∈ S, (S.filter (fun p => p ≤ 2 * x ∧ x ≤ 2 * p)).card ≤ B

/-- Uniform length bound for a sequence growing by more than a factor of two. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    ∀ q ∈ n.primeFactors, q ≠ 2 → n.factorization q = 1 →
      ∀ T ⊆ (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1),
        (∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x < y) → T.card ≤ K

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3.H1 := by
  classical
  rintro ⟨B, hB⟩ ⟨K, hK⟩
  refine ⟨K * B, ?_⟩
  intro n hn q hq hodd hone
  let S := (1 + q).primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
  let sep := fun T : Finset ℕ => ∀ x ∈ T, ∀ y ∈ T, x < y → 2 * x < y
  let candidates := S.powerset.filter sep
  have he : ∅ ∈ candidates := by simp [candidates, sep]
  obtain ⟨T, hT, hmax⟩ := candidates.exists_max_image Finset.card ⟨∅, he⟩
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hT
  have hTS := Finset.mem_powerset.mp hsub
  let near := fun x : ℕ => S.filter (fun p => p ≤ 2 * x ∧ x ≤ 2 * p)
  have cover : S ⊆ T.biUnion near := by
    intro p hp
    by_contra hmiss
    have far (x) (hx : x ∈ T) : ¬ (p ≤ 2 * x ∧ x ≤ 2 * p) := by
      intro h
      exact hmiss (Finset.mem_biUnion.mpr ⟨x, hx, Finset.mem_filter.mpr ⟨hp, h⟩⟩)
    have hout : p ∉ T := fun h => far p h (by omega)
    have hins : insert p T ∈ candidates := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset hp hTS), ?_⟩
      intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxp | hxT <;>
        rcases Finset.mem_insert.mp hy with hyp | hyT
      · omega
      · have := far y hyT
        omega
      · have := far x hxT
        omega
      · exact hsep x hxT y hyT hxy
    have hle := hmax _ hins
    rw [Finset.card_insert_of_notMem hout] at hle
    omega
  exact (Finset.card_le_card cover).trans
    ((Finset.card_biUnion_le_card_mul T near B (fun x hx => hB n hn q hq hodd hone x (hTS hx))).trans
      (Nat.mul_le_mul_right B (hK n hn q hq hodd hone T hTS hsep)))

end OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H2_R3_H1_R2
