import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1

/-! Group sources in a fixed height and root class by their multiplicative order modulo r. -/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1

/-- Bound the number of multiplicative orders represented in a root class. -/
def H1 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      ∀ (t : ℕ) (x : ZMod r), x ^ 2 = -1 →
        let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
        (S.image (fun q : ℕ => orderOf (q : ZMod r))).card ≤ D

/-- Bound the number of sources realizing one prescribed order in a root class. -/
def H2 : Prop :=
  ∃ D : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ padicValNat 2 n) →
    ∀ r ∈ n.primeFactors.erase 2, 2 ≤ n.factorization r → r % 4 = 1 →
      ∀ (t : ℕ) (x : ZMod r), x ^ 2 = -1 →
        let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
        ∀ d : ℕ, (S.filter (fun q : ℕ => orderOf (q : ZMod r) = d)).card ≤ D

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1.H2 := by
  classical
  rintro ⟨K, hK⟩ ⟨M, hM⟩
  refine ⟨K * M, fun n hn hs r hr he hm t x hx => ?_⟩
  let S := ((n.primeFactors.filter
          (fun q => q ≠ 2 ∧ 2 ≤ n.factorization q ∧ Even (n.factorization q))).filter
          (fun q => (n.factorization q).factorization 2 = t ∧
            (q : ZMod r) ^ (n.factorization q / 2) = x))
  let ord := fun q : ℕ => orderOf (q : ZMod r)
  let F := fun d => S.filter (fun q => ord q = d)
  have hcover : S ⊆ (S.image ord).biUnion F := by
    intro q hq
    exact Finset.mem_biUnion.mpr ⟨ord q, Finset.mem_image_of_mem ord hq,
      Finset.mem_filter.mpr ⟨hq, rfl⟩⟩
  calc
    S.card ≤ _ := Finset.card_le_card hcover
    _ ≤ ∑ d ∈ S.image ord, (F d).card := Finset.card_biUnion_le
    _ ≤ ∑ _d ∈ S.image ord, M :=
      Finset.sum_le_sum fun d _ => hM n hn hs r hr he hm t x hx d
    _ = (S.image ord).card * M := by simp
    _ ≤ K * M := Nat.mul_le_mul_right M (hK n hn hs r hr he hm t x hx)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R4_H2_R1_H2_R1_H2_R1
