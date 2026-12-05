import OMAReductions.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1

-- Step Erdos142.erdos_142.variants.lower.R10.H2.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R10.H2.R1.H2.R1.H1.R1
-- Credit: @dogaozden

namespace ODStep_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1_H1

open scoped BigOperators

private lemma od_encard_lt (k : ℕ∞) : {n : ℕ | (n : ℕ∞) < k}.encard = k := by
  induction k using ENat.recTopCoe with
  | top =>
    have h : {n : ℕ | (n : ℕ∞) < ⊤} = Set.univ := by
      ext n
      simp
    rw [h, Set.encard_univ]
    first
      | exact ENat.card_eq_top_of_infinite
      | simp
  | coe m =>
    have h : {n : ℕ | (n : ℕ∞) < m} = ((Finset.range m : Finset ℕ) : Set ℕ) := by
      ext n
      simp
    rw [h, Set.encard_coe_eq_coe_finsetCard, Finset.card_range]

private lemma od_apf_iff : ∀ (S : Set ℕ) (k : ℕ∞), S.IsAPOfLengthFree k ↔
    (k ≤ 1 ∨ ¬ ∃ a d : ℕ, 0 < d ∧ ∀ i : ℕ, (i : ℕ∞) < k → a + i * d ∈ S) := by
  intro S k
  constructor
  · intro hS
    by_cases hk : k ≤ 1
    · exact Or.inl hk
    right
    rintro ⟨a, d, hd, hmem⟩
    have hinj : Function.Injective (fun n : ℕ => a + n * d) := by
      intro x y h
      have h' : x * d = y * d := by simpa using h
      exact Nat.eq_of_mul_eq_mul_right hd h'
    apply hk
    apply hS ((fun n : ℕ => a + n * d) '' {n : ℕ | (n : ℕ∞) < k})
    · rintro _ ⟨n, hn, rfl⟩
      exact hmem n hn
    · refine ⟨a, d, ?_, ?_⟩
      · have he : ((fun n : ℕ => a + n * d) '' {n : ℕ | (n : ℕ∞) < k}).encard =
            {n : ℕ | (n : ℕ∞) < k}.encard := by
          first
            | exact hinj.encard_image _
            | exact Function.Injective.encard_image hinj _
            | exact (hinj.injOn).encard_image
        change Set.encard _ = _
        rw [he, od_encard_lt]
      · ext x
        simp only [Set.mem_image, Set.mem_setOf_eq, smul_eq_mul]
        constructor
        · rintro ⟨n, hn, rfl⟩
          exact ⟨n, hn, rfl⟩
        · rintro ⟨n, hn, rfl⟩
          exact ⟨n, hn, rfl⟩
  · rintro (hk | h) t ht hap
    · exact hk
    obtain ⟨a, d, hc, heq⟩ := hap
    have htc : t.encard = k := hc
    by_cases hd : d = 0
    · subst hd
      have hsub : t ⊆ {a} := by
        rw [heq]
        rintro x ⟨n, -, rfl⟩
        simp
      have h2 : t.encard ≤ ({a} : Set ℕ).encard := by
        first
          | exact Set.encard_le_encard hsub
          | exact Set.encard_le_card hsub
          | exact Set.encard_mono hsub
      rw [Set.encard_singleton, htc] at h2
      exact h2
    · exact absurd ⟨a, d, Nat.pos_of_ne_zero hd, fun i hi => ht (by rw [heq]; exact ⟨i, hi, by simp [smul_eq_mul]⟩)⟩ h

theorem leaf : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1.H1 := by
  unfold OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1.H1
  exact od_apf_iff

end ODStep_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1.H1 := ODStep_Erdos142_erdos_142_variants_lower_R10_H2_R1_H2_R1_H1_R1_H1.leaf
