import OMAReductions.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1

-- Step Erdos142.erdos_142.variants.lower.R4.H1.R7.H2.R1.H2.R1.H1
-- Credit: @weed1231

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R4_H1_R7_H2_R1_H2_R1.H1 := by
  classical
  intro k N
  let A : Set ℕ := {Finset.card S | (S) (_ : S ⊆ Finset.Icc 1 N)
    (_ : (S : Set ℕ).IsAPOfLengthFree k)}
  have he : (∅ : Set ℕ).IsAPOfLengthFree k := by
    intro T hT hAP
    obtain ⟨a, d, hcard, hterms⟩ := hAP
    have hk0 : (k : ℕ∞) = 0 := by simp_all
    rw [hk0]
    simp
  have hne : A.Nonempty := ⟨0, ∅, Finset.empty_subset _, by simpa using he, rfl⟩
  have hfin : A.Finite := (Set.finite_Iic N).subset (by
    rintro x ⟨S, hS, hfree, rfl⟩
    have hcard := Finset.card_le_card hS
    simpa using hcard)
  obtain ⟨S, hS, hfree, hcard⟩ := hne.csSup_mem hfin
  exact ⟨S, hS, hfree, hcard⟩
