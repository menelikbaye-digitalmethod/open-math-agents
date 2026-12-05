import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1

-- Credit: ＠zanperko (Žan Perko), shorter proof

-- Step Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H1.R1.H1: hypothesis H1 of reduction Erdos142.erdos_142.variants.lower.R1.H2.R3.H1.R4.H2.R1.H1.R1
-- Every block of five consecutive integers misses a point of a 5-AP-free set.

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R4_H2_R1_H1_R1.H1 := by
  intro N S hS hfree
  have hblock : ∀ c : ℕ, (S.filter (fun x => (x - 1) / 5 = c)).card ≤ 4 := by
    intro c
    by_contra hlt
    push_neg at hlt
    have hsub : S.filter (fun x => (x - 1) / 5 = c) ⊆ Finset.Icc (5 * c + 1) (5 * c + 5) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      have h1 := (Finset.mem_Icc.mp (hS hx.1)).1
      have h2 := hx.2
      rw [Finset.mem_Icc]
      omega
    have hcard : (Finset.Icc (5 * c + 1) (5 * c + 5)).card = 5 := by simp
    have heq : S.filter (fun x => (x - 1) / 5 = c) = Finset.Icc (5 * c + 1) (5 * c + 5) :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; exact hlt)
    have hss : (↑(Finset.Icc (5 * c + 1) (5 * c + 5)) : Set ℕ) ⊆ (S : Set ℕ) := by
      intro x hx
      have hx' : x ∈ Finset.Icc (5 * c + 1) (5 * c + 5) := hx
      rw [← heq] at hx'
      exact (Finset.mem_filter.mp hx').1
    have hAP : (↑(Finset.Icc (5 * c + 1) (5 * c + 5)) : Set ℕ).IsAPOfLength 5 := by
      refine ⟨5 * c + 1, 1, ?_, ?_⟩
      · show (↑(Finset.Icc (5 * c + 1) (5 * c + 5)) : Set ℕ).encard = 5
        rw [Set.encard_coe_eq_coe_finsetCard, hcard]
        rfl
      · ext x
        simp only [Finset.coe_Icc, Set.mem_Icc, Set.mem_setOf_eq, smul_eq_mul, mul_one,
          exists_prop]
        constructor
        · intro hx
          refine ⟨x - (5 * c + 1), ?_, by omega⟩
          have h5 : x - (5 * c + 1) < 5 := by omega
          exact_mod_cast h5
        · rintro ⟨n, hn, rfl⟩
          have h5 : n < 5 := by exact_mod_cast hn
          omega
    have h51 : (5 : ℕ∞) ≤ 1 := hfree _ hss hAP
    have h51' : (5 : ℕ) ≤ 1 := by exact_mod_cast h51
    omega
  have h1 : S.card ≤ 4 * (S.image (fun x => (x - 1) / 5)).card :=
    Finset.card_le_mul_card_image S 4 (fun c _ => hblock c)
  have himg : S.image (fun x => (x - 1) / 5) ⊆ Finset.range ((N + 4) / 5) := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    have hx' := Finset.mem_Icc.mp (hS hx)
    rw [Finset.mem_range]
    omega
  have h2 : (S.image (fun x => (x - 1) / 5)).card ≤ (N + 4) / 5 := by
    simpa using Finset.card_le_card himg
  omega
