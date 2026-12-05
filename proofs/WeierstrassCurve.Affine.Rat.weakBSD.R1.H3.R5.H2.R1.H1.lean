import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R5.H2.R1.H1`

Shows that the subset sums of a finite generating set `G` of an exponent-2 abelian group `S` form
an additive subgroup (closed under addition via symmetric difference and under negation since
`2 • x = 0`), yielding a surjection `G.powerset → S` and hence finiteness of `S`, `A`, and `B`.
-/

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R5_H2_R1.H1 := by
  classical
  intro A B S _ _ _ ι π hι hπ h2 hG
  obtain ⟨G, hG⟩ := hG
  let K : AddSubgroup S :=
    { carrier := {s : S | ∃ T ⊆ G, ∑ x ∈ T, x = s}
      zero_mem' := ⟨∅, Finset.empty_subset G, Finset.sum_empty⟩
      add_mem' := by
        rintro a b ⟨T₁, hT₁, rfl⟩ ⟨T₂, hT₂, rfl⟩
        refine ⟨(T₁ \ T₂) ∪ (T₂ \ T₁), Finset.union_subset (Finset.sdiff_subset.trans hT₁)
          (Finset.sdiff_subset.trans hT₂), ?_⟩
        have hd12 : Disjoint (T₁ \ T₂) (T₂ \ T₁) :=
          Finset.disjoint_left.mpr fun x hx₁ hx₂ =>
            (Finset.mem_sdiff.mp hx₁).2 (Finset.mem_sdiff.mp hx₂).1
        have h1 : ∑ x ∈ T₁, x = (∑ x ∈ T₁ \ T₂, x) + ∑ x ∈ T₁ ∩ T₂, x := by
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter T₁ T₂), Finset.sdiff_union_inter]
        have h2' : ∑ x ∈ T₂, x = (∑ x ∈ T₂ \ T₁, x) + ∑ x ∈ T₁ ∩ T₂, x := by
          rw [Finset.inter_comm T₁ T₂, ← Finset.sum_union (Finset.disjoint_sdiff_inter T₂ T₁),
            Finset.sdiff_union_inter]
        have hdup : (∑ x ∈ T₁ ∩ T₂, x) + ∑ x ∈ T₁ ∩ T₂, x = 0 := by
          simpa only [two_nsmul] using h2 (∑ x ∈ T₁ ∩ T₂, x)
        rw [Finset.sum_union hd12, h1, h2']
        calc
          (∑ x ∈ T₁ \ T₂, x) + ∑ x ∈ T₂ \ T₁, x
              = ((∑ x ∈ T₁ \ T₂, x) + ∑ x ∈ T₂ \ T₁, x) +
                  ((∑ x ∈ T₁ ∩ T₂, x) + ∑ x ∈ T₁ ∩ T₂, x) := by rw [hdup, add_zero]
          _ = ((∑ x ∈ T₁ \ T₂, x) + ∑ x ∈ T₁ ∩ T₂, x) +
                ((∑ x ∈ T₂ \ T₁, x) + ∑ x ∈ T₁ ∩ T₂, x) := add_add_add_comm _ _ _ _
      neg_mem' := by
        rintro a ⟨T, hT, rfl⟩
        refine ⟨T, hT, ?_⟩
        have hadd : (∑ x ∈ T, x) + ∑ x ∈ T, x = 0 := by
          simpa only [two_nsmul] using h2 (∑ x ∈ T, x)
        exact eq_neg_of_add_eq_zero_left hadd }
  have hGK : (G : Set S) ⊆ K := fun g hg =>
    ⟨{g}, Finset.singleton_subset_iff.mpr hg, by simp⟩
  have htop : ⊤ ≤ K := hG ▸ (AddSubgroup.closure_le K).mpr hGK
  let φ : G.powerset → S := fun T => ∑ x ∈ T.1, x
  have hφ : Function.Surjective φ := fun s => by
    obtain ⟨T, hTG, hTsum⟩ := htop (AddSubgroup.mem_top s)
    exact ⟨⟨T, Finset.mem_powerset.mpr hTG⟩, hTsum⟩
  have : Finite S := Finite.of_surjective φ hφ
  exact ⟨Finite.of_injective ι hι, Finite.of_surjective π hπ⟩
