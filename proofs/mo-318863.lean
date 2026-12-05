import OMAStatements.S_mo_318863

namespace OMA.P_mo_318863

open OMA.S_mo_318863 Finset

lemma main_proof (n : ℕ) (A : Finset (Finset (Fin n)))
    (hA : IsAntichain (· ⊆ ·) (A : Set (Finset (Fin n)))) :
    ∑ s : Finset (Fin n), weight A s ≤ 1 := by
  classical
  by_cases hAne : A.Nonempty
  · by_cases h0 : (∅ : Finset (Fin n)) ∈ A
    · have hA_eq : ∀ u ∈ A, u = ∅ := fun u hu => (hA.eq h0 hu (empty_subset u)).symm
      have hsum : ∑ s : Finset (Fin n), weight A s = weight A ∅ := by
        refine Finset.sum_eq_single ∅ (fun s _ hs => ?_) (by simp)
        have hsA : s ∉ A := fun h => hs (hA_eq s h)
        unfold weight
        split_ifs with hF
        · rcases hF with ⟨_, t, htA, _, hcard, _⟩
          have ht0 : t = ∅ := hA_eq t htA
          subst ht0
          simp only [card_empty, zero_add] at hcard
          rw [← hcard]
          simp
        · rfl
      rw [hsum]
      simp [weight, h0]
    · have ⟨t₀, ht₀⟩ := hAne
      obtain ⟨x₀, _⟩ := nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem ht₀ h0)
      have : Nonempty (Fin n) := ⟨x₀⟩
      have hAZ : AhlswedeZhang.infSum A = 1 := AhlswedeZhang.infSum_eq_one hAne h0
      rw [← hAZ, AhlswedeZhang.infSum]
      simp only [Fintype.card_fin]
      refine Finset.sum_le_sum fun s _ => ?_
      unfold weight
      split_ifs with hsA hsF
      · rw [truncatedInf_of_isAntichain hA hsA, div_mul_cancel_left₀]
        have hpos : 0 < s.card := (nonempty_iff_ne_empty.mpr (ne_of_mem_of_not_mem hsA h0)).card_pos
        positivity
      · rcases hsF with ⟨_, t, htA, hts, hcard, huniq⟩
        have hmem : s ∈ upperClosure (A : Set (Finset (Fin n))) := ⟨t, htA, hts⟩
        have hinf : truncatedInf A s = t := by
          refine le_antisymm ?_ ?_
          · rw [truncatedInf_of_mem hmem]
            exact inf'_le id (mem_filter.mpr ⟨htA, hts⟩)
          · rw [truncatedInf_of_mem hmem, le_inf'_iff]
            intro u hu
            rw [mem_filter] at hu
            exact (huniq u hu.1 hu.2).ge
        rw [hinf]
        have htc : t.card = s.card - 1 := by omega
        rw [htc]
      · positivity
  · rw [not_nonempty_iff_eq_empty] at hAne
    subst hAne
    have hzero : ∀ s : Finset (Fin n), weight ∅ s = 0 := by
      intro s
      unfold weight
      split_ifs with h1 h2
      · simp at h1
      · rcases h2 with ⟨_, t, ht, _⟩
        simp at ht
      · rfl
    simp [hzero]

end OMA.P_mo_318863

theorem OMA.solution : type_of% @OMA.S_mo_318863.main :=
  OMA.P_mo_318863.main_proof
