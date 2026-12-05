import OMAReductions.R_Erdos1206_erdos_1206_parts_ii_R1

-- Credit: @Oceanswave
/-! Cube-injectivity, infinitude-from-density, and `liminf` lower-density bridge
(`Erdos1206.erdos_1206.parts.ii.R1.H1`). -/

open Filter
open scoped Classical

private lemma partialDensity_eq_range_div (A : Set ℕ) (N : ℕ) :
    A.partialDensity Set.univ N = (((Finset.range N).filter (· ∈ A)).card : ℝ) / (N : ℝ) := by
  unfold Set.partialDensity
  have h1 : ((A ∩ Set.univ) ∩ Set.Iio N).ncard = ((Finset.range N).filter (· ∈ A)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [Set.mem_Iio, Finset.mem_range]
    tauto
  have h2 : (Set.univ ∩ Set.Iio N).ncard = N := by
    rw [Set.univ_inter]
    have : Set.Iio N = ((Finset.range N : Finset ℕ) : Set ℕ) := by
      ext x
      simp [Set.mem_Iio]
    rw [this, Set.ncard_coe_finset, Finset.card_range]
  rw [h1, h2]

theorem OMA.solution : OMA.R_Erdos1206_erdos_1206_parts_ii_R1.H1 := by
  rintro ⟨A, hAsid, K, N0, hK1, hcount⟩
  refine ⟨A, ?_, ?_, ?_⟩
  · intro hfin
    obtain ⟨M, hM⟩ := hfin.bddAbove
    set N : ℕ := max N0 (K * (M + 1) + 1)
    have hN0 : N0 ≤ N := le_max_left _ _
    have hsub : (Finset.range N).filter (· ∈ A) ⊆ Finset.range (M + 1) := by
      intro x hx
      rw [Finset.mem_filter] at hx
      rw [Finset.mem_range]
      have hxM : x ≤ M := hM hx.2
      omega
    have hcard_le : ((Finset.range N).filter (· ∈ A)).card ≤ M + 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_range (M + 1))
    have hNle := hcount N hN0
    have hKmul : K * ((Finset.range N).filter (· ∈ A)).card ≤ K * (M + 1) :=
      Nat.mul_le_mul_left K hcard_le
    have hbig : K * (M + 1) + 1 ≤ N := le_max_right _ _
    omega
  · unfold Set.lowerDensity
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (by omega : 0 < K)
    have hinv_pos : (0 : ℝ) < 1 / (K : ℝ) := by positivity
    have hle_liminf : 1 / (K : ℝ) ≤ atTop.liminf (fun N : ℕ => A.partialDensity Set.univ N) := by
      refine Filter.le_liminf_of_le ?_ ?_
      · exact Filter.IsBoundedUnder.isCoboundedUnder_ge
          ⟨(1 : ℝ), Filter.eventually_map.mpr (Filter.Eventually.of_forall fun N => Set.partialDensity_le_one A Set.univ N)⟩
      · filter_upwards [eventually_ge_atTop (max N0 1)] with N hN
        have hN0 : N0 ≤ N := (le_max_left _ _).trans hN
        have hN1 : 1 ≤ N := (le_max_right _ _).trans hN
        have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
        rw [partialDensity_eq_range_div, div_le_div_iff₀ hK_pos hN_pos, one_mul]
        have hmul : N ≤ ((Finset.range N).filter (· ∈ A)).card * K := by
          simpa [Nat.mul_comm] using hcount N hN0
        exact_mod_cast hmul
    exact hinv_pos.trans_le hle_liminf
  · unfold IsSidon
    intro i₁ hi₁ j₁ hj₁ i₂ hi₂ j₂ hj₂ heq
    obtain ⟨a, ha, rfl⟩ := hi₁
    obtain ⟨c, hc, rfl⟩ := hj₁
    obtain ⟨b, hb, rfl⟩ := hi₂
    obtain ⟨d, hd, rfl⟩ := hj₂
    rcases hAsid a ha b hb c hc d hd heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
