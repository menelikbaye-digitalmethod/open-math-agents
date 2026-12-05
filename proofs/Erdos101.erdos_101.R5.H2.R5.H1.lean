import OMAReductions.R_Erdos101_erdos_101_R5_H2_R5

namespace Erdos101R5H2R5H1

open EuclideanGeometry
open scoped BigOperators Classical

private lemma lt_two_pow_self (k : ℕ) : k < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma one_le_two_pow (k : ℕ) : 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [pow_succ]
    omega

private lemma exists_dyadic_bucket {D₀ x K : ℕ} (hlo : D₀ ≤ x) (hhi : x < 2 ^ K * D₀) :
    ∃ k < K, 2 ^ k * D₀ ≤ x ∧ x < 2 * (2 ^ k * D₀) := by
  induction K with
  | zero =>
    simp at hhi
    omega
  | succ K ih =>
    by_cases hlt : x < 2 ^ K * D₀
    · obtain ⟨k, hk, h1, h2⟩ := ih hlt
      exact ⟨k, Nat.lt_succ_of_lt hk, h1, h2⟩
    · push_neg at hlt
      refine ⟨K, Nat.lt_succ_self K, hlt, ?_⟩
      have heq : 2 ^ (K + 1) * D₀ = 2 * (2 ^ K * D₀) := by ring
      rwa [← heq]

theorem dyadic_web_bucketing : OMA.R_Erdos101_erdos_101_R5_H2_R5.H1 := by
  intro η hη
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
  let K : ℕ := M + 1
  have hKpos : 0 < K := Nat.succ_pos M
  have hKpos_real : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  let c : ℝ := η / K
  have hc : 0 < c := div_pos hη hKpos_real
  refine ⟨c, hc, 1, ?_⟩
  intro V W hV1 hWV _hnc hWcard hdeg
  let LV : Finset (AffineSubspace ℝ ℝ²) := (OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).toFinset
  have hLV_four : ∀ L ∈ LV, L ∈ linesWithPointsFor 4 (V : Set ℝ²) :=
    fun _ hL => (OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).mem_toFinset.mp hL
  let deg (p : ℝ²) : ℕ := (LV.filter (fun L => p ∈ L)).card
  have hVpos : (0 : ℝ) < V.card := Nat.cast_pos.mpr (by omega)
  let D₀ : ℕ := ⌈η * (V.card : ℝ)⌉₊
  have hD₀_ge : η * (V.card : ℝ) ≤ (D₀ : ℝ) := Nat.le_ceil _
  have hdeg_bounds : ∀ p ∈ W, D₀ ≤ deg p ∧ 3 * deg p ≤ V.card ∧ deg p < 2 ^ K * D₀ := by
    intro p hp
    obtain ⟨A, hAcard, hA⟩ := hdeg p hp
    have hAsub : A ⊆ LV.filter (fun L => p ∈ L) := by
      intro L hL
      exact Finset.mem_filter.mpr
        ⟨(OMA.R_Erdos101_erdos_101_R5.four_lines_finite V).mem_toFinset.mpr (hA L hL).2, (hA L hL).1⟩
    have hdeg_real : η * (V.card : ℝ) ≤ (deg p : ℝ) :=
      hAcard.trans (Nat.cast_le.mpr (Finset.card_le_card hAsub))
    have hlo : D₀ ≤ deg p := Nat.ceil_le.mpr hdeg_real
    have hpencil : 3 * deg p ≤ V.card - 1 :=
      OMA.R_Erdos101_erdos_101_R5.pencil_bound hLV_four (hWV hp)
    have h3le : 3 * deg p ≤ V.card := hpencil.trans (Nat.sub_le _ _)
    have h2K_gt : 1 / η < (2 ^ K : ℝ) := by
      have hMK : (M : ℝ) < (K : ℝ) := by exact_mod_cast Nat.lt_succ_self M
      have hK2K : (K : ℝ) < ((2 ^ K : ℕ) : ℝ) := by exact_mod_cast lt_two_pow_self K
      rw [Nat.cast_pow, Nat.cast_ofNat] at hK2K
      exact hM.trans (hMK.trans hK2K)
    have h1lt : 1 < (2 ^ K : ℝ) * η := (div_lt_iff₀ hη).mp h2K_gt
    have hhi_real : (V.card : ℝ) < ((2 ^ K * D₀ : ℕ) : ℝ) := by
      rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      calc
        (V.card : ℝ) = 1 * (V.card : ℝ) := (one_mul _).symm
        _ < ((2 ^ K : ℝ) * η) * (V.card : ℝ) := mul_lt_mul_of_pos_right h1lt hVpos
        _ = (2 ^ K : ℝ) * (η * (V.card : ℝ)) := by ring
        _ ≤ (2 ^ K : ℝ) * (D₀ : ℝ) := mul_le_mul_of_nonneg_left hD₀_ge (by positivity)
    have hVlt : V.card < 2 ^ K * D₀ := by exact_mod_cast hhi_real
    exact ⟨hlo, h3le, lt_of_le_of_lt (by omega) hVlt⟩
  let bucket (k : ℕ) : Finset ℝ² :=
    W.filter (fun p => 2 ^ k * D₀ ≤ deg p ∧ deg p < 2 * (2 ^ k * D₀))
  have hcov : W ⊆ (Finset.range K).biUnion bucket := by
    intro p hp
    obtain ⟨hlo, _, hhi⟩ := hdeg_bounds p hp
    obtain ⟨k, hk, hb1, hb2⟩ := exists_dyadic_bucket hlo hhi
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk, Finset.mem_filter.mpr ⟨hp, hb1, hb2⟩⟩
  have hsum_nat : W.card ≤ ∑ k ∈ Finset.range K, (bucket k).card :=
    (Finset.card_le_card hcov).trans Finset.card_biUnion_le
  have hsum_real : (W.card : ℝ) ≤ ∑ k ∈ Finset.range K, ((bucket k).card : ℝ) := by
    exact_mod_cast hsum_nat
  have hex_k : ∃ k ∈ Finset.range K, c * (V.card : ℝ) ≤ ((bucket k).card : ℝ) := by
    by_contra! hall
    have hne : (Finset.range K).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    have hlt := Finset.sum_lt_sum_of_nonempty hne hall
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    have hcancel : (K : ℝ) * (c * (V.card : ℝ)) = η * (V.card : ℝ) := by
      dsimp [c]
      field_simp [ne_of_gt hKpos_real]
    rw [hcancel] at hlt
    linarith
  obtain ⟨k, _, hbk_card⟩ := hex_k
  have hbk_pos : 0 < (bucket k).card := by
    have : (0 : ℝ) < (bucket k).card := lt_of_lt_of_le (mul_pos hc hVpos) hbk_card
    exact_mod_cast this
  obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp hbk_pos
  obtain ⟨hp₀W, hp₀_lo, _⟩ := Finset.mem_filter.mp hp₀
  have hp₀_3le : 3 * deg p₀ ≤ V.card := (hdeg_bounds p₀ hp₀W).2.1
  refine ⟨bucket k, 2 ^ k * D₀, Finset.filter_subset _ W, hbk_card, ?_, by omega, ?_⟩
  · have h1le : (1 : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast one_le_two_pow k
    have hD0_nn : (0 : ℝ) ≤ (D₀ : ℝ) := Nat.cast_nonneg D₀
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    nlinarith
  · intro p hp
    exact (Finset.mem_filter.mp hp).2

end Erdos101R5H2R5H1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R5_H2_R5.H1 :=
  Erdos101R5H2R5H1.dyadic_web_bucketing
