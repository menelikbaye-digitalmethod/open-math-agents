import OMAStatements.S_mo_53436
import Mathlib

open OMA.S_mo_53436 Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_53436.main := by
  intro a b σ A B α hα ha hb ha0 hb0 hA hB hAlim hBlim ⟨d, hd, hhits⟩
  have h2α_pos : 0 < (2 : ℝ) ^ α := Real.rpow_pos_of_pos (by norm_num) α
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  refine ⟨1 / (2 * (d : ℝ) * (2 : ℝ) ^ α), 2, by positivity, by norm_num, ?_⟩
  have hA_upper : ∀ᶠ L : ℝ in atTop, (A L : ℝ) / L ^ α < 2 :=
    hAlim.eventually (Iio_mem_nhds (by norm_num))
  have hhalf : Tendsto (fun L : ℝ => L / 2) atTop atTop :=
    Filter.tendsto_id.atTop_div_const (by norm_num)
  have hA_half : ∀ᶠ L : ℝ in atTop, (1 : ℝ) / 2 < (A (L / 2) : ℝ) / (L / 2) ^ α :=
    (hAlim.comp hhalf).eventually (Ioi_mem_nhds (by norm_num))
  have hB_half : ∀ᶠ L : ℝ in atTop, (1 : ℝ) / 2 < (B (L / 2) : ℝ) / (L / 2) ^ α :=
    (hBlim.comp hhalf).eventually (Ioi_mem_nhds (by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ), hA_upper, hA_half, hB_half] with L hL hAu hAh hBh
  have hLα_pos : 0 < L ^ α := Real.rpow_pos_of_pos hL α
  have hL2_pos : 0 < L / 2 := by linarith
  have hL2α_pos : 0 < (L / 2) ^ α := Real.rpow_pos_of_pos hL2_pos α
  have hL2α_eq : (L / 2) ^ α = L ^ α / (2 : ℝ) ^ α :=
    Real.div_rpow (le_of_lt hL) (by norm_num) α
  constructor
  · classical
    set m : ℕ := min (A (L / 2)) (B (L / 2))
    have hsub : hits σ m ⊆ (Finset.range (A L)).filter (fun i => a i + b (σ i) < L) := by
      intro i hi
      rcases Finset.mem_filter.mp hi with ⟨hir, hfix⟩
      have him : i < m := Finset.mem_range.mp hir
      have hiA2 : i < A (L / 2) := lt_of_lt_of_le him (min_le_left _ _)
      have hiB2 : i < B (L / 2) := lt_of_lt_of_le him (min_le_right _ _)
      have hai : a i < L / 2 := (hA (L / 2) i).mpr hiA2
      have hbi : b i < L / 2 := (hB (L / 2) i).mpr hiB2
      have haiL : a i < L := by linarith
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ((hA L i).mp haiL), ?_⟩
      rw [hfix]
      linarith
    have hinj : Set.InjOn (fun i : ℕ => a i + b (σ i)) (hits σ m : Set ℕ) := by
      intro i hi j hj hij
      have hfixi : σ i = i := (Finset.mem_filter.mp hi).2
      have hfixj : σ j = j := (Finset.mem_filter.mp hj).2
      dsimp only at hij
      rw [hfixi, hfixj] at hij
      exact (ha.add hb).injective hij
    have hcard_ge : (hits σ m).card ≤ sumCount a b σ A L := by
      unfold sumCount
      calc (hits σ m).card
          = ((hits σ m).image (fun i => a i + b (σ i))).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (((Finset.range (A L)).filter (fun i => a i + b (σ i) < L)).image
              (fun i => a i + b (σ i))).card :=
            Finset.card_le_card (Finset.image_subset_image hsub)
    have hdm : (m : ℝ) ≤ (d : ℝ) * (hits σ m).card := by exact_mod_cast hhits m
    have hm_ge : (1 / 2) * (L / 2) ^ α < (m : ℝ) := by
      have hA_gt : (1 / 2) * (L / 2) ^ α < (A (L / 2) : ℝ) := (lt_div_iff₀ hL2α_pos).mp hAh
      have hB_gt : (1 / 2) * (L / 2) ^ α < (B (L / 2) : ℝ) := (lt_div_iff₀ hL2α_pos).mp hBh
      dsimp only [m]
      rw [Nat.cast_min]
      exact lt_min hA_gt hB_gt
    have hcard_real : ((hits σ m).card : ℝ) ≤ (sumCount a b σ A L : ℝ) := by exact_mod_cast hcard_ge
    rw [hL2α_eq] at hm_ge
    have h1 : (1 / 2) * (L ^ α / (2 : ℝ) ^ α) ≤ (d : ℝ) * (sumCount a b σ A L : ℝ) := by
      have : (d : ℝ) * ((hits σ m).card : ℝ) ≤ (d : ℝ) * (sumCount a b σ A L : ℝ) :=
        mul_le_mul_of_nonneg_left hcard_real (le_of_lt hd_pos)
      linarith
    have h2 : 1 / (2 * (d : ℝ) * (2 : ℝ) ^ α) * L ^ α =
        (1 / 2) * (L ^ α / (2 : ℝ) ^ α) / (d : ℝ) := by
      field_simp [ne_of_gt hd_pos, ne_of_gt h2α_pos]
    rw [h2, div_le_iff₀ hd_pos]
    linarith
  · have hle : sumCount a b σ A L ≤ A L := by
      unfold sumCount
      calc (((Finset.range (A L)).filter (fun i => a i + b (σ i) < L)).image
              (fun i => a i + b (σ i))).card
          ≤ ((Finset.range (A L)).filter (fun i => a i + b (σ i) < L)).card :=
            Finset.card_image_le
        _ ≤ (Finset.range (A L)).card := Finset.card_filter_le _ _
        _ = A L := Finset.card_range _
    have hle_real : (sumCount a b σ A L : ℝ) ≤ (A L : ℝ) := by exact_mod_cast hle
    have hA_lt : (A L : ℝ) < 2 * L ^ α := (div_lt_iff₀ hLα_pos).mp hAu
    linarith
