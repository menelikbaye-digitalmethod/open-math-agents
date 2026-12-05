import OMAReductions.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1

-- Step Erdos210.erdos_210.variants.green_tao_odd.R2.H2.R1.H2: hypothesis H2 of reduction Erdos210.erdos_210.variants.green_tao_odd.R2.H2.R1
-- Credit: @brunopjacob
-- H2 := (∀ᶠ n : ℕ in atTop, Odd n → 3 * (n / 4) ≤ Erdos210.f n) ↔   ∃ N : ℕ, 3 ≤ N ∧ ∀ s : Finset ℝ², N ≤ s.card → Odd s.card →     ¬ Collinear ℝ (s : Set ℝ²) → 3 * (s.card / 4) ≤ (ordinaryLines s).card

theorem OMA.solution : OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2_H2_R1.H2 :=
  OMA.R_Erdos210_erdos_210_variants_green_tao_odd_R2.odd_config_iff
