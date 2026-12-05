import OMAReductions.R_Green43_green_43_variants_range_N051_N052_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Green43_green_43_variants_range_N051_N052_R2.H1 := by
  rintro ⟨c, hc, hev⟩
  unfold Green43.SievedLowerBound
  intro ε hε
  have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  filter_upwards [hev, h1.eventually_ge_atTop (1 / c), eventually_ge_atTop 1] with N hN hNe hN1 a
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hpos : (0 : ℝ) < (N : ℝ) ^ ε := Real.rpow_pos_of_pos hN0 ε
  have hce : 1 ≤ (N : ℝ) ^ ε * c := (div_le_iff₀ hc).mp hNe
  calc (N : ℝ) ^ (1 - ε) = (N : ℝ) / (N : ℝ) ^ ε := by
        rw [Real.rpow_sub hN0, Real.rpow_one]
    _ ≤ c * N := by
        rw [div_le_iff₀ hpos]
        nlinarith
    _ ≤ _ := hN a
