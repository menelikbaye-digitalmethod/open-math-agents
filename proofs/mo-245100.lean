import OMAStatements.S_mo_245100
import Mathlib
open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_245100.main := by
  intro 𝕜 E ι _ _ _ l f g
  rw [Metric.tendsto_nhds]
  simp only [dist_eq_norm]
  constructor
  · intro h B ⟨R, hR⟩ ε he
    let C := max R 1
    have hc : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right ..)
    filter_upwards [h (ε / C) (div_pos he hc)] with i hi
    intro x hx
    calc
      ‖f i x - g x‖ ≤ ‖f i - g‖ * ‖x‖ := (f i - g).le_opNorm x
      _ ≤ ‖f i - g‖ * C :=
        mul_le_mul_of_nonneg_left ((hR x hx).trans (le_max_left ..)) (norm_nonneg _)
      _ < ε := (lt_div_iff₀ hc).mp hi
  · intro h ε he
    filter_upwards [h {x | ‖x‖ ≤ 1} ⟨1, fun _ hx => hx⟩ (ε / 2) (half_pos he)] with i hi
    apply lt_of_le_of_lt _ (half_lt_self he)
    apply (f i - g).opNorm_le_bound (by positivity)
    intro x
    by_cases hx : x = 0
    · simp [hx]
    have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    let a : 𝕜 := ((‖x‖⁻¹ : ℝ) : 𝕜)
    have ha : ‖a‖ = ‖x‖⁻¹ := by simp [a]
    have hb : ‖a • x‖ ≤ 1 := by simp [norm_smul, ha, hn]
    have ht := (hi (a • x) hb).le
    change ‖(f i - g) (a • x)‖ ≤ ε / 2 at ht
    rw [map_smul, norm_smul, ha, ← div_eq_inv_mul] at ht
    exact (div_le_iff₀ (norm_pos_iff.mpr hx)).mp ht
