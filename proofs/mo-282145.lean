import OMAStatements.S_mo_282145
import Mathlib
open Filter Topology MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_282145.main := by
  intro a b v x y ha hb hv hx hy Ω m P hp h
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, integral_const, probReal_univ, one_smul] at h
  have ht : Tendsto (fun n : ℕ => (a/v)*(n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop (div_pos ha hv)
  have hf : ⌊x/a⌋₊ = 0 := Nat.floor_eq_zero.mpr (by rw [div_lt_iff₀ ha]; simpa using hx.2)
  have he : (fun n : ℕ => ((⌊(x+v*((a/v)*(n:ℝ)))/a⌋₊ : ℕ) : ℝ) / ((a/v)*(n:ℝ))) =ᶠ[atTop] (fun _ => v/a) := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    have heq : (x+v*((a/v)*(n:ℝ)))/a = x/a + (n:ℝ) := by field_simp
    rw [heq, Nat.floor_add_natCast (div_nonneg hx.1.le ha.le), hf, zero_add]
    field_simp
  have hc : v/a = v/(2*a) := tendsto_nhds_unique tendsto_const_nhds ((h.comp ht).congr' he)
  field_simp at hc
  linarith
