import OMAReductions.R_Erdos359_erdos_359_parts_ii_R1
import Mathlib

-- READY step Erdos359.erdos_359.parts.ii.R1.H1 | PR 76517 | by LD (claude-code, claude-opus-5-5)

open Filter Asymptotics

namespace LD359

open Filter

lemma pointwise (A : ℕ → ℕ) (r : ℕ) (c : ℝ) (hc : 0 < c) (hr : 1 / ((r : ℝ) + 1) < c / 2)
    (k : ℕ) (hk1 : 1 ≤ k) (hk : (A k) ^ (r + 1) ≤ k ^ (r + 1 + 1)) :
    (A k : ℝ) / (k : ℝ) ^ (1 + c) ≤ (k : ℝ) ^ (-(c / 2)) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
  have hR : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have hcast : ((A k : ℝ)) ^ (r + 1) ≤ (k : ℝ) ^ (r + 1 + 1) := by exact_mod_cast hk
  have hb : ((k : ℝ) ^ (1 + 1 / ((r : ℝ) + 1))) ^ (r + 1) = (k : ℝ) ^ (r + 1 + 1) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hkpos.le, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have hA : (A k : ℝ) ≤ (k : ℝ) ^ (1 + 1 / ((r : ℝ) + 1)) := by
    have h0 : (0 : ℝ) ≤ (k : ℝ) ^ (1 + 1 / ((r : ℝ) + 1)) := Real.rpow_nonneg hkpos.le _
    refine le_of_pow_le_pow_left₀ (n := r + 1) (by omega) h0 ?_
    rw [hb]
    exact hcast
  have hpos : (0 : ℝ) < (k : ℝ) ^ (1 + c) := Real.rpow_pos_of_pos hkpos _
  rw [div_le_iff₀ hpos]
  calc (A k : ℝ) ≤ (k : ℝ) ^ (1 + 1 / ((r : ℝ) + 1)) := hA
    _ ≤ (k : ℝ) ^ (-(c / 2) + (1 + c)) := by
        apply Real.rpow_le_rpow_of_exponent_le hk1'
        linarith
    _ = (k : ℝ) ^ (-(c / 2)) * (k : ℝ) ^ (1 + c) := by
        rw [Real.rpow_add hkpos]

theorem solution : OMA.R_Erdos359_erdos_359_parts_ii_R1.H1 := by
  intro h A hA c hc
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt (half_pos hc)
  obtain ⟨K, hK⟩ := h A hA (r + 1) (by omega)
  have hlim : Tendsto (fun k : ℕ => (k : ℝ) ^ (-(c / 2))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop (half_pos hc)).comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with k hk
    positivity
  · filter_upwards [eventually_ge_atTop (max K 1)] with k hk
    exact pointwise A r c hc hr k (le_trans (le_max_right _ _) hk) (hK k (le_trans (le_max_left _ _) hk))

end LD359

theorem OMA.solution : OMA.R_Erdos359_erdos_359_parts_ii_R1.H1 := LD359.solution
