import OMAReductions.R_Erdos1201_erdos_1201_R3
import Mathlib

open Nat Filter Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos1201_erdos_1201_R3.H1 := by
  intro hcore ε hε η hη
  obtain ⟨t, ht0, htη⟩ := EReal.lt_iff_exists_real_btwn.mp hη
  have ht0' : (0 : ℝ) < t := EReal.coe_pos.mp ht0
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt ht0'
  obtain ⟨k, N₀, hb⟩ := hcore ε hε (m + 1) (Nat.succ_pos m)
  refine ⟨k, ?_⟩
  have hmR : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hev : ∀ᶠ x : ℕ in atTop, (((1 - 1 / ((m : ℝ) + 1)) : ℝ) : EReal) ≤
      (((count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) / (x : ℝ)) : EReal) := by
    rw [eventually_atTop]
    refine ⟨max N₀ 1, fun x hx => ?_⟩
    have hxN : N₀ ≤ x := le_trans (le_max_left _ _) hx
    have hx1 : 1 ≤ x := le_trans (le_max_right _ _) hx
    have hxR : (0 : ℝ) < x := by exact_mod_cast hx1
    have h := hb x hxN
    rw [Nat.add_sub_cancel] at h
    have h' : (m : ℝ) * x ≤ ((m : ℝ) + 1) *
        (count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) := by exact_mod_cast h
    have hq : (1 - 1 / ((m : ℝ) + 1)) ≤ (count (· ∈ Erdos1201.Erdos1201Set ε k) x : ℝ) / (x : ℝ) := by
      rw [le_div_iff₀ hxR]
      have e : (1 - 1 / ((m : ℝ) + 1)) * x = (m : ℝ) * x / ((m : ℝ) + 1) := by
        field_simp; try ring
      rw [e, div_le_iff₀ hmR]
      linarith
    first
      | exact EReal.coe_le_coe_iff.mpr hq
      | (rw [← EReal.coe_div]; exact EReal.coe_le_coe_iff.mpr hq)
  have hle1 : (1 - η : EReal) ≤ (((1 - 1 / ((m : ℝ) + 1)) : ℝ) : EReal) := by
    rw [EReal.coe_sub, EReal.coe_one]
    apply EReal.sub_le_sub le_rfl
    exact le_of_lt (lt_trans (EReal.coe_lt_coe_iff.mpr hm) htη)
  exact le_trans hle1 (Filter.le_liminf_of_le (by isBoundedDefault) hev)
