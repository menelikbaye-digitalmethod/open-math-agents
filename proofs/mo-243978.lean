import OMAStatements.S_mo_243978
import Mathlib

/- The differential equation is needed only at the left endpoint: the product
has right derivative zero there, but each of its right secant slopes is ≥ γ. -/
open Set Filter Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243978.main) := by
  rintro ⟨γ, hγ, g, f, g', h', H⟩
  obtain ⟨_, hf, _, hd, he, _⟩ := H 0 ⟨le_rfl, zero_le_one⟩
  have hf0 : f 0 = 0 := le_antisymm hf.2 hf.1
  have hlim := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioc (0 : ℝ) 1)
    (by simp)).mp (hd.mono Ioc_subset_Icc_self)
  rw [nhdsWithin_Ioc_eq_nhdsGT zero_lt_one] at hlim
  have hle : γ ≤ h' 0 := by
    apply ge_of_tendsto hlim
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)] with y hy hy1
    rw [slope_def_field, hf0, mul_zero, sub_zero, sub_zero]
    exact (le_div_iff₀ hy).mpr (H y ⟨hy.le, le_of_lt hy1⟩).2.2.2.2.2
  linarith
