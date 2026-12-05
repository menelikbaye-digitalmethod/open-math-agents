import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1
import Mathlib

-- Credit: @Oceanswave
/-! Proves `WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R1.H1.R1.H2.R2.H2.R1.H1`: writes
`r ∈ [0, 1) ∩ ℚ` in lowest terms as `a / c` (`a = r.num.toNat`, `c = r.den`, `Nat.Coprime a c`),
and lifts the explicit bound on `(0, 1)` to `=O[𝓝[>] 0]` via `Ioo_mem_nhdsGT` and
`Real.rpow_natCast`. -/

open Complex Filter Asymptotics Topology


theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H1_R1_H2_R2_H2_R1.H1 := by
  intro h E _ r hr0 hr1 N
  have hn : 0 ≤ r.num := Rat.num_nonneg.mpr hr0
  have hcast : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg hn).symm
  have hden : (0 : ℝ) < r.den := by exact_mod_cast r.den_pos
  have hlt : r.num.toNat < r.den := by
    have h : (r.num.toNat : ℝ) / (r.den : ℝ) < 1 := by
      rw [← hcast]
      exact_mod_cast hr1
    exact_mod_cast (div_lt_one hden).mp h
  have hcop : Nat.Coprime r.num.toNat r.den := by
    convert r.reduced using 1 <;> omega
  obtain ⟨C,hC,hbound⟩ := h E r.num.toNat r.den r.den_pos hlt hcop N
  apply Asymptotics.IsBigO.of_bound C
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with y hy
  rw [hcast, Real.rpow_natCast, Real.norm_of_nonneg (pow_nonneg hy.1.le N)]
  exact hbound y hy.1 hy.2
