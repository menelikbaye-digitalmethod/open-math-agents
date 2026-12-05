import OMAReductions.R_oeis_a331784_R2
import Mathlib

theorem OMA.solution : OMA.R_oeis_a331784_R2.H1 := by
  intro hcore
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := hcore (j + 1) (by omega)
  refine ⟨N₀, fun n hn => ?_⟩
  obtain ⟨ha, h1, h2⟩ := hN n hn
  set a := OMA.S_oeis_a331784.a n
  set b := OMA.S_oeis_a331784.b n
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hj1 : (0 : ℝ) < (j : ℝ) + 1 := by positivity
  have a1 : ((j : ℝ) + 1) * b ≤ ((j : ℝ) + 1 + 1) * a := by exact_mod_cast h1
  have a2 : ((j : ℝ) + 1) * a ≤ ((j : ℝ) + 1 + 1) * b := by exact_mod_cast h2
  have hK : (0 : ℝ) < ((j : ℝ) + 1) * a := by positivity
  have e : (b : ℝ) / a - 1 = (((j : ℝ) + 1) * b - ((j : ℝ) + 1) * a) / (((j : ℝ) + 1) * a) := by
    field_simp
  rw [Real.dist_eq, e, abs_div, abs_of_pos hK, div_lt_iff₀ hK, abs_lt]
  have hεa : (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * a) = a := by
    field_simp
  have hlt : (a : ℝ) < ε * (((j : ℝ) + 1) * a) := by
    calc (a : ℝ) = (1 / ((j : ℝ) + 1)) * (((j : ℝ) + 1) * a) := hεa.symm
      _ < ε * (((j : ℝ) + 1) * a) := mul_lt_mul_of_pos_right hj hK
  have hb0 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  constructor <;> nlinarith
