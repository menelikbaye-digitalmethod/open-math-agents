import OMAStatements.S_mo_56914
import Mathlib

open OMA.S_mo_56914

theorem OMA.solution : type_of% @OMA.S_mo_56914.main := by
  intro x y z hx hy hz h1 h2 h3
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (z ^ 2 - x ^ 2 - y ^ 2) / (3 * x) := ⟨_, rfl⟩
  have hp' : 3 * x * p = z ^ 2 - x ^ 2 - y ^ 2 := by rw [hp]; field_simp
  have hD : 0 < 4 / 9 * y ^ 2 - p ^ 2 := by
    have e : 4 / 9 * y ^ 2 - p ^ 2 = ((x + y) ^ 2 - z ^ 2) * (z ^ 2 - (x - y) ^ 2) / (9 * x ^ 2) := by
      rw [hp]; field_simp; ring
    rw [e]
    have f1 : 0 < (x + y) ^ 2 - z ^ 2 := by nlinarith
    have f2 : 0 < z ^ 2 - (x - y) ^ 2 := by nlinarith
    positivity
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = Real.sqrt (4 / 9 * y ^ 2 - p ^ 2) := ⟨_, rfl⟩
  have hq2 : q ^ 2 = 4 / 9 * y ^ 2 - p ^ 2 := by rw [hq]; exact Real.sq_sqrt hD.le
  have hq0 : 0 < q := by rw [hq]; exact Real.sqrt_pos.mpr hD
  refine ⟨(2 * x / 3, 0), (p, q), (-(2 * x / 3) - p, -q), ?_, ?_, ?_, ?_⟩
  · dsimp only
    have : (p - 2 * x / 3) * (-q - 0) - (q - 0) * (-(2 * x / 3) - p - 2 * x / 3) = 2 * x * q := by ring
    rw [this]
    positivity
  · dsimp only
    rw [show (2 * x / 3 - (p + (-(2 * x / 3) - p)) / 2) ^ 2 + (0 - (q + -q) / 2) ^ 2 = x ^ 2 by ring]
    exact Real.sqrt_sq hx.le
  · dsimp only
    rw [show (p - (2 * x / 3 + (-(2 * x / 3) - p)) / 2) ^ 2 + (q - (0 + -q) / 2) ^ 2 = y ^ 2 by
      linear_combination (9 / 4) * hq2]
    exact Real.sqrt_sq hy.le
  · dsimp only
    rw [show (-(2 * x / 3) - p - (2 * x / 3 + p) / 2) ^ 2 + (-q - (0 + q) / 2) ^ 2 = z ^ 2 by
      linear_combination (9 / 4) * hq2 + hp']
    exact Real.sqrt_sq hz.le
