import OMAStatements.S_mo_55096
import Mathlib

open OMA.S_mo_55096

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_55096.main) := by
  intro hyp
  let d := (inferInstance : MetricSpace ℝ)
  let s := Equiv.swap (0 : ℝ) 1
  let e := MetricSpace.induced s s.injective d
  obtain ⟨m, j, _, _, h₀, h₁, _⟩ := hyp ℝ d e
  have hpos : 0 < m.dist 0 1 := (@dist_pos ℝ m 0 1).2 zero_ne_one
  obtain ⟨a, ha, hA⟩ := h₀ 0 (m.dist 0 1 / 2) (by linarith)
  obtain ⟨b, hb, hB⟩ := h₁ 1 (m.dist 0 1 / 2) (by linarith)
  let z := min (min a b) 1 / 2
  have hz : 0 < z := by dsimp [z]; positivity
  have hz' : z < min (min a b) 1 := by dsimp [z] at *; linarith
  have hza := hz'.trans_le ((min_le_left _ _).trans (min_le_left a b))
  have hzb := hz'.trans_le ((min_le_left _ _).trans (min_le_right a b))
  have hz1 := hz'.trans_le (min_le_right _ _)
  have hs : s z = z := Equiv.swap_apply_of_ne_of_ne hz.ne' hz1.ne
  have hdist : dist (0 : ℝ) z = z := by rw [Real.dist_eq, zero_sub, abs_neg, abs_of_pos hz]
  have hsmall := hA z (by change dist (0 : ℝ) z < a; rwa [hdist])
  have hsmall' := hB z (by
    change dist (s 1) (s z) < b
    rw [hs, show s 1 = 0 from Equiv.swap_apply_right _ _, hdist]
    exact hzb)
  linarith [m.dist_triangle 0 z 1, m.dist_comm z 1]
