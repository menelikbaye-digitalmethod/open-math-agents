import OMAReductions.R_oeis_a054763_R1
import Mathlib

/-!
Bridge for the limit 1/2: the integer bound (k+1)|2Z - N| < 2N forces N > 0 and gives
|Z/N - 1/2| = |2Z - N|/(2N) < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

open Filter

theorem OMA.a054763_bridge (f g : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |2 * ((f x : ℕ) : ℤ) - 1 * ((g x : ℕ) : ℤ)| < 2 * ((g x : ℕ) : ℤ)) :
    Tendsto (fun x : ℕ => (f x : ℝ) / (g x : ℝ)) atTop (nhds (1 / 2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  have h2' : ((k : ℝ) + 1) * |2 * (f x : ℝ) - 1 * (g x : ℝ)| < 2 * (g x : ℝ) := by
    exact_mod_cast h1
  have h2 : ((k : ℝ) + 1) * |2 * (f x : ℝ) - (g x : ℝ)| < 2 * (g x : ℝ) := by
    simpa only [one_mul] using h2'
  have hA := abs_nonneg (2 * (f x : ℝ) - (g x : ℝ))
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) < (g x : ℝ) := by
    have := mul_nonneg hk0.le hA
    linarith
  have hg2 : (0 : ℝ) < 2 * (g x : ℝ) := by linarith
  have heq : (f x : ℝ) / (g x : ℝ) - 1 / 2
      = (2 * (f x : ℝ) - (g x : ℝ)) / (2 * (g x : ℝ)) := by
    rw [div_sub_div _ _ hg.ne' (by norm_num : (2 : ℝ) ≠ 0)]
    ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hg2, div_lt_iff₀ hg2]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at hk
    linarith
  have h3 := mul_lt_mul_of_pos_left h2 hε
  have h4 := mul_nonneg (sub_nonneg.mpr hk'.le) hA
  nlinarith

theorem OMA.solution : OMA.R_oeis_a054763_R1.H1 := by
  intro h
  exact OMA.a054763_bridge
    (fun N => ((Finset.Icc 1 N).filter (fun k => OMA.S_oeis_a054763.a k = 0)).card)
    (fun N => N) h
