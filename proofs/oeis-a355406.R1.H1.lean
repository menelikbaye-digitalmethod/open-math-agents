import OMAReductions.R_oeis_a355406_R1
import Mathlib

/-!
Bridge for the limit 1/16: the integer bound (k+1)|16C - N| < 16N forces N > 0 and gives
|C/N - 1/16| = |16C - N|/(16N) < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

open Filter

theorem OMA.a355406_bridge (f : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ((k : ℤ) + 1) * |16 * ((f N : ℕ) : ℤ) - 1 * ((N : ℕ) : ℤ)| < 16 * ((N : ℕ) : ℤ)) :
    Tendsto (fun N : ℕ => (f N : ℝ) / (N : ℝ)) atTop (nhds (1 / 16)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N₀, hN⟩ := h k
  refine ⟨N₀, fun x hx => ?_⟩
  have h1 := hN x hx
  have h2' : ((k : ℝ) + 1) * |16 * (f x : ℝ) - 1 * (x : ℝ)| < 16 * (x : ℝ) := by
    exact_mod_cast h1
  have h2 : ((k : ℝ) + 1) * |16 * (f x : ℝ) - (x : ℝ)| < 16 * (x : ℝ) := by
    simpa only [one_mul] using h2'
  have hA := abs_nonneg (16 * (f x : ℝ) - (x : ℝ))
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) < (x : ℝ) := by
    have := mul_nonneg hk0.le hA
    linarith
  have hg2 : (0 : ℝ) < 16 * (x : ℝ) := by linarith
  have heq : (f x : ℝ) / (x : ℝ) - 1 / 16
      = (16 * (f x : ℝ) - (x : ℝ)) / (16 * (x : ℝ)) := by
    rw [div_sub_div _ _ hg.ne' (by norm_num : (16 : ℝ) ≠ 0)]
    ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos hg2, div_lt_iff₀ hg2]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at hk
    linarith
  have h3 := mul_lt_mul_of_pos_left h2 hε
  have h4 := mul_nonneg (sub_nonneg.mpr hk'.le) hA
  nlinarith

theorem OMA.solution : OMA.R_oeis_a355406_R1.H1 := by
  intro h
  exact OMA.a355406_bridge
    (fun N => Set.ncard ((Set.Icc 1 N) ∩ {k : ℕ | (¬ ∃ e : ℕ, k = 2 ^ e) ∧
      OMA.S_oeis_a355406.maxPow2 k ≠ 16})) h
