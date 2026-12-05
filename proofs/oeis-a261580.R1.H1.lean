import OMAReductions.R_oeis_a261580_R1
import Mathlib

/-!
Bridge for the limit 7/24: the integer bound (k+1)|24E - 7pi| < 24pi forces pi > 0 and gives
|E/pi - 7/24| = |24E - 7pi|/(24pi) < 1/(k+1); every epsilon > 0 exceeds some 1/(k+1).
-/

open Filter

theorem OMA.a261580_bridge (f g : ℕ → ℕ)
    (h : ∀ k : ℕ, ∃ N : ℕ, ∀ x ≥ N,
      ((k : ℤ) + 1) * |24 * ((f x : ℕ) : ℤ) - 7 * ((g x : ℕ) : ℤ)| < 24 * ((g x : ℕ) : ℤ)) :
    Tendsto (fun x : ℕ => (f x : ℝ) / (g x : ℝ)) atTop (nhds (7 / 24)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := h k
  refine ⟨N, fun x hx => ?_⟩
  have h1 := hN x hx
  have h2 : ((k : ℝ) + 1) * |24 * (f x : ℝ) - 7 * (g x : ℝ)| < 24 * (g x : ℝ) := by
    exact_mod_cast h1
  have hA := abs_nonneg (24 * (f x : ℝ) - 7 * (g x : ℝ))
  have hk0 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hg : (0 : ℝ) < (g x : ℝ) := by
    have := mul_nonneg hk0.le hA
    linarith
  have heq : (f x : ℝ) / (g x : ℝ) - 7 / 24
      = (24 * (f x : ℝ) - 7 * (g x : ℝ)) / (24 * (g x : ℝ)) := by
    rw [div_sub_div _ _ hg.ne' (by norm_num : (24 : ℝ) ≠ 0)]
    ring
  rw [Real.dist_eq, heq, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 24 * (g x : ℝ)),
    div_lt_iff₀ (by positivity)]
  have hk' : 1 < ε * ((k : ℝ) + 1) := by
    rw [div_lt_iff₀ hk0] at hk
    linarith
  have h3 := mul_lt_mul_of_pos_left h2 hε
  have h4 := mul_nonneg (sub_nonneg.mpr hk'.le) hA
  nlinarith

theorem OMA.solution : OMA.R_oeis_a261580_R1.H1 := by
  intro h
  exact OMA.a261580_bridge
    (fun x => {p : ℕ | p.Prime ∧ p ≤ x ∧ Odd (OMA.S_oeis_a261580.entryPoint p)}.ncard)
    Nat.primeCounting h
