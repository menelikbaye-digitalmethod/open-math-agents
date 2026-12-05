import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Credit: @parton69 (CurioSAI Lab), Codex, gpt-6.2-sol.

theorem OMA.solution :
    OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H3 := by
  intro a s x hs ha hx0 hx1 hrec
  have ha2 : (a / 2) ^ 2 ≤ s ^ 2 := by
    have hab : |a / 2| ≤ s := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith only [ha]
    exact sq_le_sq.mpr (by simpa only [abs_of_nonneg hs] using hab)
  -- The quadratic energy is multiplied by s² in each recurrence step.
  have energy (k : ℕ) :
      x (k + 1) ^ 2 - a * x (k + 1) * x k + s ^ 2 * x k ^ 2 = (s ^ (k + 1)) ^ 2 := by
    induction k with
    | zero => simp only [Nat.zero_add, hx0, hx1, pow_one]; ring
    | succ k ih =>
      calc
        _ = s ^ 2 * (x (k + 1) ^ 2 - a * x (k + 1) * x k + s ^ 2 * x k ^ 2) := by
          rw [hrec k]
          ring
        _ = _ := by rw [ih, pow_succ s (k + 1)]; ring
  have deviation (k : ℕ) : |x (k + 1) - (a / 2) * x k| ≤ s ^ (k + 1) := by
    have hnonneg := mul_nonneg (sub_nonneg.mpr ha2) (sq_nonneg (x k))
    have he : (x (k + 1) - (a / 2) * x k) ^ 2 ≤ (s ^ (k + 1)) ^ 2 := by
      nlinarith only [energy k, hnonneg]
    simpa only [abs_of_nonneg (pow_nonneg hs _)] using sq_le_sq.mp he
  intro k
  induction k with
  | zero => simp [hx0]
  | succ k ih =>
    calc
      |x (k + 1)| = |(a / 2) * x k + (x (k + 1) - (a / 2) * x k)| := by congr 1; ring
      _ ≤ |(a / 2) * x k| + |x (k + 1) - (a / 2) * x k| := abs_add_le _ _
      _ ≤ s * ((k + 1 : ℝ) * s ^ k) + s ^ (k + 1) := by
        rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        exact add_le_add (mul_le_mul (by linarith only [ha]) ih (abs_nonneg _) hs) (deviation k)
      _ = _ := by push_cast; rw [pow_succ s k]; ring
