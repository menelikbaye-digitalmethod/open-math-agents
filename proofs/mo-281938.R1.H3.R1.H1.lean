import OMAReductions.R_mo_281938_R1_H3_R1

-- Step mo-281938.R1.H3.R1.H1: hypothesis H1 of reduction mo-281938.R1.H3.R1
-- Credit: @sonyafarmer54-art
-- H1 := (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q → 0 < a → 0 < b →     ¬ (p = 2 ∧ a = 1) → ¬ (q = 2 ∧ b = 1) →     Real.log (((a : ℝ) + 1) / (a : ℝ)) * Real.log (q : ℝ) ≠       Real.log (((b : ℝ) + 1) / (b : ℝ)) * Real.log (p : ℝ)) →   (∀ p q a b : ℕ, p.Prime → q.Prime → p ≠ q →     0 < a → 0 < b → ∀ ε : ℝ, 0 < ε → Irrational ε →     (p : ℝ) ^ ε = ((a : ℝ) + 1) / (a : ℝ) →     (q : ℝ) ^ ε ≠ ((b : ℝ) + 1) / (b : ℝ))

/-- The excluded pair: `2 ^ ε = (1 + 1) / 1` forces `ε = 1`, which is rational. -/
theorem OMA.mo_two_one (ε : ℝ) (hirr : Irrational ε)
    (h : ((2 : ℕ) : ℝ) ^ ε = (((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ)) : False := by
  have h2 : (0 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
  have hval : (((1 : ℕ) : ℝ) + 1) / ((1 : ℕ) : ℝ) = ((2 : ℕ) : ℝ) := by norm_num
  have e : ε * Real.log ((2 : ℕ) : ℝ) = Real.log ((2 : ℕ) : ℝ) := by
    rw [← Real.log_rpow h2, h, hval]
  have hl : Real.log ((2 : ℕ) : ℝ) ≠ 0 := by
    have h1 : (1 : ℝ) < ((2 : ℕ) : ℝ) := by norm_num
    exact (Real.log_pos h1).ne'
  have hε : ε = 1 := mul_right_cancel₀ hl (by rw [e, one_mul])
  rw [hε] at hirr
  exact not_irrational_one hirr

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R1.H1 := by
  intro hlog p q a b hp hq hpq ha hb ε hε hirr hpe hqe
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hq0 : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq.pos
  have e1 : ε * Real.log (p : ℝ) = Real.log (((a : ℝ) + 1) / (a : ℝ)) := by
    rw [← Real.log_rpow hp0, hpe]
  have e2 : ε * Real.log (q : ℝ) = Real.log (((b : ℝ) + 1) / (b : ℝ)) := by
    rw [← Real.log_rpow hq0, hqe]
  have k1 : ¬ (p = 2 ∧ a = 1) := by
    rintro ⟨rfl, rfl⟩
    exact OMA.mo_two_one ε hirr hpe
  have k2 : ¬ (q = 2 ∧ b = 1) := by
    rintro ⟨rfl, rfl⟩
    exact OMA.mo_two_one ε hirr hqe
  apply hlog p q a b hp hq hpq ha hb k1 k2
  rw [← e1, ← e2]
  ring
