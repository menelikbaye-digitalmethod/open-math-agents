import OMAStatements.S_mo_463783

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_463783.main) := fun h => by
  let z : ℂ := ⟨-1 / 4, √15 / 4⟩
  have s := Real.sq_sqrt (show (0 : ℝ) ≤ 15 by norm_num)
  have q : 2 * z ^ 2 + z + 2 = 0 := by apply Complex.ext <;> norm_num [z, sq, Complex.mul_re, Complex.mul_im] <;> nlinarith
  have h5 := h (Polynomial.X ^ 2 + 1) 5 (by decide) z
    (by rw [Complex.norm_def, Real.sqrt_eq_one, Complex.normSq_apply]; dsimp [z]; nlinarith)
    (by norm_num [Finset.sum_range_succ, show (2 : ℤ).toNat = 2 from rfl]; linear_combination q)
  have : 16 * z ^ 5 = 5 * z - 14 := by linear_combination (8 * z ^ 3 - 4 * z ^ 2 - 6 * z + 7) * q
  grind
