import OMAStatements.S_mo_128670

-- Problem: An expression with an alternating trilinear form, written in terms of the determinant
-- and a symmetric bilinear form (MathOverflow 128670)
-- Credit: @yhay81
--
-- Counterexample: F = ℚ, V = ℚ³, f = det (rows), σ = 0. For x = y = the standard basis,
-- f x * f y = 1, while c * det (σ (x i) (y j)) = c * det 0 = 0 for every c.

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_128670.main) := by
  intro h
  obtain ⟨c, hc⟩ := h ℚ (Fin 3 → ℚ) Matrix.detRowAlternating 0 (fun _ _ => rfl)
  have h1 := hc (1 : Matrix (Fin 3) (Fin 3) ℚ) (1 : Matrix (Fin 3) (Fin 3) ℚ)
  change Matrix.det (1 : Matrix (Fin 3) (Fin 3) ℚ) * Matrix.det 1 =
    c * Matrix.det (0 : Matrix (Fin 3) (Fin 3) ℚ) at h1
  simpa using h1
