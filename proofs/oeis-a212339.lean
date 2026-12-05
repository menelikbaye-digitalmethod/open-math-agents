import OMAStatements.S_oeis_a212339

open OMA.S_oeis_a212339 PowerSeries

noncomputable def D : PowerSeries ℚ := 1 - X ^ 1 - X ^ 2 - C 2 * X ^ 3

theorem se (f : ℕ → ℚ) : D * mk (shortBranches f) = mk f := by
  ext (_ | _ | _ | k) <;> simp [D, sub_mul, mul_assoc, coeff_X_pow_mul', shortBranches] <;> ring

theorem OMA.solution : type_of% @OMA.S_oeis_a212339.main := by
  have Hz : D * zeroMarks = 1 := by rw [zeroMarks, se]; ext; simp [coeff_one]
  have Ha : D * mk a = markedRoot := by rw [a, se]; ext; simp
  have HD : D = (1 - 2 * X) * (1 + X + X ^ 2) := by rw [D, map_ofNat C 2]; ring
  rw [← mul_pow, ← HD, show D ^ 3 * mk a = D ^ 2 * (D * mk a) by ring, Ha, markedRoot,
    show D ^ 2 * (X * ((zeroMarks - shortLeft) * zeroMarks)) = X * ((D * zeroMarks - D * shortLeft) * (D * zeroMarks)) by ring,
    Hz, D, shortLeft, map_ofNat C 2]
  ring
