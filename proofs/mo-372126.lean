import OMAStatements.S_mo_372126

open OMA.S_mo_372126

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_372126.main) := by
  intro hmain
  let P : Polynomial ℂ := Polynomial.X ^ 2 - Polynomial.C 2 * Polynomial.X + Polynomial.C 2
  have hdeg : P.natDegree = 2 := by
    dsimp [P]
    compute_degree!
  have hc0 : P.coeff 0 = 2 := by
    dsimp [P]
    simp
  have hc2 : P.coeff 2 = 1 := by
    dsimp [P]
    simp [Polynomial.coeff_X_pow]
  have hfac : factor 2 P = 5 / 3 := by
    rw [factor, hc0, hc2]
    have hn2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    have hn1 : ‖(1 : ℂ)‖ = 1 := by norm_num
    rw [hn2, hn1]
    norm_num
  have hderiv : P.derivative = 2 * Polynomial.X - 2 := by
    dsimp [P]
    simp [map_ofNat]
    ring
  have homit : ∀ z : ℂ, ‖z‖ < 1 → P.eval z ≠ 1 := by
    intro z hz hpeq
    have hsq : (z - 1) ^ 2 = 0 := by
      have hev : P.eval z = z ^ 2 - 2 * z + 2 := by simp [P]
      linear_combination hpeq - hev
    have hz1 : z = 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
    rw [hz1, norm_one] at hz
    norm_num at hz
  have h56 : ‖(5 / 6 : ℂ)‖ < 1 := by
    rw [show (5 / 6 : ℂ) = ((5 / 6 : ℝ) : ℂ) by norm_num, Complex.norm_real,
      Real.norm_of_nonneg (by norm_num)]
    norm_num
  have hbot := hmain 2 P 1 (by norm_num) hdeg homit 0 (5 / 6) (by norm_num) h56
  apply hbot
  rw [hfac, hderiv]
  simp [P]
  norm_num
