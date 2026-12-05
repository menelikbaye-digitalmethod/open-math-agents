import OMAStatements.S_mo_453430

open Matrix OMA.S_mo_453430

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_453430.main) := by
  intro h
  let Q : Matrix (Fin 2) (Fin 2) ℚ := !![1, 1 / 2; 0, 1]
  let R : Matrix (Fin 2) (Fin 2) ℚ := !![1, -1 / 2; 0, 1]
  let S : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 0, 1]
  have hQR : Q * R = 1 := by decide +kernel
  have hRS : R * R = intMatrix S := by decide +kernel
  have hQd : Q.det = 1 := by norm_num [Q, det_fin_two]
  obtain ⟨M, N, hM, hN, hfac, hlat⟩ := h 2 Q (by simp [hQd])
  let U := intMatrix M; let V := intMatrix N; let C := U⁻¹ * V⁻¹
  have dc (A : Matrix (Fin 2) (Fin 2) ℤ) : (intMatrix A).det = A.det := ((Int.castRingHom ℚ).map_det A).symm
  have hU : IsUnit U.det := isUnit_iff_ne_zero.2 (by rw [show U = intMatrix M from rfl, dc]; exact_mod_cast hM)
  have hV : IsUnit V.det := isUnit_iff_ne_zero.2 (by rw [show V = intMatrix N from rfl, dc]; exact_mod_cast hN)
  have hcol (j : Fin 2) : ∃ x y : Fin 2 → ℤ, C.col j = Q *ᵥ intVector x + R *ᵥ intVector y := by
    have hv : C.col j ∈ imageLattice C := ⟨Pi.single j 1, by
      change C *ᵥ intVector (Pi.single j 1) = C.col j
      rw [show intVector (Pi.single j 1) = Pi.single j 1 by ext i; by_cases e : i = j <;> simp [intVector, e], mulVec_single_one]⟩
    rwa [← hlat, sumLattice, inv_eq_right_inv hQR] at hv
  choose x y hxy using hcol
  let Z : Matrix (Fin 2) (Fin 2) ℤ := fun i j => (x j + S *ᵥ y j) i
  have hZ : R * C = intMatrix Z := by
    ext i j
    have hc : (R * C).col j = R *ᵥ C.col j := by simp only [← mulVec_single_one, mulVec_mulVec]
    rw [hxy, mulVec_add, mulVec_mulVec, mulVec_mulVec, mul_eq_one_comm.1 hQR, one_mulVec, hRS,
      show intMatrix S *ᵥ intVector (y j) = intVector (S *ᵥ y j) by ext k; simp [intVector, intMatrix, mulVec, dotProduct]] at hc
    change (R * C) i j = ((x j i + (S *ᵥ y j) i : ℤ) : ℚ)
    simpa only [col_apply, Pi.add_apply, intVector, Int.cast_add] using congrFun hc i
  have hI : V * U * Q * (R * C) = 1 := by
    rw [mul_assoc (V * U) Q, ← mul_assoc Q R, hQR, one_mul, mul_assoc V U, mul_nonsing_inv_cancel_left _ _ hU, mul_nonsing_inv _ hV]
  have hp : N.det * M.det * Z.det = 1 := by
    have hd := congrArg det hI
    rw [hZ, det_mul, det_mul, det_mul, hQd, mul_one, det_one] at hd
    change (intMatrix N).det * (intMatrix M).det * (intMatrix Z).det = 1 at hd
    rw [dc, dc, dc] at hd; exact_mod_cast hd
  have hinv : V⁻¹ = intMatrix N⁻¹ := inv_eq_right_inv <| by
    change N.map (Int.castRingHom ℚ) * (N⁻¹).map (Int.castRingHom ℚ) = 1
    rw [← Matrix.map_mul, mul_nonsing_inv _ (isUnit_iff_dvd_one.2 ⟨M.det * Z.det, by rw [← mul_assoc, hp]⟩)]; simp
  have hd1 : (Q 0 1).den = 1 := by
    rw [hfac, hinv]; change ((M.map (Int.castRingHom ℚ) * (N⁻¹).map (Int.castRingHom ℚ)) 0 1).den = 1
    rw [← Matrix.map_mul]; exact Rat.den_intCast _
  have hd2 : (Q 0 1).den = 2 := by norm_num [Q]
  omega
