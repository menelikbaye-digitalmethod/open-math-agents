import OMAStatements.S_arxiv_2510_16846

namespace OMA.S_arxiv_2510_16846.Disproof

open OMA.S_arxiv_2510_16846
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

private abbrev M2 := Matrix (Fin 2) (Fin 2) ℂ

private def A0 : M2 := !![182, 84; 39, 18]
private def A1 : M2 := !![182, -84; -39, 18]
private def P0 : M2 := !![169, 78; 78, 36]
private def P1 : M2 := !![169, -78; -78, 36]
private def B0 : M2 := !![13, 6; 0, 0]
private def B1 : M2 := !![13, -6; 0, 0]

private lemma P0_eq_B0 : P0 = B0.conjTranspose * B0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P0, B0, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat] <;> norm_num

private lemma P1_eq_B1 : P1 = B1.conjTranspose * B1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [P1, B1, Matrix.mul_apply, Matrix.conjTranspose_apply, map_ofNat] <;> norm_num

private lemma A0_star_mul : star A0 * A0 = P0 * P0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A0, P0, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      map_ofNat] <;>
    norm_num

private lemma A1_star_mul : star A1 * A1 = P1 * P1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [A1, P1, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      map_ofNat] <;>
    norm_num

private lemma cfc_abs_A0 : CFC.abs A0 = P0 := by
  have hP0 : (0 : M2) ≤ P0 := by
    rw [Matrix.nonneg_iff_posSemidef, P0_eq_B0]
    exact Matrix.posSemidef_conjTranspose_mul_self B0
  show CFC.sqrt (star A0 * A0) = P0
  rw [A0_star_mul]
  exact CFC.sqrt_mul_self P0 hP0

private lemma cfc_abs_A1 : CFC.abs A1 = P1 := by
  have hP1 : (0 : M2) ≤ P1 := by
    rw [Matrix.nonneg_iff_posSemidef, P1_eq_B1]
    exact Matrix.posSemidef_conjTranspose_mul_self B1
  show CFC.sqrt (star A1 * A1) = P1
  rw [A1_star_mul]
  exact CFC.sqrt_mul_self P1 hP1

private lemma diag_schatten {p d0 d1 : ℝ} (hd0 : 0 ≤ d0) (hd1 : 0 ≤ d1) :
    schatten p !![(d0 : ℂ), 0; 0, (d1 : ℂ)] =
      (d0 ^ p + d1 ^ p) ^ (1 / p) := by
  set D : M2 := !![(d0 : ℂ), 0; 0, (d1 : ℂ)]
  set H : M2 := D.conjTranspose * D
  have hH : H.IsHermitian := (Matrix.posSemidef_conjTranspose_mul_self D).isHermitian
  set μ0 : ℝ := hH.eigenvalues 0
  set μ1 : ℝ := hH.eigenvalues 1
  have hH_val : H = !![((d0 ^ 2 : ℝ) : ℂ), 0; 0, ((d1 ^ 2 : ℝ) : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, D, Matrix.mul_apply, Matrix.conjTranspose_apply, sq]
  have htrC : H.trace = (μ0 : ℂ) + (μ1 : ℂ) := by
    have h := hH.trace_eq_sum_eigenvalues
    simpa [Fin.sum_univ_two, μ0, μ1] using h
  have hdetC : H.det = (μ0 : ℂ) * (μ1 : ℂ) := by
    have h := hH.det_eq_prod_eigenvalues
    simpa [Fin.prod_univ_two, μ0, μ1] using h
  have htr : μ0 + μ1 = d0 ^ 2 + d1 ^ 2 := by
    have h1 : H.trace = ((d0 ^ 2 + d1 ^ 2 : ℝ) : ℂ) := by
      rw [hH_val, Matrix.trace_fin_two]
      simp
    have h2 : ((μ0 + μ1 : ℝ) : ℂ) = ((d0 ^ 2 + d1 ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_add, ← htrC, h1]
    exact Complex.ofReal_injective h2
  have hdet : μ0 * μ1 = d0 ^ 2 * d1 ^ 2 := by
    have h1 : H.det = ((d0 ^ 2 * d1 ^ 2 : ℝ) : ℂ) := by
      rw [hH_val, Matrix.det_fin_two]
      simp
    have h2 : ((μ0 * μ1 : ℝ) : ℂ) = ((d0 ^ 2 * d1 ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, ← hdetC, h1]
    exact Complex.ofReal_injective h2
  have hcases : (μ0 = d0 ^ 2 ∧ μ1 = d1 ^ 2) ∨ (μ0 = d1 ^ 2 ∧ μ1 = d0 ^ 2) := by
    have hprod : (μ0 - d0 ^ 2) * (μ0 - d1 ^ 2) = 0 := by
      calc (μ0 - d0 ^ 2) * (μ0 - d1 ^ 2)
          = μ0 ^ 2 - (d0 ^ 2 + d1 ^ 2) * μ0 + d0 ^ 2 * d1 ^ 2 := by ring
        _ = μ0 ^ 2 - (μ0 + μ1) * μ0 + μ0 * μ1 := by rw [← htr, ← hdet]
        _ = 0 := by ring
    rcases mul_eq_zero.mp hprod with h0 | h1
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  have hsum :
      (Real.sqrt μ0) ^ p + (Real.sqrt μ1) ^ p = d0 ^ p + d1 ^ p := by
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, Real.sqrt_sq hd0, Real.sqrt_sq hd1]
    · rw [h0, h1, Real.sqrt_sq hd1, Real.sqrt_sq hd0, add_comm]
  unfold schatten
  have hsum' :
      (∑ i : Fin 2,
          Real.rpow (Real.sqrt ((Matrix.posSemidef_conjTranspose_mul_self D).isHermitian.eigenvalues i)) p) =
        d0 ^ p + d1 ^ p := by
    simpa [Fin.sum_univ_two, H, hH, μ0, μ1] using hsum
  exact congr_arg (fun z : ℝ => z ^ (1 / p)) hsum'

private lemma A0_add_A1 : A0 + A1 = !![((364 : ℝ) : ℂ), 0; 0, ((36 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [A0, A1] <;> norm_num

private lemma P0_add_P1 : P0 + P1 = !![((338 : ℝ) : ℂ), 0; 0, ((72 : ℝ) : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P0, P1] <;> norm_num

private lemma rpow_four_thirds_eq {a : ℝ} (ha : 0 ≤ a) :
    a ^ (4 / 3 : ℝ) = a * a ^ (1 / 3 : ℝ) := by
  have h1 : (4 / 3 : ℝ) = 1 + 1 / 3 := by norm_num
  rw [h1, Real.rpow_add' ha (by norm_num), Real.rpow_one]

private lemma rpow_one_third_cube {a : ℝ} (ha : 0 ≤ a) :
    (a ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = a := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul ha]
  norm_num

private lemma rpow_one_third_gt {a r : ℝ} (ha : 0 ≤ a) (h : r ^ 3 < a) :
    r < a ^ (1 / 3 : ℝ) := by
  by_contra hle
  have hle' : a ^ (1 / 3 : ℝ) ≤ r := le_of_not_gt hle
  have hpow : (a ^ (1 / 3 : ℝ)) ^ 3 ≤ r ^ 3 :=
    pow_le_pow_left₀ (Real.rpow_nonneg ha _) hle' 3
  rw [rpow_one_third_cube ha] at hpow
  linarith

private lemma rpow_one_third_lt {a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : a < r ^ 3) :
    a ^ (1 / 3 : ℝ) < r := by
  by_contra hge
  have hge' : r ≤ a ^ (1 / 3 : ℝ) := le_of_not_gt hge
  have hpow : r ^ 3 ≤ (a ^ (1 / 3 : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hr hge' 3
  rw [rpow_one_third_cube ha] at hpow
  linarith

private lemma x_lt_bound {x : ℝ} (hx : 0 < x) (heq : x ^ (4 / 3 : ℝ) = 2 * x + 1) :
    x < 47 / 5 := by
  have hx4 : x ^ 4 = (2 * x + 1) ^ 3 := by
    have h1 : (x ^ (4 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (4 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
      norm_num
    rw [← h1, heq]
  by_contra hge
  have hy : 0 ≤ x - 47 / 5 := by linarith
  have hpos : 0 < x ^ 4 - (2 * x + 1) ^ 3 := by
    set y : ℝ := x - 47 / 5
    have hxy : x = y + 47 / 5 := by dsimp [y]; ring
    rw [hxy]
    have hexp :
        (y + 47 / 5) ^ 4 - (2 * (y + 47 / 5) + 1) ^ 3 =
          y ^ 4 + (148 / 5) * y ^ 3 + (14628 / 50) * y ^ 2 + (121262 / 125) * y + 28186 / 625 := by
      ring
    rw [hexp]
    have h1 : 0 ≤ y ^ 4 := by positivity
    have h2 : 0 ≤ y ^ 3 := pow_nonneg hy 3
    have h3 : 0 ≤ y ^ 2 := sq_nonneg y
    linarith
  linarith

private lemma main_disproof : ¬ (type_of% @OMA.S_arxiv_2510_16846.main) := by
  intro hmain
  obtain ⟨x, hx_pos, hx_eq, hc_least⟩ := hmain (4 / 3 : ℝ) (by norm_num) 2 (le_refl 2)
  have hx_eq' : x ^ (4 / 3 : ℝ) = 2 * x + 1 := by
    change x ^ (4 / 3 : ℝ) = 2 * x + (((2 : ℕ) : ℝ) - 1) at hx_eq
    norm_num at hx_eq
    exact hx_eq
  have hx_lt : x < 47 / 5 := x_lt_bound hx_pos hx_eq'
  set c : ℝ :=
    Real.sqrt (x * (x + (((2 : ℕ) : ℝ) - 1))) /
      Real.rpow (Real.rpow x (4 / 3 : ℝ) + (((2 : ℕ) : ℝ) - 1)) (1 / (4 / 3 : ℝ))
  have hineq :
      schatten (4 / 3 : ℝ) (∑ i : Fin 2, (![A0, A1] : Fin 2 → M2) i) ≤
        c * schatten (4 / 3 : ℝ) (∑ i : Fin 2, CFC.abs ((![A0, A1] : Fin 2 → M2) i)) :=
    hc_least.1 2 (by norm_num) ![A0, A1]
  have hsumA : (∑ i : Fin 2, (![A0, A1] : Fin 2 → M2) i) = !![((364 : ℝ) : ℂ), 0; 0, ((36 : ℝ) : ℂ)] := by
    simpa [Fin.sum_univ_two] using A0_add_A1
  have hsumAbs :
      (∑ i : Fin 2, CFC.abs ((![A0, A1] : Fin 2 → M2) i)) = !![((338 : ℝ) : ℂ), 0; 0, ((72 : ℝ) : ℂ)] := by
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, cfc_abs_A0, cfc_abs_A1]
    exact P0_add_P1
  rw [hsumA, hsumAbs, diag_schatten (by norm_num) (by norm_num),
    diag_schatten (by norm_num) (by norm_num)] at hineq
  -- Exact expression for c^4 = x^2 / (8 * (x + 1))
  have hc4 : c ^ 4 = x ^ 2 / (8 * (x + 1)) := by
    have hx1 : 0 < x + 1 := by linarith
    have hden_eq : Real.rpow x (4 / 3 : ℝ) + (((2 : ℕ) : ℝ) - 1) = 2 * (x + 1) := by
      have : x ^ (4 / 3 : ℝ) = 2 * x + 1 := hx_eq'
      change x ^ (4 / 3 : ℝ) + (((2 : ℕ) : ℝ) - 1) = 2 * (x + 1)
      rw [this]; ring
    have hnum_eq : x * (x + (((2 : ℕ) : ℝ) - 1)) = x * (x + 1) := by norm_num
    have hc_eq : c = Real.sqrt (x * (x + 1)) / (2 * (x + 1)) ^ (3 / 4 : ℝ) := by
      dsimp only [c]
      rw [hnum_eq, hden_eq]
      change Real.sqrt (x * (x + 1)) / (2 * (x + 1)) ^ (1 / (4 / 3 : ℝ)) = _
      norm_num
    rw [hc_eq, div_pow]
    have hnum4 : (Real.sqrt (x * (x + 1))) ^ 4 = (x * (x + 1)) ^ 2 := by
      have hsq : (Real.sqrt (x * (x + 1))) ^ 2 = x * (x + 1) :=
        Real.sq_sqrt (by positivity)
      calc (Real.sqrt (x * (x + 1))) ^ 4 = ((Real.sqrt (x * (x + 1))) ^ 2) ^ 2 := by ring
        _ = (x * (x + 1)) ^ 2 := by rw [hsq]
    have hden4 : ((2 * (x + 1)) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = (2 * (x + 1)) ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [hnum4, hden4]
    have hx1_ne : x + 1 ≠ 0 := hx1.ne'
    field_simp [hx1_ne]
    ring
  have hc4_lt : c ^ 4 < 2209 / 2080 := by
    rw [hc4]
    have hx1 : 0 < x + 1 := by linarith
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  -- Raise hineq to the 4th power: N^3 ≤ c^4 * D^3
  set N : ℝ := (364 : ℝ) ^ (4 / 3 : ℝ) + (36 : ℝ) ^ (4 / 3 : ℝ)
  set D : ℝ := (338 : ℝ) ^ (4 / 3 : ℝ) + (72 : ℝ) ^ (4 / 3 : ℝ)
  have hN_pos : 0 < N := add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hD_pos : 0 < D := add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hineq4 : N ^ 3 ≤ c ^ 4 * D ^ 3 := by
    have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hN_pos.le _) hineq 4
    rw [mul_pow] at hpow
    have hLHS : (N ^ (1 / (4 / 3 : ℝ))) ^ (4 : ℕ) = N ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le]
      norm_num
    have hRHS : (D ^ (1 / (4 / 3 : ℝ))) ^ (4 : ℕ) = D ^ (3 : ℕ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hD_pos.le]
      norm_num
    rw [hLHS, hRHS] at hpow
    exact hpow
  -- Factor out 2^(4/3) from N and D
  set N0 : ℝ := (182 : ℝ) ^ (4 / 3 : ℝ) + (18 : ℝ) ^ (4 / 3 : ℝ)
  set D0 : ℝ := (169 : ℝ) ^ (4 / 3 : ℝ) + (36 : ℝ) ^ (4 / 3 : ℝ)
  have h2p_pos : 0 < (2 : ℝ) ^ (4 / 3 : ℝ) := Real.rpow_pos_of_pos (by norm_num) _
  have hN_fac : N = (2 : ℝ) ^ (4 / 3 : ℝ) * N0 := by
    dsimp only [N, N0]
    rw [mul_add, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hD_fac : D = (2 : ℝ) ^ (4 / 3 : ℝ) * D0 := by
    dsimp only [D, D0]
    rw [mul_add, ← Real.mul_rpow (by norm_num) (by norm_num),
      ← Real.mul_rpow (by norm_num) (by norm_num)]
    norm_num
  have hineq0 : N0 ^ 3 ≤ c ^ 4 * D0 ^ 3 := by
    rw [hN_fac, hD_fac, mul_pow, mul_pow] at hineq4
    have hpos3 : 0 < ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 := pow_pos h2p_pos 3
    have h1 : ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 * N0 ^ 3 ≤
        ((2 : ℝ) ^ (4 / 3 : ℝ)) ^ 3 * (c ^ 4 * D0 ^ 3) := by linarith
    exact le_of_mul_le_mul_left h1 hpos3
  -- Bound N0 from below and D0 from above using rational cube bounds
  have h182 : (566 / 100 : ℝ) < (182 : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_one_third_gt (by norm_num) (by norm_num)
  have h18 : (262 / 100 : ℝ) < (18 : ℝ) ^ (1 / 3 : ℝ) :=
    rpow_one_third_gt (by norm_num) (by norm_num)
  have h169 : (169 : ℝ) ^ (1 / 3 : ℝ) < (553 / 100 : ℝ) :=
    rpow_one_third_lt (by norm_num) (by norm_num) (by norm_num)
  have h36 : (36 : ℝ) ^ (1 / 3 : ℝ) < (331 / 100 : ℝ) :=
    rpow_one_third_lt (by norm_num) (by norm_num) (by norm_num)
  have hN0_gt : (107728 / 100 : ℝ) < N0 := by
    dsimp only [N0]
    rw [rpow_four_thirds_eq (by norm_num), rpow_four_thirds_eq (by norm_num)]
    linarith
  have hD0_lt : D0 < (105373 / 100 : ℝ) := by
    dsimp only [D0]
    rw [rpow_four_thirds_eq (by norm_num), rpow_four_thirds_eq (by norm_num)]
    linarith
  have hD0_pos : 0 < D0 := add_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos (by norm_num) _)
  have hN0_3 : (107728 / 100 : ℝ) ^ 3 < N0 ^ 3 :=
    pow_lt_pow_left₀ hN0_gt (by norm_num) (by norm_num)
  have hD0_3 : D0 ^ 3 < (105373 / 100 : ℝ) ^ 3 :=
    pow_lt_pow_left₀ hD0_lt hD0_pos.le (by norm_num)
  have hc4_D0 : c ^ 4 * D0 ^ 3 < (2209 / 2080 : ℝ) * (105373 / 100 : ℝ) ^ 3 := by
    have h1 : c ^ 4 * D0 ^ 3 < (2209 / 2080 : ℝ) * D0 ^ 3 :=
      mul_lt_mul_of_pos_right hc4_lt (pow_pos hD0_pos 3)
    have h2 : (2209 / 2080 : ℝ) * D0 ^ 3 < (2209 / 2080 : ℝ) * (105373 / 100 : ℝ) ^ 3 :=
      mul_lt_mul_of_pos_left hD0_3 (by norm_num)
    linarith
  have hgap : (2209 / 2080 : ℝ) * (105373 / 100 : ℝ) ^ 3 < (107728 / 100 : ℝ) ^ 3 := by
    norm_num
  linarith

end OMA.S_arxiv_2510_16846.Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_16846.main) :=
  OMA.S_arxiv_2510_16846.Disproof.main_disproof
