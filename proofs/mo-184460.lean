import OMAStatements.S_mo_184460

open MeasureTheory Set Filter Topology Real

namespace OMA_mo_184460_Aux

/-! ### Section 1: Elementary hyperbolic and polynomial inequalities -/

private lemma poly_P2_nonneg {X Y : ℝ} (hX : 1 ≤ X) (hY : X ^ 2 ≤ Y) :
    0 ≤ 4 * X * Y ^ 4 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
        X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) := by
  set a : ℝ := X - 1
  set Z : ℝ := Y ^ 2
  set w : ℝ := Z - X ^ 4
  have ha : 0 ≤ a := sub_nonneg.mpr hX
  have hw : 0 ≤ w := by
    have hX0 : 0 ≤ X := by linarith
    have hsq : (X ^ 2) ^ 2 ≤ Y ^ 2 := sq_le_sq' (by nlinarith) hY
    simp only [w, Z]; nlinarith
  have hZ : Z = X ^ 4 + w := by dsimp [w]; ring
  have hXeq : X = 1 + a := by dsimp [a]; ring
  have h_w :
      4 * X * Y ^ 4 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
        X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) =
      (4 * X * (X ^ 4) ^ 2 * (X ^ 2 + 1) + (X ^ 6 - 1) ^ 2 * (X ^ 6 + 1) -
        X ^ 3 * (X ^ 4 + 1) ^ 2 * (X ^ 6 + 1)) +
      (3 * X ^ 14 - 3 * X ^ 13 - 4 * X ^ 9 - 2 * X ^ 8 +
        6 * X ^ 7 + 7 * X ^ 5 - 2 * X ^ 3 - X ^ 2) * w +
      (4 * X * (X ^ 2 + 1) + 3 * X ^ 10 - 3 * X ^ 9 - 2 * X ^ 5 - X ^ 4 - X ^ 3) * w ^ 2 +
      (X ^ 6 - X ^ 5) * w ^ 3 := by
    have hY4 : Y ^ 4 = Z ^ 2 := by dsimp [Z]; ring
    rw [hY4, show Y ^ 2 = Z from rfl, hZ]; ring
  rw [h_w, hXeq]
  have hc0 : 0 ≤ 4 * (1 + a) * ((1 + a) ^ 4) ^ 2 * ((1 + a) ^ 2 + 1) +
      ((1 + a) ^ 6 - 1) ^ 2 * ((1 + a) ^ 6 + 1) -
      (1 + a) ^ 3 * ((1 + a) ^ 4 + 1) ^ 2 * ((1 + a) ^ 6 + 1) := by
    have h : 4 * (1 + a) * ((1 + a) ^ 4) ^ 2 * ((1 + a) ^ 2 + 1) +
        ((1 + a) ^ 6 - 1) ^ 2 * ((1 + a) ^ 6 + 1) -
        (1 + a) ^ 3 * ((1 + a) ^ 4 + 1) ^ 2 * ((1 + a) ^ 6 + 1) =
        8 * a ^ 2 + 38 * a ^ 4 + 730 * a ^ 5 + 3455 * a ^ 6 + 9248 * a ^ 7 +
        16901 * a ^ 8 + 22828 * a ^ 9 + 23705 * a ^ 10 + 19283 * a ^ 11 +
        12349 * a ^ 12 + 6186 * a ^ 13 + 2380 * a ^ 14 + 680 * a ^ 15 +
        136 * a ^ 16 + 17 * a ^ 17 + a ^ 18 := by ring
    rw [h]; positivity
  have hc1 : 0 ≤ 3 * (1 + a) ^ 14 - 3 * (1 + a) ^ 13 - 4 * (1 + a) ^ 9 -
      2 * (1 + a) ^ 8 + 6 * (1 + a) ^ 7 + 7 * (1 + a) ^ 5 -
      2 * (1 + a) ^ 3 - (1 + a) ^ 2 := by
    have h : 3 * (1 + a) ^ 14 - 3 * (1 + a) ^ 13 - 4 * (1 + a) ^ 9 -
        2 * (1 + a) ^ 8 + 6 * (1 + a) ^ 7 + 7 * (1 + a) ^ 5 -
        2 * (1 + a) ^ 3 - (1 + a) ^ 2 =
        4 + 20 * a + 28 * a ^ 2 + 64 * a ^ 3 + 459 * a ^ 4 + 1662 * a ^ 5 +
        3511 * a ^ 6 + 4994 * a ^ 7 + 5110 * a ^ 8 + 3857 * a ^ 9 +
        2145 * a ^ 10 + 858 * a ^ 11 + 234 * a ^ 12 + 39 * a ^ 13 + 3 * a ^ 14 := by ring
    rw [h]; positivity
  have hc2 : 0 ≤ 4 * (1 + a) * ((1 + a) ^ 2 + 1) + 3 * (1 + a) ^ 10 - 3 * (1 + a) ^ 9 -
      2 * (1 + a) ^ 5 - (1 + a) ^ 4 - (1 + a) ^ 3 := by
    have h : 4 * (1 + a) * ((1 + a) ^ 2 + 1) + 3 * (1 + a) ^ 10 - 3 * (1 + a) ^ 9 -
        2 * (1 + a) ^ 5 - (1 + a) ^ 4 - (1 + a) ^ 3 =
        4 + 2 * a + 10 * a ^ 2 + 87 * a ^ 3 + 241 * a ^ 4 + 376 * a ^ 5 +
        378 * a ^ 6 + 252 * a ^ 7 + 108 * a ^ 8 + 27 * a ^ 9 + 3 * a ^ 10 := by ring
    rw [h]; positivity
  have hc3 : 0 ≤ (1 + a) ^ 6 - (1 + a) ^ 5 := by
    have h : (1 + a) ^ 6 - (1 + a) ^ 5 = a * (1 + a) ^ 5 := by ring
    rw [h]; positivity
  positivity

private lemma poly_P1_nonneg {X Y : ℝ} (hX : 1 ≤ X) (hY1 : 1 ≤ Y) (hY2 : Y ≤ X ^ 2) :
    0 ≤ 4 * X ^ 3 * Y ^ 3 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
        X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) := by
  set a : ℝ := X - 1
  set b : ℝ := Y - 1
  have ha : 0 ≤ a := sub_nonneg.mpr hX
  have hb : 0 ≤ b := sub_nonneg.mpr hY1
  have hba : b ≤ 2 * a + a ^ 2 := by
    have : X ^ 2 - 1 = 2 * a + a ^ 2 := by dsimp [a]; ring
    linarith
  have hXeq : X = 1 + a := by dsimp [a]; ring
  have hYeq : Y = 1 + b := by dsimp [b]; ring
  rw [hXeq, hYeq]
  have h_exp :
      4 * (1 + a) ^ 3 * (1 + b) ^ 3 * ((1 + a) ^ 2 + 1) +
        ((1 + a) ^ 2 * (1 + b) ^ 2 - 1) ^ 2 * ((1 + a) ^ 2 * (1 + b) ^ 2 + 1) -
        (1 + a) ^ 3 * ((1 + b) ^ 2 + 1) ^ 2 * ((1 + a) ^ 2 * (1 + b) ^ 2 + 1) =
      (8 * a ^ 2 + 16 * a ^ 3 + 14 * a ^ 4 + 6 * a ^ 5 + a ^ 6) +
      (8 * a + 36 * a ^ 2 + 68 * a ^ 3 + 66 * a ^ 4 + 32 * a ^ 5 + 6 * a ^ 6) * b +
      (-4 - 4 * a + 40 * a ^ 2 + 120 * a ^ 3 + 139 * a ^ 4 + 74 * a ^ 5 + 15 * a ^ 6) * b ^ 2 +
      (-8 - 16 * a + 36 * a ^ 2 + 144 * a ^ 3 + 176 * a ^ 4 + 96 * a ^ 5 + 20 * a ^ 6) * b ^ 3 +
      (-4 - 2 * a + 46 * a ^ 2 + 125 * a ^ 3 + 139 * a ^ 4 + 73 * a ^ 5 + 15 * a ^ 6) * b ^ 4 +
      (6 * a + 30 * a ^ 2 + 60 * a ^ 3 + 60 * a ^ 4 + 30 * a ^ 5 + 6 * a ^ 6) * b ^ 5 +
      (a + 5 * a ^ 2 + 10 * a ^ 3 + 10 * a ^ 4 + 5 * a ^ 5 + a ^ 6) * b ^ 6 := by ring
  rw [h_exp]
  have h1 : 4 * b ^ 2 ≤ 4 * b * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 4 * b by positivity); linarith
  have h2 : 4 * a * b ^ 2 ≤ 4 * a * b * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 4 * a * b by positivity); linarith
  have hba2 : b ^ 2 ≤ (2 * a + a ^ 2) ^ 2 := sq_le_sq' (by linarith [hb, ha, sq_nonneg a]) hba
  have h3 : 8 * b ^ 3 ≤ 8 * b * (2 * a + a ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hba2 (show 0 ≤ 8 * b by positivity); linarith
  have h4 : 16 * a * b ^ 3 ≤ 16 * a * b ^ 2 * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 16 * a * b ^ 2 by positivity); linarith
  have h5 : 4 * b ^ 4 ≤ 4 * b ^ 3 * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 4 * b ^ 3 by positivity); linarith
  have h5b : 8 * a * b ^ 3 ≤ 8 * a * b * (2 * a + a ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left hba2 (show 0 ≤ 8 * a * b by positivity); linarith
  have h6 : 2 * a * b ^ 4 ≤ 2 * a * b ^ 3 * (2 * a + a ^ 2) := by
    have := mul_le_mul_of_nonneg_left hba (show 0 ≤ 2 * a * b ^ 3 by positivity); linarith
  have hsq : 8 * a ^ 2 * b ≤ 8 * a ^ 2 + 8 * a ^ 2 * b ^ 2 := by
    have : 0 ≤ 8 * a ^ 2 * (b - 1 / 2) ^ 2 + 6 * a ^ 2 := by positivity
    linarith
  have hrem : 0 ≤ (16 * a ^ 3 + 14 * a ^ 4 + 6 * a ^ 5 + a ^ 6) +
      (26 * a ^ 4 + 24 * a ^ 5 + 6 * a ^ 6) * b +
      (104 * a ^ 3 + 139 * a ^ 4 + 74 * a ^ 5 + 15 * a ^ 6) * b ^ 2 +
      (28 * a ^ 2 + 142 * a ^ 3 + 176 * a ^ 4 + 96 * a ^ 5 + 20 * a ^ 6) * b ^ 3 +
      (46 * a ^ 2 + 125 * a ^ 3 + 139 * a ^ 4 + 73 * a ^ 5 + 15 * a ^ 6) * b ^ 4 +
      (6 * a + 30 * a ^ 2 + 60 * a ^ 3 + 60 * a ^ 4 + 30 * a ^ 5 + 6 * a ^ 6) * b ^ 5 +
      (a + 5 * a ^ 2 + 10 * a ^ 3 + 10 * a ^ 4 + 5 * a ^ 5 + a ^ 6) * b ^ 6 := by positivity
  linarith

private lemma exp_cosh_ge_cosh_add {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    cosh (M + u) ≤ exp u * cosh M := by
  rw [cosh_eq, cosh_eq, exp_add]
  have h1 : exp (-(M + u)) = exp (-M) * exp (-u) := by
    rw [← exp_add]; ring_nf
  rw [h1]
  have h2 : 0 ≤ (exp u - exp (-u)) * exp (-M) := by
    have : exp (-u) ≤ exp u := exp_le_exp.mpr (by linarith)
    positivity
  linarith

private lemma exp_sinh_le_sinh_add {M u : ℝ} (hM : 0 ≤ M) (hu : 0 ≤ u) :
    exp M * sinh u ≤ sinh (M + u) := by
  rw [sinh_eq, sinh_eq, exp_add]
  have h1 : exp (-(M + u)) = exp (-M) * exp (-u) := by
    rw [← exp_add]; ring_nf
  rw [h1]
  have h2 : 0 ≤ (exp M - exp (-M)) * exp (-u) := by
    have : exp (-M) ≤ exp M := exp_le_exp.mpr (by linarith)
    positivity
  linarith

private lemma test1_case_01 {k M u : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (hMu : (1 - k) * u ≤ (1 + k) * M) :
    cosh u ^ 2 ≤
      exp (k * u) * cosh M / cosh (M + u) +
        exp (-k * M) * sinh (M + u) ^ 2 := by
  set X : ℝ := exp M
  set Y : ℝ := exp u
  have hX : 1 ≤ X := one_le_exp hM
  have hY : 1 ≤ Y := one_le_exp hu
  have hXpos : 0 < X := exp_pos M
  have hYpos : 0 < Y := exp_pos u
  have hcoshM : cosh M = (X ^ 2 + 1) / (2 * X) := by
    rw [cosh_eq, exp_neg]; field_simp [hXpos.ne']; try ring
  have hcoshMu : cosh (M + u) = (X ^ 2 * Y ^ 2 + 1) / (2 * X * Y) := by
    rw [cosh_eq, exp_add, exp_neg, exp_add]
    field_simp [hXpos.ne', hYpos.ne']; try ring
  have hsinhMu : sinh (M + u) = (X ^ 2 * Y ^ 2 - 1) / (2 * X * Y) := by
    rw [sinh_eq, exp_add, exp_neg, exp_add]
    field_simp [hXpos.ne', hYpos.ne']; try ring
  have hcoshu : cosh u = (Y ^ 2 + 1) / (2 * Y) := by
    rw [cosh_eq, exp_neg]; field_simp [hYpos.ne']; try ring
  have h_ekM : exp (-M) ≤ exp (-k * M) := exp_le_exp.mpr (by nlinarith)
  have h_expM_inv : exp (-M) = X⁻¹ := exp_neg M
  have hden : 0 < 4 * X ^ 3 * Y ^ 2 * (X ^ 2 * Y ^ 2 + 1) := by positivity
  by_cases hYX : Y ≤ X ^ 2
  · have h1 : 1 ≤ exp (k * u) := one_le_exp (by positivity)
    have h_step :
        1 * cosh M / cosh (M + u) + exp (-M) * sinh (M + u) ^ 2 ≤
        exp (k * u) * cosh M / cosh (M + u) +
          exp (-k * M) * sinh (M + u) ^ 2 := by
      gcongr
    refine le_trans ?_ h_step
    rw [one_mul, hcoshM, hcoshMu, hsinhMu, hcoshu, h_expM_inv]
    rw [← sub_nonneg]
    have h_eq :
        (X ^ 2 + 1) / (2 * X) / ((X ^ 2 * Y ^ 2 + 1) / (2 * X * Y)) +
          X⁻¹ * ((X ^ 2 * Y ^ 2 - 1) / (2 * X * Y)) ^ 2 - ((Y ^ 2 + 1) / (2 * Y)) ^ 2 =
        (4 * X ^ 3 * Y ^ 3 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
          X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1)) /
          (4 * X ^ 3 * Y ^ 2 * (X ^ 2 * Y ^ 2 + 1)) := by
      field_simp [hXpos.ne', hYpos.ne', (show 0 < X ^ 2 * Y ^ 2 + 1 by positivity).ne']
      try ring
    rw [h_eq]
    exact div_nonneg (poly_P1_nonneg hX hY hYX) hden.le
  · push_neg at hYX
    have hku : u - 2 * M ≤ k * u := by nlinarith
    have h1 : exp (u - 2 * M) ≤ exp (k * u) := exp_le_exp.mpr hku
    have h_step :
        exp (u - 2 * M) * cosh M / cosh (M + u) +
          exp (-M) * sinh (M + u) ^ 2 ≤
        exp (k * u) * cosh M / cosh (M + u) +
          exp (-k * M) * sinh (M + u) ^ 2 := by
      gcongr
    refine le_trans ?_ h_step
    have h_eu2M : exp (u - 2 * M) = Y / X ^ 2 := by
      rw [sub_eq_add_neg, exp_add, exp_neg, show (2 : ℝ) * M = M + M by ring,
        exp_add, ← sq, div_eq_mul_inv]
    rw [h_eu2M, hcoshM, hcoshMu, hsinhMu, hcoshu, h_expM_inv]
    rw [← sub_nonneg]
    have h_eq :
        Y / X ^ 2 * ((X ^ 2 + 1) / (2 * X)) / ((X ^ 2 * Y ^ 2 + 1) / (2 * X * Y)) +
          X⁻¹ * ((X ^ 2 * Y ^ 2 - 1) / (2 * X * Y)) ^ 2 - ((Y ^ 2 + 1) / (2 * Y)) ^ 2 =
        (4 * X * Y ^ 4 * (X ^ 2 + 1) + (X ^ 2 * Y ^ 2 - 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1) -
          X ^ 3 * (Y ^ 2 + 1) ^ 2 * (X ^ 2 * Y ^ 2 + 1)) /
          (4 * X ^ 3 * Y ^ 2 * (X ^ 2 * Y ^ 2 + 1)) := by
      field_simp [hXpos.ne', hYpos.ne', (show 0 < X ^ 2 * Y ^ 2 + 1 by positivity).ne']
      try ring
    rw [h_eq]
    exact div_nonneg (poly_P2_nonneg hX hYX.le) hden.le

private lemma test1_case_12 {k M u : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ 2)
    (hM : 0 ≤ M) (hu : 0 ≤ u) :
    cosh u ^ 2 ≤
      exp (k * u) * cosh M / cosh (M + u) +
        exp (-k * M) * sinh (M + u) ^ 2 := by
  have h1 : 1 ≤ exp (k * u) * cosh M / cosh (M + u) := by
    rw [one_le_div (cosh_pos (M + u))]
    calc cosh (M + u) ≤ exp u * cosh M := exp_cosh_ge_cosh_add hM hu
      _ ≤ exp (k * u) * cosh M := by
          gcongr; nlinarith
  have h2 : sinh u ^ 2 ≤ exp (-k * M) * sinh (M + u) ^ 2 := by
    have hsh : exp M * sinh u ≤ sinh (M + u) := exp_sinh_le_sinh_add hM hu
    have hsh0 : 0 ≤ exp M * sinh u := by
      have : 0 ≤ sinh u := sinh_nonneg_iff.mpr hu
      positivity
    have hsq : exp (2 * M) * sinh u ^ 2 ≤ sinh (M + u) ^ 2 := by
      have : (exp M * sinh u) ^ 2 ≤ sinh (M + u) ^ 2 :=
        sq_le_sq' (by linarith) hsh
      rw [mul_pow, ← exp_nat_mul] at this
      simpa using this
    have hek : exp (-2 * M) ≤ exp (-k * M) := exp_le_exp.mpr (by nlinarith)
    calc sinh u ^ 2 = exp (-2 * M) * (exp (2 * M) * sinh u ^ 2) := by
          rw [← mul_assoc, ← exp_add]; simp
      _ ≤ exp (-k * M) * sinh (M + u) ^ 2 := by
          gcongr
  have hid : cosh u ^ 2 = 1 + sinh u ^ 2 := by
    have := cosh_sq_sub_sinh_sq u; linarith
  linarith

private lemma test1_case_ge3 {k M u : ℝ} (hk3 : 3 ≤ k) (hM : 0 ≤ M) (hu : 0 ≤ u) :
    cosh u ^ 2 ≤
      exp (k * u) * cosh M / cosh (M + u) +
        exp (-k * M) * sinh (M + u) ^ 2 := by
  have h1 : cosh u ^ 2 ≤ exp (2 * u) := by
    have hc : cosh u ≤ exp u := by
      rw [cosh_eq]
      have : exp (-u) ≤ exp u := exp_le_exp.mpr (by linarith)
      linarith
    have : cosh u ^ 2 ≤ exp u ^ 2 := sq_le_sq' (by linarith [cosh_pos u]) hc
    rwa [← exp_nat_mul, Nat.cast_ofNat] at this
  have h2 : cosh (M + u) ≤ exp u * cosh M := exp_cosh_ge_cosh_add hM hu
  have h3 : cosh (M + u) * cosh u ^ 2 ≤ exp (k * u) * cosh M := by
    calc cosh (M + u) * cosh u ^ 2
        ≤ (exp u * cosh M) * exp (2 * u) := by
          gcongr
      _ = exp (3 * u) * cosh M := by
          rw [mul_right_comm, ← exp_add]; ring_nf
      _ ≤ exp (k * u) * cosh M := by
          have : 3 * u ≤ k * u := by nlinarith
          gcongr
  have h4 : cosh u ^ 2 ≤ exp (k * u) * cosh M / cosh (M + u) := by
    rw [le_div_iff₀ (cosh_pos (M + u))]
    linarith
  have h5 : 0 ≤ exp (-k * M) * sinh (M + u) ^ 2 := by positivity
  linarith

private lemma test1_case_23_small {k M u : ℝ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3)
    (hM : 0 ≤ M) (hu : 0 ≤ u) (hu15 : u ≤ 3 / 2) (hMtanh : k * tanh M ≤ 1) :
    cosh u ^ 2 ≤
      exp (k * u) * cosh M / cosh (M + u) +
        exp (-k * M) * sinh (M + u) ^ 2 := by
  have h1 : exp u ≤ exp (k * u) * cosh M / cosh (M + u) := by
    rw [le_div_iff₀ (cosh_pos (M + u))]
    calc exp u * cosh (M + u)
        ≤ exp u * (exp u * cosh M) := by
          gcongr; exact exp_cosh_ge_cosh_add hM hu
      _ = exp (2 * u) * cosh M := by
          rw [← mul_assoc, ← exp_add]; ring_nf
      _ ≤ exp (k * u) * cosh M := by
          have : 2 * u ≤ k * u := by nlinarith
          gcongr
  have hM_exp : 1 / 2 ≤ exp (-M) := by
    have ht : tanh M ≤ 1 / 2 := by nlinarith
    rw [tanh_eq_sinh_div_cosh, div_le_iff₀ (cosh_pos M)] at ht
    rw [sinh_eq, cosh_eq] at ht
    have hpos : 0 < exp M := exp_pos M
    have h_inv : exp (-M) = (exp M)⁻¹ := exp_neg M
    have h3 : exp M ^ 2 ≤ 3 := by
      rw [h_inv] at ht
      have hmul := mul_le_mul_of_nonneg_left ht hpos.le
      field_simp [hpos.ne'] at hmul
      nlinarith
    have h4 : exp M ≤ 2 := by nlinarith
    rw [h_inv, one_div]
    exact (inv_le_inv₀ (by norm_num) hpos).mpr h4
  have h2 : (1 / 2) * sinh u ^ 2 ≤ exp (-k * M) * sinh (M + u) ^ 2 := by
    have hsh : exp M * sinh u ≤ sinh (M + u) := exp_sinh_le_sinh_add hM hu
    have hsh0 : 0 ≤ exp M * sinh u := by
      have : 0 ≤ sinh u := sinh_nonneg_iff.mpr hu
      positivity
    have hsq : exp (2 * M) * sinh u ^ 2 ≤ sinh (M + u) ^ 2 := by
      have : (exp M * sinh u) ^ 2 ≤ sinh (M + u) ^ 2 :=
        sq_le_sq' (by linarith) hsh
      rw [mul_pow, ← exp_nat_mul] at this
      simpa using this
    have hek : exp (-3 * M) ≤ exp (-k * M) := exp_le_exp.mpr (by nlinarith)
    calc (1 / 2) * sinh u ^ 2
        ≤ exp (-M) * sinh u ^ 2 := by gcongr
      _ = exp (-3 * M) * (exp (2 * M) * sinh u ^ 2) := by
          rw [← mul_assoc, ← exp_add]; ring_nf
      _ ≤ exp (-k * M) * sinh (M + u) ^ 2 := by gcongr
  have h3 : 1 + (1 / 2) * sinh u ^ 2 ≤ exp u := by
    set t : ℝ := exp u
    have ht1 : 1 ≤ t := one_le_exp hu
    have ht7 : t ≤ 7 := by
      have h_e : exp (3 / 2 : ℝ) ≤ 7 := by
        have h1 : exp (1 : ℝ) < 3 := lt_trans exp_one_lt_d9 (by norm_num)
        have h2 : exp (3 / 2 : ℝ) ^ 2 = exp (3 : ℝ) := by
          rw [← exp_nat_mul]; norm_num
        have h3 : exp (3 : ℝ) = exp 1 ^ 3 := by
          rw [← exp_nat_mul]; norm_num
        have h4 : exp (3 / 2 : ℝ) ^ 2 < 27 := by
          rw [h2, h3]
          have : exp (1 : ℝ) ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ h1 (exp_pos 1).le (by norm_num)
          linarith
        nlinarith [exp_pos (3 / 2 : ℝ)]
      exact le_trans (exp_le_exp.mpr hu15) h_e
    have htpos : 0 < t := exp_pos u
    rw [sinh_eq, exp_neg]
    have hinv : t⁻¹ ^ 2 ≤ 1 := by
      have : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
      nlinarith [inv_nonneg.mpr htpos.le]
    nlinarith [mul_inv_cancel₀ htpos.ne']
  have hid : cosh u ^ 2 = 1 + sinh u ^ 2 := by
    have := cosh_sq_sub_sinh_sq u; linarith
  linarith

/-! ### Section 2: Integrals of `exp(± k t) cosh t` and `exp(± k t) sinh t` and `F(k, L1, L2) ≥ 0` -/

private noncomputable def Cp (k L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, exp (k * x) * cosh x
private noncomputable def Sp (k L : ℝ) : ℝ := ∫ x in (0 : ℝ)..L, exp (k * x) * sinh x
private noncomputable def Cm (k L : ℝ) : ℝ := ∫ y in (0 : ℝ)..L, exp (-k * y) * cosh y
private noncomputable def Sm (k L : ℝ) : ℝ := ∫ y in (0 : ℝ)..L, exp (-k * y) * sinh y

private lemma hasDerivAt_Cp (k L : ℝ) : HasDerivAt (Cp k) (exp (k * L) * cosh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_cosh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_cosh) _ _)
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_cosh).continuousAt

private lemma hasDerivAt_Sp (k L : ℝ) : HasDerivAt (Sp k) (exp (k * L) * sinh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_sinh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_sinh) _ _)
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_sinh).continuousAt

private lemma hasDerivAt_Cm (k L : ℝ) : HasDerivAt (Cm k) (exp (-k * L) * cosh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_cosh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_cosh) _ _)
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_cosh).continuousAt

private lemma hasDerivAt_Sm (k L : ℝ) : HasDerivAt (Sm k) (exp (-k * L) * sinh L) L :=
  intervalIntegral.integral_hasDerivAt_right
    (((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_sinh).intervalIntegrable 0 L)
    (Continuous.stronglyMeasurableAtFilter
      ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_sinh) _ _)
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_sinh).continuousAt

private lemma Cp_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Cp k L :=
  intervalIntegral.integral_nonneg hL fun x _ => mul_nonneg (exp_pos _).le (cosh_pos _).le

private lemma Sp_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Sp k L :=
  intervalIntegral.integral_nonneg hL fun x hx =>
    mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr hx.1)

private lemma Cm_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Cm k L :=
  intervalIntegral.integral_nonneg hL fun y _ => mul_nonneg (exp_pos _).le (cosh_pos _).le

private lemma Sm_nonneg (k : ℝ) {L : ℝ} (hL : 0 ≤ L) : 0 ≤ Sm k L :=
  intervalIntegral.integral_nonneg hL fun y hy =>
    mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr hy.1)

private lemma Cm_pos (k : ℝ) {L : ℝ} (hL : 0 < L) : 0 < Cm k L :=
  intervalIntegral.integral_pos hL
    ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_cosh).continuousOn
    (fun y _ => mul_nonneg (exp_pos _).le (cosh_pos _).le)
    ⟨0, ⟨le_rfl, hL.le⟩, by positivity⟩

private lemma hasDerivAt_exp_mul (c t : ℝ) :
    HasDerivAt (fun x => exp (c * x)) (exp (c * t) * c) t := by
  have h1 : HasDerivAt (fun x => c * x) (c * 1) t := (hasDerivAt_id t).const_mul c
  exact ((hasDerivAt_exp (c * t)).comp t h1).congr_deriv (by ring)

private lemma hasDerivAt_tanh' (x : ℝ) : HasDerivAt tanh (1 / cosh x ^ 2) x := by
  have heq : tanh = fun t => sinh t / cosh t := funext tanh_eq_sinh_div_cosh
  rw [heq]
  refine ((hasDerivAt_sinh x).div (hasDerivAt_cosh x) (cosh_pos x).ne').congr_deriv ?_
  have := cosh_sq_sub_sinh_sq x
  field_simp [(cosh_pos x).ne']
  linarith

private lemma strictMono_tanh' : StrictMono tanh :=
  strictMono_of_deriv_pos fun x => by rw [(hasDerivAt_tanh' x).deriv]; positivity

private lemma continuous_Cp (k : ℝ) : Continuous (Cp k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Cp k x).continuousAt

private lemma continuous_Sp (k : ℝ) : Continuous (Sp k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Sp k x).continuousAt

private lemma continuous_Cm (k : ℝ) : Continuous (Cm k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Cm k x).continuousAt

private lemma continuous_Sm (k : ℝ) : Continuous (Sm k) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_Sm k x).continuousAt

/-- Exact ODE identities for `Cm, Sm` and `Cp, Sp`. -/
private lemma exp_cosh_eq_Sm_sub_kCm (k L : ℝ) :
    exp (-k * L) * cosh L = 1 + Sm k L - k * Cm k L := by
  let g : ℝ → ℝ := fun t => exp (-k * t) * cosh t - (1 + Sm k t - k * Cm k t)
  have hg0 : g 0 = 0 := by simp [g, Sm, Cm]
  have hderiv : ∀ t, HasDerivAt g 0 t := fun t => by
    have h2 := (hasDerivAt_exp_mul (-k) t).mul (hasDerivAt_cosh t)
    have h3 : HasDerivAt (fun x => 1 + Sm k x - k * Cm k x)
        (0 + exp (-k * t) * sinh t - k * (exp (-k * t) * cosh t)) t :=
      ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_Sm k t)).sub ((hasDerivAt_Cm k t).const_mul k)
    exact (h2.sub h3).congr_deriv (by ring)
  have hconst : g L = g 0 := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) L 0
  linarith [hconst, hg0]

private lemma exp_sinh_eq_Cm_sub_kSm (k L : ℝ) :
    exp (-k * L) * sinh L = Cm k L - k * Sm k L := by
  let g : ℝ → ℝ := fun t => exp (-k * t) * sinh t - (Cm k t - k * Sm k t)
  have hg0 : g 0 = 0 := by simp [g, Sm, Cm]
  have hderiv : ∀ t, HasDerivAt g 0 t := fun t => by
    have h2 := (hasDerivAt_exp_mul (-k) t).mul (hasDerivAt_sinh t)
    have h3 : HasDerivAt (fun x => Cm k x - k * Sm k x)
        (exp (-k * t) * cosh t - k * (exp (-k * t) * sinh t)) t :=
      (hasDerivAt_Cm k t).sub ((hasDerivAt_Sm k t).const_mul k)
    exact (h2.sub h3).congr_deriv (by ring)
  have hconst : g L = g 0 := is_const_of_deriv_eq_zero (fun t => (hderiv t).differentiableAt)
    (fun t => (hderiv t).deriv) L 0
  linarith [hconst, hg0]

private lemma exp_cosh_eq_Sp_add_kCp (k L : ℝ) :
    exp (k * L) * cosh L = 1 + Sp k L + k * Cp k L := by
  have := exp_cosh_eq_Sm_sub_kCm (-k) L
  simp only [neg_neg, neg_mul, sub_neg_eq_add] at this
  simpa [Sp, Cp, Sm, Cm] using this

private lemma exp_sinh_eq_Cp_add_kSp (k L : ℝ) :
    exp (k * L) * sinh L = Cp k L + k * Sp k L := by
  have := exp_sinh_eq_Cm_sub_kSm (-k) L
  simp only [neg_neg, neg_mul, sub_neg_eq_add] at this
  simpa [Sp, Cp, Sm, Cm] using this

private lemma exp_cosh_sub_integral_le_sinh {k t : ℝ} (hk : 0 ≤ k) (ht : 0 ≤ t) :
    Cm k t * cosh t - Sm k t * sinh t ≤ sinh t := by
  have h_int : Cm k t * cosh t - Sm k t * sinh t =
      ∫ y in (0 : ℝ)..t, exp (-k * y) * cosh (t - y) := by
    have hsub : ∀ y, exp (-k * y) * cosh (t - y) =
        cosh t * (exp (-k * y) * cosh y) -
          sinh t * (exp (-k * y) * sinh y) := fun y => by
      rw [cosh_sub]; ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => cosh t * (exp (-k * y) * cosh y)).intervalIntegrable 0 t)
      ((by fun_prop : Continuous fun y => sinh t * (exp (-k * y) * sinh y)).intervalIntegrable 0 t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [Cm, Sm]; ring
  rw [h_int]
  calc ∫ y in (0 : ℝ)..t, exp (-k * y) * cosh (t - y)
      ≤ ∫ y in (0 : ℝ)..t, cosh (t - y) := by
        apply intervalIntegral.integral_mono_on ht
          ((by fun_prop : Continuous fun y => exp (-k * y) * cosh (t - y)).intervalIntegrable 0 t)
          ((by fun_prop : Continuous fun y => cosh (t - y)).intervalIntegrable 0 t)
        intro y hy
        have he : exp (-k * y) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hy.1])
        nlinarith [cosh_pos (t - y)]
    _ = sinh t := by
        have hF : ∀ y, HasDerivAt (fun x => -sinh (t - x)) (cosh (t - y)) y := fun y => by
          have hsub : HasDerivAt (fun x => t - x) (-1) y :=
            ((hasDerivAt_const y t).sub (hasDerivAt_id y)).congr_deriv (by ring)
          exact (((hasDerivAt_sinh (t - y)).comp y hsub).neg).congr_deriv (by ring)
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
          ((by fun_prop : Continuous fun y => cosh (t - y)).intervalIntegrable 0 t)]
        simp

/-- `2 S + S^2 ≥ C^2` for any `0 ≤ h(t) ≤ 1` on `[0, L]`, specialized to `h(t) = e^{-k t}` (`k ≥ 0`). -/
private lemma one_add_Sm_sq_sub_Cm_sq {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    1 ≤ (1 + Sm k L) ^ 2 - Cm k L ^ 2 := by
  let g : ℝ → ℝ := fun t => (1 + Sm k t) ^ 2 - Cm k t ^ 2
  have hg0 : g 0 = 1 := by simp [g, Sm, Cm]
  have hmono : MonotoneOn g (Icc 0 L) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 L)
    · exact (((continuous_const.add (continuous_Sm k)).pow 2).sub ((continuous_Cm k).pow 2)).continuousOn
    · exact fun t _ => (((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_Sm k t)).pow 2 |>.sub
        ((hasDerivAt_Cm k t).pow 2)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := (interior_subset ht).1
      have hd : HasDerivAt g
          (2 * exp (-k * t) * ((1 + Sm k t) * sinh t - Cm k t * cosh t)) t := by
        have h1 : HasDerivAt (fun x => (1 + Sm k x) ^ 2)
            ((2 : ℕ) * (1 + Sm k t) ^ (2 - 1) * (0 + exp (-k * t) * sinh t)) t :=
          ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_Sm k t)).pow 2
        have h2 : HasDerivAt (fun x => Cm k x ^ 2)
            ((2 : ℕ) * Cm k t ^ (2 - 1) * (exp (-k * t) * cosh t)) t :=
          (hasDerivAt_Cm k t).pow 2
        exact (h1.sub h2).congr_deriv (by norm_num; ring)
      rw [hd.deriv]
      apply mul_nonneg (by positivity)
      linarith [exp_cosh_sub_integral_le_sinh hk ht0]
  have := hmono ⟨le_rfl, hL⟩ ⟨hL, le_rfl⟩ hL
  linarith [hg0]

private lemma Cm_lt_one_add_Sm {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    Cm k L < 1 + Sm k L := by
  have h1 := one_add_Sm_sq_sub_Cm_sq hk hL
  have h2 : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have h3 : 0 ≤ Cm k L := Cm_nonneg k hL
  nlinarith

/-- Define `M(k, L) = (1/2) log ((1 + Sm + Cm) / (1 + Sm - Cm)) = arctanh(Cm / (1 + Sm))`. -/
private noncomputable def Mfun (k L : ℝ) : ℝ :=
  (1 / 2) * log ((1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L))

private lemma tanh_Mfun {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    tanh (Mfun k L) = Cm k L / (1 + Sm k L) := by
  have hlt := Cm_lt_one_add_Sm hk hL
  have hCm : 0 ≤ Cm k L := Cm_nonneg k hL
  have hSm : 0 ≤ Sm k L := Sm_nonneg k hL
  have hnum : 0 < 1 + Sm k L + Cm k L := by linarith
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have hq : 0 < (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := div_pos hnum hden
  have hexp2 : exp (2 * Mfun k L) = (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := by
    simp only [Mfun]
    rw [show (2 : ℝ) * ((1 / 2) * log _) = log _ by ring, exp_log hq]
  rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq]
  have hpos : 0 < exp (Mfun k L) := exp_pos _
  have he2 : exp (Mfun k L) ^ 2 = exp (2 * Mfun k L) := by
    rw [← exp_nat_mul]; norm_num
  have h_inv : exp (-Mfun k L) = (exp (Mfun k L))⁻¹ := exp_neg _
  rw [h_inv]
  have h_eq : ((exp (Mfun k L) - (exp (Mfun k L))⁻¹) / 2) /
      ((exp (Mfun k L) + (exp (Mfun k L))⁻¹) / 2) =
      (exp (2 * Mfun k L) - 1) / (exp (2 * Mfun k L) + 1) := by
    rw [← he2]
    field_simp [hpos.ne', (show exp (Mfun k L) ^ 2 + 1 ≠ 0 by positivity)]
    try ring
  rw [h_eq, hexp2]
  field_simp [hden.ne', (show 1 + Sm k L ≠ 0 by linarith)]
  try ring

private lemma Mfun_nonneg {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) : 0 ≤ Mfun k L := by
  have hlt := Cm_lt_one_add_Sm hk hL
  have hCm : 0 ≤ Cm k L := Cm_nonneg k hL
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have hge1 : 1 ≤ (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := by
    rw [one_le_div hden]; linarith
  exact mul_nonneg (by norm_num) (log_nonneg hge1)

private lemma Mfun_zero (k : ℝ) : Mfun k 0 = 0 := by
  simp [Mfun, Sm, Cm]

private lemma cosh_Mfun_le {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    cosh (Mfun k L) ≤ 1 + Sm k L := by
  have h1 := one_add_Sm_sq_sub_Cm_sq hk hL
  have ht := tanh_Mfun hk hL
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have hch : cosh (Mfun k L) ^ 2 * (1 - tanh (Mfun k L) ^ 2) = 1 := by
    rw [tanh_eq_sinh_div_cosh]
    field_simp [(cosh_pos _).ne']
    have := cosh_sq_sub_sinh_sq (Mfun k L); linarith
  rw [ht] at hch
  have hsq : cosh (Mfun k L) ^ 2 ≤ (1 + Sm k L) ^ 2 := by
    have : (1 - (Cm k L / (1 + Sm k L)) ^ 2) = ((1 + Sm k L) ^ 2 - Cm k L ^ 2) / (1 + Sm k L) ^ 2 := by
      field_simp [hSm.ne']
    rw [this] at hch
    have hpos : 0 < (1 + Sm k L) ^ 2 - Cm k L ^ 2 := by linarith
    have h_eq : cosh (Mfun k L) ^ 2 = (1 + Sm k L) ^ 2 / ((1 + Sm k L) ^ 2 - Cm k L ^ 2) := by
      field_simp [hSm.ne', hpos.ne'] at hch ⊢; linarith
    rw [h_eq, div_le_iff₀ hpos]
    nlinarith
  nlinarith [cosh_pos (Mfun k L)]

private lemma Mfun_le_self {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) : Mfun k L ≤ L := by
  have ht := tanh_Mfun hk hL
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have h_le : Cm k L / (1 + Sm k L) ≤ tanh L := by
    rw [tanh_eq_sinh_div_cosh, div_le_div_iff₀ hSm (cosh_pos L)]
    linarith [exp_cosh_sub_integral_le_sinh hk hL]
  rw [← ht] at h_le
  by_contra hlt
  push_neg at hlt
  linarith [strictMono_tanh' hlt]

private lemma k_mul_tanh_Mfun_lt_one {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    k * tanh (Mfun k L) < 1 := by
  rw [tanh_Mfun hk hL]
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  rw [mul_div_assoc', div_lt_one hSm]
  have hode := exp_cosh_eq_Sm_sub_kCm k L
  have hpos : 0 < exp (-k * L) * cosh L := mul_pos (exp_pos _) (cosh_pos _)
  linarith

private lemma two_Mfun_ge_case_01 {k L : ℝ} (hk0 : 0 ≤ k) (hk1 : k ≤ 1) (hL : 0 ≤ L) :
    (1 - k) * L ≤ 2 * Mfun k L := by
  have hlt := Cm_lt_one_add_Sm hk0 hL
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have hnum : 0 < 1 + Sm k L + Cm k L := by linarith [Sm_nonneg k hL, Cm_nonneg k hL]
  have h_um : Sm k L + Cm k L = ∫ y in (0 : ℝ)..L, exp ((1 - k) * y) := by
    have hsub : ∀ y, exp ((1 - k) * y) =
        exp (-k * y) * sinh y + exp (-k * y) * cosh y := fun y => by
      rw [sinh_eq, cosh_eq]
      have : exp ((1 - k) * y) = exp (-k * y) * exp y := by
        rw [← exp_add]; congr 1; ring
      linarith
    simp_rw [hsub]
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y => exp (-k * y) * sinh y).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun y => exp (-k * y) * cosh y).intervalIntegrable 0 L)]
    rfl
  have h_exp_le : exp ((1 - k) * L) ≤ 1 + Sm k L + Cm k L := by
    have h_int : exp ((1 - k) * L) - 1 = (1 - k) * ∫ y in (0 : ℝ)..L, exp ((1 - k) * y) := by
      rw [← intervalIntegral.integral_const_mul]
      have hF : ∀ y, HasDerivAt (fun x => exp ((1 - k) * x)) ((1 - k) * exp ((1 - k) * y)) y := fun y => by
        exact (hasDerivAt_exp_mul (1 - k) y).congr_deriv (by ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
        ((by fun_prop : Continuous fun y => (1 - k) * exp ((1 - k) * y)).intervalIntegrable 0 L)]
      simp
    have h_nonneg : 0 ≤ ∫ y in (0 : ℝ)..L, exp ((1 - k) * y) :=
      intervalIntegral.integral_nonneg hL fun y _ => (exp_pos _).le
    rw [add_assoc, h_um]
    nlinarith
  have h_den_le1 : 1 + Sm k L - Cm k L ≤ 1 := by
    have : Cm k L - Sm k L = ∫ y in (0 : ℝ)..L, exp (-(1 + k) * y) := by
      have hsub : ∀ y, exp (-(1 + k) * y) =
          exp (-k * y) * cosh y - exp (-k * y) * sinh y := fun y => by
        rw [sinh_eq, cosh_eq]
        have : exp (-(1 + k) * y) = exp (-k * y) * exp (-y) := by
          rw [← exp_add]; congr 1; ring
        linarith
      simp_rw [hsub]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => exp (-k * y) * cosh y).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun y => exp (-k * y) * sinh y).intervalIntegrable 0 L)]
      rfl
    have h_nn : 0 ≤ ∫ y in (0 : ℝ)..L, exp (-(1 + k) * y) :=
      intervalIntegral.integral_nonneg hL fun y _ => (exp_pos _).le
    linarith
  have h_exp2 : exp ((1 - k) * L) ≤ (1 + Sm k L + Cm k L) / (1 + Sm k L - Cm k L) := by
    rw [le_div_iff₀ hden]
    nlinarith [exp_pos ((1 - k) * L)]
  have hlog := log_le_log (exp_pos _) h_exp2
  rw [log_exp] at hlog
  simp only [Mfun]; linarith

private lemma hasDerivAt_Mfun {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) :
    HasDerivAt (Mfun k)
      (exp (-k * L) * cosh (Mfun k L) * cosh (L - Mfun k L) / (1 + Sm k L)) L := by
  have hlt := Cm_lt_one_add_Sm hk hL
  have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hL]
  have hnum : 0 < 1 + Sm k L + Cm k L := by linarith [Cm_nonneg k hL]
  have hden : 0 < 1 + Sm k L - Cm k L := by linarith
  have h1 : HasDerivAt (fun t => 1 + Sm k t + Cm k t)
      (0 + exp (-k * L) * sinh L + exp (-k * L) * cosh L) L :=
    ((hasDerivAt_const L (1 : ℝ)).add (hasDerivAt_Sm k L)).add (hasDerivAt_Cm k L)
  have h2 : HasDerivAt (fun t => 1 + Sm k t - Cm k t)
      (0 + exp (-k * L) * sinh L - exp (-k * L) * cosh L) L :=
    ((hasDerivAt_const L (1 : ℝ)).add (hasDerivAt_Sm k L)).sub (hasDerivAt_Cm k L)
  have hdiv := h1.div h2 hden.ne'
  have hlog := hdiv.log (div_pos hnum hden).ne'
  have hM := hlog.const_mul (1 / 2 : ℝ)
  have h_ch2 : cosh (Mfun k L) ^ 2 = (1 + Sm k L) ^ 2 / ((1 + Sm k L) ^ 2 - Cm k L ^ 2) := by
    have hch : cosh (Mfun k L) ^ 2 * (1 - tanh (Mfun k L) ^ 2) = 1 := by
      rw [tanh_eq_sinh_div_cosh]
      field_simp [(cosh_pos _).ne']
      have := cosh_sq_sub_sinh_sq (Mfun k L); linarith
    rw [tanh_Mfun hk hL] at hch
    have hpos : 0 < (1 + Sm k L) ^ 2 - Cm k L ^ 2 := by nlinarith
    field_simp [hSm.ne', hpos.ne'] at hch ⊢; linarith
  have h_chsub : cosh (L - Mfun k L) =
      cosh (Mfun k L) * ((1 + Sm k L) * cosh L - Cm k L * sinh L) / (1 + Sm k L) := by
    rw [cosh_sub]
    have hsh : sinh (Mfun k L) = cosh (Mfun k L) * (Cm k L / (1 + Sm k L)) := by
      rw [← tanh_Mfun hk hL, tanh_eq_sinh_div_cosh]
      field_simp [(cosh_pos _).ne']
    rw [hsh]
    field_simp [hSm.ne']
    try ring
  refine (hM).congr_deriv ?_
  dsimp only [Pi.div_apply]
  rw [h_chsub]
  have hpos2 : (1 + Sm k L) ^ 2 - Cm k L ^ 2 ≠ 0 := by nlinarith
  have h_rhs : exp (-k * L) * cosh (Mfun k L) *
      (cosh (Mfun k L) * ((1 + Sm k L) * cosh L - Cm k L * sinh L) / (1 + Sm k L)) /
      (1 + Sm k L) =
      exp (-k * L) * ((1 + Sm k L) * cosh L - Cm k L * sinh L) /
        ((1 + Sm k L) ^ 2 - Cm k L ^ 2) := by
    have : cosh (Mfun k L) * (cosh (Mfun k L) *
        ((1 + Sm k L) * cosh L - Cm k L * sinh L)) =
        cosh (Mfun k L) ^ 2 * ((1 + Sm k L) * cosh L - Cm k L * sinh L) := by ring
    rw [mul_div_assoc', mul_assoc, this, h_ch2]
    field_simp [hSm.ne', hpos2]
  rw [h_rhs]
  field_simp [hnum.ne', hden.ne', hpos2]
  try ring

private noncomputable def Hfun (k L : ℝ) : ℝ :=
  (1 + Sp k (Mfun k L) + Sm k L) * tanh L - Cp k (Mfun k L)

private lemma Hfun_zero (k : ℝ) : Hfun k 0 = 0 := by
  simp [Hfun, Mfun_zero, Sp, Sm, Cp]

private lemma Hfun_nonneg_of_deriv_cond {k R : ℝ} (hk : 0 ≤ k) (hR : 0 ≤ R)
    (hcond : ∀ L ∈ Icc 0 R,
      cosh (L - Mfun k L) ^ 2 ≤
        exp (k * (L - Mfun k L)) * cosh (Mfun k L) / cosh L +
          exp (-k * Mfun k L) * sinh L ^ 2) :
    ∀ L ∈ Icc 0 R, 0 ≤ Hfun k L := by
  have hderiv : ∀ L ∈ Icc 0 R,
      HasDerivAt (Hfun k)
        ((1 + Sp k (Mfun k L) + Sm k L) / cosh L ^ 2 +
          exp (-k * L) * sinh L ^ 2 / cosh L -
          exp (-k * (L - Mfun k L)) * cosh (Mfun k L) * cosh (L - Mfun k L) ^ 2 /
            ((1 + Sm k L) * cosh L)) L := by
    intro L hL
    have hM := hasDerivAt_Mfun hk hL.1
    have hSp := (hasDerivAt_Sp k (Mfun k L)).comp L hM
    have hCp := (hasDerivAt_Cp k (Mfun k L)).comp L hM
    have htanh := hasDerivAt_tanh' L
    have hsum := ((hasDerivAt_const L (1 : ℝ)).add hSp).add (hasDerivAt_Sm k L)
    have hH := (hsum.mul htanh).sub hCp
    refine (hH).congr_deriv ?_
    dsimp only [Pi.add_apply, Function.comp_apply]
    rw [tanh_eq_sinh_div_cosh]
    have h_chsub : cosh (Mfun k L) * cosh L - sinh (Mfun k L) * sinh L =
        cosh (L - Mfun k L) := by
      rw [cosh_sub]; ring
    have h_exp : exp (-k * (L - Mfun k L)) = exp (-k * L) * exp (k * Mfun k L) := by
      rw [← exp_add]; congr 1; ring
    rw [h_exp]
    have hSm : 1 + Sm k L ≠ 0 := by linarith [Sm_nonneg k hL.1]
    field_simp [(cosh_pos L).ne', hSm]
    rw [← h_chsub]; ring
  have hmono : MonotoneOn (Hfun k) (Icc 0 R) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
    · exact fun L hL => (hderiv L hL).continuousAt.continuousWithinAt
    · exact fun L hL => (hderiv L (interior_subset hL)).differentiableAt.differentiableWithinAt
    · intro L hL
      have hLI := interior_subset hL
      rw [(hderiv L hLI).deriv]
      have hSm : 0 < 1 + Sm k L := by linarith [Sm_nonneg k hLI.1]
      have hSp : 0 ≤ Sp k (Mfun k L) := Sp_nonneg k (Mfun_nonneg hk hLI.1)
      have hchM : cosh (Mfun k L) ≤ 1 + Sm k L := cosh_Mfun_le hk hLI.1
      have hchL : 0 < cosh L := cosh_pos L
      have hc := hcond L hLI
      have h1 : exp (-k * (L - Mfun k L)) * cosh (Mfun k L) * cosh (L - Mfun k L) ^ 2 ≤
          cosh (Mfun k L) ^ 2 / cosh L +
            cosh (Mfun k L) * exp (-k * L) * sinh L ^ 2 := by
        have hpos : 0 < exp (-k * (L - Mfun k L)) * cosh (Mfun k L) := by positivity
        have hm := mul_le_mul_of_nonneg_left hc hpos.le
        have he1 : exp (-k * (L - Mfun k L)) * exp (k * (L - Mfun k L)) = 1 := by
          rw [← exp_add]; simp
        have he2 : exp (-k * (L - Mfun k L)) * exp (-k * Mfun k L) = exp (-k * L) := by
          rw [← exp_add]; ring_nf
        calc exp (-k * (L - Mfun k L)) * cosh (Mfun k L) * cosh (L - Mfun k L) ^ 2
            ≤ exp (-k * (L - Mfun k L)) * cosh (Mfun k L) *
              (exp (k * (L - Mfun k L)) * cosh (Mfun k L) / cosh L +
                exp (-k * Mfun k L) * sinh L ^ 2) := hm
          _ = cosh (Mfun k L) ^ 2 / cosh L +
              cosh (Mfun k L) * exp (-k * L) * sinh L ^ 2 := by
            rw [mul_add]
            congr 1
            · rw [mul_div_assoc', mul_comm (exp (-k * (L - Mfun k L))), mul_assoc,
                ← mul_assoc (exp (-k * (L - Mfun k L))), he1, one_mul, ← sq]
            · rw [mul_comm (exp (-k * (L - Mfun k L))), mul_assoc,
                ← mul_assoc (exp (-k * (L - Mfun k L))), he2]; ring
      have h2 : cosh (Mfun k L) ^ 2 / cosh L +
          cosh (Mfun k L) * exp (-k * L) * sinh L ^ 2 ≤
          (1 + Sm k L) ^ 2 / cosh L +
            (1 + Sm k L) * exp (-k * L) * sinh L ^ 2 := by
        have hsq : cosh (Mfun k L) ^ 2 ≤ (1 + Sm k L) ^ 2 :=
          sq_le_sq' (by linarith [cosh_pos (Mfun k L)]) hchM
        have h3 : 0 ≤ exp (-k * L) * sinh L ^ 2 := by positivity
        nlinarith [div_le_div_of_nonneg_right hsq hchL.le, mul_le_mul_of_nonneg_right hchM h3]
      have h3 : exp (-k * (L - Mfun k L)) * cosh (Mfun k L) * cosh (L - Mfun k L) ^ 2 /
          ((1 + Sm k L) * cosh L) ≤
          (1 + Sm k L) / cosh L ^ 2 + exp (-k * L) * sinh L ^ 2 / cosh L := by
        rw [div_le_iff₀ (mul_pos hSm hchL)]
        have h_eq : ((1 + Sm k L) / cosh L ^ 2 +
            exp (-k * L) * sinh L ^ 2 / cosh L) * ((1 + Sm k L) * cosh L) =
            (1 + Sm k L) ^ 2 / cosh L +
              (1 + Sm k L) * exp (-k * L) * sinh L ^ 2 := by
          field_simp [hchL.ne']; try ring
        rw [h_eq]; exact le_trans h1 h2
      have h4 : (1 + Sm k L) / cosh L ^ 2 ≤ (1 + Sp k (Mfun k L) + Sm k L) / cosh L ^ 2 := by
        gcongr; linarith
      linarith
  intro L hL
  have := hmono ⟨le_rfl, hR⟩ hL hL.1
  rwa [Hfun_zero] at this

private lemma log_one_add_div_one_sub_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    log ((1 + u) / (1 - u)) ≤ 2 * u / (1 - u ^ 2) := by
  let f : ℝ → ℝ := fun x => log ((1 + x) / (1 - x)) - 2 * x / (1 - x ^ 2)
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ x ∈ Icc 0 u, HasDerivAt f (-4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have hx1 : 0 < 1 - x := by linarith [hx.2]
    have hxp1 : 0 < 1 + x := by linarith [hx.1]
    have hx2 : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hd1 : HasDerivAt (fun y => (1 + y) / (1 - y)) (2 / (1 - x) ^ 2) x := by
      refine (((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_id x)).div
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)) hx1.ne').congr_deriv ?_
      dsimp only [Pi.sub_apply, Pi.add_apply, id_eq]; field_simp [hx1.ne']; try ring
    have hd2 : HasDerivAt (fun y => 2 * y / (1 - y ^ 2)) (2 * (1 + x ^ 2) / (1 - x ^ 2) ^ 2) x := by
      refine (((hasDerivAt_id x).const_mul 2).div
        ((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).pow 2)) hx2).congr_deriv ?_
      dsimp only [id_eq]; norm_num; field_simp [hx2]; try ring
    refine ((hd1.log (div_pos hxp1 hx1).ne').sub hd2).congr_deriv ?_
    field_simp [hx1.ne', hxp1.ne', hx2]; try ring
  have hfanti : AntitoneOn f (Icc 0 u) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 u)
    · exact fun x hx => (hf_deriv x hx).continuousAt.continuousWithinAt
    · exact fun x hx => (hf_deriv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hf_deriv x (interior_subset hx)).deriv]
      exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg _)
  have hle := hfanti ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
  linarith [hf0]

private lemma exp_kMk_le_three {k : ℝ} (hk2 : 2 ≤ k) :
    exp (k * ((1 / 2) * log ((k + 1) / (k - 1)))) ≤ 3 := by
  let g : ℝ → ℝ := fun t => t * log ((t + 1) / (t - 1))
  have hg_deriv : ∀ t ∈ Ici (2 : ℝ),
      HasDerivAt g (log ((t + 1) / (t - 1)) - 2 * t / (t ^ 2 - 1)) t := by
    intro t ht
    have ht2 : 2 ≤ t := Set.mem_Ici.mp ht
    have ht1 : 0 < t - 1 := by linarith
    have htp1 : 0 < t + 1 := by linarith
    have h1 : HasDerivAt (fun x => (x + 1) / (x - 1)) (-2 / (t - 1) ^ 2) t := by
      refine (((hasDerivAt_id t).add_const 1).div ((hasDerivAt_id t).sub_const 1) ht1.ne').congr_deriv ?_
      dsimp only [id_eq]; field_simp [ht1.ne']; try ring
    refine ((hasDerivAt_id t).mul (h1.log (div_pos htp1 ht1).ne')).congr_deriv ?_
    dsimp only [id_eq]; field_simp [ht1.ne', htp1.ne', (show t ^ 2 - 1 ≠ 0 by nlinarith)]; try ring
  have h_mono : AntitoneOn g (Ici 2) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 2)
    · exact fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht2 : 2 ≤ t := Set.mem_Ici.mp (interior_subset ht)
      rw [(hg_deriv t (interior_subset ht)).deriv]
      have hlog := log_one_add_div_one_sub_le (u := 1 / t) (by positivity)
        (by rw [div_lt_one (by linarith)]; linarith)
      have h_eq1 : (1 + 1 / t) / (1 - 1 / t) = (t + 1) / (t - 1) := by
        field_simp [(show t ≠ 0 by linarith), (show t - 1 ≠ 0 by linarith)]; try ring
      have h_eq2 : 2 * (1 / t) / (1 - (1 / t) ^ 2) = 2 * t / (t ^ 2 - 1) := by
        field_simp [(show t ≠ 0 by linarith), (show t ^ 2 - 1 ≠ 0 by nlinarith)]; try ring
      rw [h_eq1, h_eq2] at hlog
      linarith
  have hle := h_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hk2) hk2
  simp only [g] at hle
  have h2val : (2 : ℝ) * log ((2 + 1) / (2 - 1)) = 2 * log 3 := by norm_num
  rw [h2val] at hle
  have hkMk : k * ((1 / 2) * log ((k + 1) / (k - 1))) ≤ log 3 := by linarith
  calc exp (k * ((1 / 2) * log ((k + 1) / (k - 1))))
      ≤ exp (log 3) := exp_le_exp.mpr hkMk
    _ = 3 := exp_log (by norm_num)

private lemma Hfun_nonneg_case_23_large {k L : ℝ} (hk2 : 2 ≤ k) (hk3 : k ≤ 3) (hL : 3 / 2 ≤ L) :
    0 ≤ Hfun k L := by
  have hk0 : 0 ≤ k := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hM0 : 0 ≤ Mfun k L := Mfun_nonneg hk0 hL0
  have hMtanh : k * tanh (Mfun k L) < 1 := k_mul_tanh_Mfun_lt_one hk0 hL0
  set M : ℝ := Mfun k L
  have hk1 : 0 < k - 1 := by linarith
  have hkp1 : 0 < k + 1 := by linarith
  set Mk : ℝ := (1 / 2) * log ((k + 1) / (k - 1))
  have hMk_pos : 0 < Mk := mul_pos (by norm_num) (log_pos (by rw [one_lt_div hk1]; linarith))
  have htanh_Mk : tanh Mk = 1 / k := by
    have hq : 0 < (k + 1) / (k - 1) := div_pos hkp1 hk1
    have hexp2 : exp (2 * Mk) = (k + 1) / (k - 1) := by
      simp only [Mk]; rw [show (2 : ℝ) * ((1 / 2) * log _) = log _ by ring, exp_log hq]
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
    have hpos : 0 < exp Mk := exp_pos Mk
    have he2 : exp Mk ^ 2 = exp (2 * Mk) := by rw [← exp_nat_mul]; norm_num
    have h_eq : ((exp Mk - (exp Mk)⁻¹) / 2) / ((exp Mk + (exp Mk)⁻¹) / 2) =
        (exp (2 * Mk) - 1) / (exp (2 * Mk) + 1) := by
      rw [← he2]; field_simp [hpos.ne', (show exp Mk ^ 2 + 1 ≠ 0 by positivity)]; try ring
    rw [h_eq, hexp2]; field_simp [hk1.ne', (show k ≠ 0 by linarith)]; try ring
  have hM_le_Mk : M ≤ Mk := by
    by_contra hlt; push_neg at hlt
    have := strictMono_tanh' hlt
    rw [htanh_Mk] at this
    have : 1 < k * tanh M := by
      have := mul_lt_mul_of_pos_left this (show 0 < k by linarith)
      field_simp [(show k ≠ 0 by linarith)] at this; linarith
    linarith
  have htanh_L : 9 / 10 ≤ tanh L := by
    refine le_trans ?_ (strictMono_tanh'.monotone hL)
    rw [tanh_eq_sinh_div_cosh, sinh_eq, cosh_eq, exp_neg]
    have hpos : 0 < exp (3 / 2 : ℝ) := exp_pos _
    have he3 : (19 : ℝ) ≤ exp (3 : ℝ) := by
      have h1 : (2.7182818 : ℝ) < exp 1 := lt_trans (by norm_num) exp_one_gt_d9
      have h3 : exp (3 : ℝ) = exp 1 ^ 3 := by rw [← exp_nat_mul]; norm_num
      rw [h3]
      have : (2.7182818 : ℝ) ^ 3 < exp 1 ^ 3 := pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
      linarith
    have he2 : exp (3 / 2 : ℝ) ^ 2 = exp (3 : ℝ) := by rw [← exp_nat_mul]; norm_num
    have h_eq : ((exp (3 / 2 : ℝ) - (exp (3 / 2 : ℝ))⁻¹) / 2) /
        ((exp (3 / 2 : ℝ) + (exp (3 / 2 : ℝ))⁻¹) / 2) =
        (exp 3 - 1) / (exp 3 + 1) := by
      rw [← he2]; field_simp [hpos.ne', (show exp (3 / 2 : ℝ) ^ 2 + 1 ≠ 0 by positivity)]; try ring
    rw [h_eq, le_div_iff₀ (by positivity)]
    linarith
  have hdec : (1 + Sp k Mk) * (9 / 10) - Cp k Mk ≤ (1 + Sp k M) * (9 / 10) - Cp k M := by
    let g : ℝ → ℝ := fun x => (1 + Sp k x) * (9 / 10) - Cp k x
    have hanti : AntitoneOn g (Icc M Mk) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc M Mk)
      · exact (((continuous_const.add (continuous_Sp k)).mul continuous_const).sub (continuous_Cp k)).continuousOn
      · exact fun x _ => ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_Sp k x)).mul_const (9 / 10)).sub
          (hasDerivAt_Cp k x)).differentiableAt.differentiableWithinAt
      · intro x _
        have hd : HasDerivAt g (exp (k * x) * (sinh x * (9 / 10) - cosh x)) x :=
          ((((hasDerivAt_const x (1 : ℝ)).add (hasDerivAt_Sp k x)).mul_const (9 / 10)).sub
            (hasDerivAt_Cp k x)).congr_deriv (by ring)
        rw [hd.deriv]
        have hlt : sinh x < cosh x := sinh_lt_cosh x
        have hch : 0 < cosh x := cosh_pos x
        have he : 0 < exp (k * x) := exp_pos _
        nlinarith
    exact hanti ⟨le_rfl, hM_le_Mk⟩ ⟨hM_le_Mk, le_rfl⟩ hM_le_Mk
  have h1 := exp_cosh_eq_Sp_add_kCp k Mk
  have h2 := exp_sinh_eq_Cp_add_kSp k Mk
  have h_sh_ch : sinh Mk = cosh Mk / k := by
    have ht := htanh_Mk
    rw [tanh_eq_sinh_div_cosh, div_eq_iff (cosh_pos Mk).ne'] at ht
    rw [ht]; ring
  have hSp_Mk : Sp k Mk = 1 / (k ^ 2 - 1) := by
    have hk21 : k ^ 2 - 1 ≠ 0 := by nlinarith
    have h_rel : k * (Cp k Mk + k * Sp k Mk) = 1 + Sp k Mk + k * Cp k Mk := by
      rw [← h2, ← h1, h_sh_ch]; field_simp [(show k ≠ 0 by linarith)]; try ring
    field_simp [hk21]; linarith
  have hch_Mk : cosh Mk = k / sqrt (k ^ 2 - 1) := by
    have hsq : cosh Mk ^ 2 * (1 - (1 / k) ^ 2) = 1 := by
      have : cosh Mk ^ 2 * (1 - tanh Mk ^ 2) = 1 := by
        rw [tanh_eq_sinh_div_cosh]
        field_simp [(cosh_pos Mk).ne']
        have := cosh_sq_sub_sinh_sq Mk; linarith
      rwa [htanh_Mk] at this
    have hk21 : 0 < k ^ 2 - 1 := by nlinarith
    have h_eq : cosh Mk ^ 2 = (k / sqrt (k ^ 2 - 1)) ^ 2 := by
      rw [div_pow, sq_sqrt hk21.le]
      field_simp [(show k ≠ 0 by linarith), hk21.ne'] at hsq ⊢; linarith
    have hpos : 0 < k / sqrt (k ^ 2 - 1) := div_pos (by linarith) (sqrt_pos.mpr hk21)
    nlinarith [cosh_pos Mk]
  have hsh_Mk : sinh Mk = 1 / sqrt (k ^ 2 - 1) := by
    rw [h_sh_ch, hch_Mk]; field_simp [(show k ≠ 0 by linarith)]; try ring
  have hCp_Mk : Cp k Mk = exp (k * Mk) / sqrt (k ^ 2 - 1) - k / (k ^ 2 - 1) := by
    rw [hSp_Mk, hsh_Mk, mul_one_div, mul_one_div] at h2; linarith
  have hexp_kMk : exp (k * Mk) ≤ 3 := exp_kMk_le_three hk2
  have hMk_pos_val : 0 ≤ (1 + Sp k Mk) * (9 / 10) - Cp k Mk := by
    rw [hSp_Mk, hCp_Mk]
    have hk21 : 0 < k ^ 2 - 1 := by nlinarith
    have hsq : 0 < sqrt (k ^ 2 - 1) := sqrt_pos.mpr hk21
    have h_ub : exp (k * Mk) / sqrt (k ^ 2 - 1) ≤ 3 / sqrt (k ^ 2 - 1) :=
      div_le_div_of_nonneg_right hexp_kMk hsq.le
    have h_sq_ineq : 30 * sqrt (k ^ 2 - 1) ≤ 9 * k ^ 2 + 10 * k := by
      have h1 : (30 * sqrt (k ^ 2 - 1)) ^ 2 ≤ (9 * k ^ 2 + 10 * k) ^ 2 := by
        rw [mul_pow, sq_sqrt hk21.le]
        have : (9 * k ^ 2 + 10 * k) ^ 2 - 30 ^ 2 * (k ^ 2 - 1) =
            81 * (k - 2) ^ 4 + 828 * (k - 2) ^ 3 + 2224 * (k - 2) ^ 2 + 1552 * (k - 2) + 436 := by ring
        nlinarith [sq_nonneg (k - 2), pow_nonneg (sub_nonneg.mpr hk2) 3, pow_nonneg (sub_nonneg.mpr hk2) 4]
      nlinarith
    have h_div : 3 / sqrt (k ^ 2 - 1) ≤ (1 + 1 / (k ^ 2 - 1)) * (9 / 10) + k / (k ^ 2 - 1) := by
      have h_rhs : (1 + 1 / (k ^ 2 - 1)) * (9 / 10) + k / (k ^ 2 - 1) =
          (9 * k ^ 2 + 10 * k) / (10 * (k ^ 2 - 1)) := by field_simp [hk21.ne']; try ring
      rw [h_rhs, div_le_div_iff₀ hsq (by positivity)]
      have : 3 * (10 * (k ^ 2 - 1)) = 30 * sqrt (k ^ 2 - 1) * sqrt (k ^ 2 - 1) := by
        rw [mul_assoc, mul_self_sqrt hk21.le]; ring
      rw [this]
      exact mul_le_mul_of_nonneg_right h_sq_ineq hsq.le
    linarith
  have hSm : 0 ≤ Sm k L := Sm_nonneg k hL0
  have hSp : 0 ≤ Sp k M := Sp_nonneg k hM0
  have h1 : (1 + Sp k M) * (9 / 10) ≤ (1 + Sp k M + Sm k L) * tanh L := by
    calc (1 + Sp k M) * (9 / 10) ≤ (1 + Sp k M + Sm k L) * (9 / 10) := by nlinarith
      _ ≤ (1 + Sp k M + Sm k L) * tanh L := by gcongr
  simp only [Hfun, M]
  linarith

private lemma Hfun_nonneg {k L : ℝ} (hk : 0 ≤ k) (hL : 0 ≤ L) : 0 ≤ Hfun k L := by
  by_cases hk1 : k ≤ 1
  · exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
      test1_case_01 hk hk1 (Mfun_nonneg hk ht.1) (sub_nonneg.mpr (Mfun_le_self hk ht.1))
        (by linarith [two_Mfun_ge_case_01 hk hk1 ht.1]) |> fun h => by
          simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩
  · push_neg at hk1
    by_cases hk2 : k ≤ 2
    · exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
        test1_case_12 hk1.le hk2 (Mfun_nonneg hk ht.1) (sub_nonneg.mpr (Mfun_le_self hk ht.1)) |> fun h => by
          simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩
    · push_neg at hk2
      by_cases hk3 : k ≤ 3
      · by_cases hL15 : L ≤ 3 / 2
        · exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
            test1_case_23_small hk2.le hk3 (Mfun_nonneg hk ht.1)
              (sub_nonneg.mpr (Mfun_le_self hk ht.1))
              (by linarith [ht.2, Mfun_nonneg hk ht.1])
              (k_mul_tanh_Mfun_lt_one hk ht.1).le |> fun h => by
                simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩
        · push_neg at hL15
          exact Hfun_nonneg_case_23_large hk2.le hk3 hL15.le
      · push_neg at hk3
        exact Hfun_nonneg_of_deriv_cond hk hL (fun t ht =>
          test1_case_ge3 hk3.le (Mfun_nonneg hk ht.1) (sub_nonneg.mpr (Mfun_le_self hk ht.1)) |> fun h => by
            simpa [add_sub_cancel] using h) L ⟨hL, le_rfl⟩

/-- The key 3-variable inequality `F(k, L1, L2) ≥ 0` via compact-box minimization! -/
private noncomputable def Fbox (k L1 L2 : ℝ) : ℝ :=
  (Sp k L2 + Sm k L1) ^ 2 + 2 * (Sp k L2 + Sm k L1) - 2 * Cp k L2 * Cm k L1

private lemma hasDerivAt_Fbox_right (k a b : ℝ) :
    HasDerivAt (fun y => Fbox k a y)
      (2 * exp (k * b) * cosh b * ((1 + Sp k b + Sm k a) * tanh b - Cm k a)) b := by
  unfold Fbox
  have h1 := (((hasDerivAt_Sp k b).add_const (Sm k a)).pow 2).add
    (((hasDerivAt_Sp k b).add_const (Sm k a)).const_mul 2)
  have h2 := ((hasDerivAt_Cp k b).const_mul 2).mul_const (Cm k a)
  refine (h1.sub h2).congr_deriv ?_
  norm_num
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos b).ne']
  try ring

private lemma hasDerivAt_Fbox_left (k a b : ℝ) :
    HasDerivAt (fun x => Fbox k x b)
      (2 * exp (-k * a) * cosh a * ((1 + Sp k b + Sm k a) * tanh a - Cp k b)) a := by
  unfold Fbox
  have h1 := (((hasDerivAt_Sm k a).const_add (Sp k b)).pow 2).add
    (((hasDerivAt_Sm k a).const_add (Sp k b)).const_mul 2)
  have h2 := (hasDerivAt_Cm k a).const_mul (2 * Cp k b)
  refine (h1.sub h2).congr_deriv ?_
  norm_num
  rw [tanh_eq_sinh_div_cosh]
  field_simp [(cosh_pos a).ne']
  try ring

private lemma left_deriv_nonpos_of_isMinOn {f : ℝ → ℝ} {a b d : ℝ}
    (hb : a < b) (hd : HasDerivAt f d b) (hmin : ∀ x ∈ Icc a b, f b ≤ f x) : d ≤ 0 := by
  by_contra hpos; push Not at hpos
  have h_ev := hd.tendsto_slope_zero_left
  have h_neg : ∀ᶠ t in 𝓝[<] (0 : ℝ), f (b + t) < f b := by
    filter_upwards [h_ev.eventually (lt_mem_nhds hpos), Ioo_mem_nhdsLT (sub_neg.mpr hb)] with t ht1 ht2
    have ht_neg : t < 0 := ht2.2
    rw [smul_eq_mul] at ht1
    have hmul := mul_lt_mul_of_neg_left ht1 ht_neg
    rw [← mul_assoc, mul_inv_cancel₀ ht_neg.ne, one_mul, mul_zero] at hmul
    linarith
  obtain ⟨t, ht1, ht2⟩ := (h_neg.and (Ioo_mem_nhdsLT (sub_neg.mpr hb))).exists
  have hmem : b + t ∈ Icc a b := ⟨by linarith [ht2.1], by linarith [ht2.2]⟩
  exact absurd (hmin (b + t) hmem) (not_le.mpr ht1)

private lemma Fbox_b_lt_M {k a b : ℝ} (hk : 0 ≤ k) (ha0 : 0 ≤ a) (hb_pos : 0 < b)
    (hB_le : (1 + Sp k b + Sm k a) * tanh b - Cm k a ≤ 0) : b < Mfun k a := by
  have hSp_pos : 0 < Sp k b := intervalIntegral.integral_pos hb_pos
    (by fun_prop : Continuous fun x => exp (k * x) * sinh x).continuousOn
    (fun x hx => mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr hx.1.le))
    ⟨b, ⟨hb_pos.le, le_rfl⟩, mul_pos (exp_pos _) (sinh_pos_iff.mpr hb_pos)⟩
  have htb_pos : 0 < tanh b := by
    rw [tanh_eq_sinh_div_cosh]; exact div_pos (sinh_pos_iff.mpr hb_pos) (cosh_pos b)
  have h_lt : (1 + Sm k a) * tanh b < Cm k a := by
    have h1 : (1 + Sm k a) * tanh b < (1 + Sp k b + Sm k a) * tanh b := by
      nlinarith only [hSp_pos, htb_pos]
    linarith only [h1, hB_le]
  have h_lt2 : tanh b < tanh (Mfun k a) := by
    rw [tanh_Mfun hk ha0, lt_div_iff₀ (by linarith [Sm_nonneg k ha0])]
    linarith only [h_lt]
  by_contra hge; push Not at hge
  linarith only [h_lt2, strictMono_tanh'.monotone hge]

private lemma Fbox_H_pos {k a b : ℝ} (hk : 0 ≤ k) (ha0 : 0 ≤ a) (hb_lt_M : b < Mfun k a) :
    0 < (1 + Sp k b + Sm k a) * tanh a - Cp k b := by
  let g : ℝ → ℝ := fun y => (1 + Sp k y + Sm k a) * tanh a - Cp k y
  have hstrict : StrictAntiOn g (Icc b (Mfun k a)) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc b (Mfun k a))
    · have hSp_c := continuous_Sp k
      have hCp_c := continuous_Cp k
      exact ((((continuous_const (y := (1 : ℝ))).add hSp_c).add (continuous_const (y := Sm k a))).mul_const
        (tanh a)).sub hCp_c |>.continuousOn
    · intro y _
      have hd : HasDerivAt g (exp (k * y) * (sinh y * tanh a - cosh y)) y :=
        (((((hasDerivAt_const y (1 : ℝ)).add (hasDerivAt_Sp k y)).add_const (Sm k a)).mul_const
          (tanh a)).sub (hasDerivAt_Cp k y)).congr_deriv (by ring)
      rw [hd.deriv]
      have ht1 : tanh a < 1 := by
        rw [tanh_eq_sinh_div_cosh, div_lt_one (cosh_pos a)]; exact sinh_lt_cosh a
      have hsh_lt : sinh y < cosh y := sinh_lt_cosh y
      have hsh_abs : |sinh y| < cosh y := by
        rw [abs_lt]; constructor
        · have := sinh_lt_cosh (-y); rw [sinh_neg, cosh_neg] at this; linarith
        · exact hsh_lt
      have ht_nn : 0 ≤ tanh a := by
        rw [tanh_eq_sinh_div_cosh]
        exact div_nonneg (sinh_nonneg_iff.mpr ha0) (cosh_pos a).le
      have hneg : sinh y * tanh a < cosh y := by
        calc sinh y * tanh a ≤ |sinh y| * tanh a := by
              gcongr; exact le_abs_self _
          _ ≤ |sinh y| * 1 := by gcongr
          _ < cosh y := by linarith
      exact mul_neg_of_pos_of_neg (exp_pos _) (sub_neg.mpr hneg)
  have hgt : g (Mfun k a) < g b := hstrict ⟨le_rfl, hb_lt_M.le⟩ ⟨hb_lt_M.le, le_rfl⟩ hb_lt_M
  have hge0 : 0 ≤ g (Mfun k a) := Hfun_nonneg hk ha0
  linarith only [hgt, hge0]

private lemma continuous_Fbox (k : ℝ) : Continuous (fun p : ℝ × ℝ => Fbox k p.1 p.2) := by
  unfold Fbox
  have hSp : Continuous (fun p : ℝ × ℝ => Sp k p.2) := (continuous_Sp k).comp continuous_snd
  have hSm : Continuous (fun p : ℝ × ℝ => Sm k p.1) := (continuous_Sm k).comp continuous_fst
  have hCp : Continuous (fun p : ℝ × ℝ => Cp k p.2) := (continuous_Cp k).comp continuous_snd
  have hCm : Continuous (fun p : ℝ × ℝ => Cm k p.1) := (continuous_Cm k).comp continuous_fst
  exact (((hSp.add hSm).pow 2).add (continuous_const.mul (hSp.add hSm))).sub ((continuous_const.mul hCp).mul hCm)

private lemma nonneg_of_box_min {F : ℝ → ℝ → ℝ} {L1 L2 : ℝ} (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2)
    (hcont : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (h0x : ∀ b, 0 ≤ b → 0 ≤ F 0 b)
    (hx0 : ∀ a, 0 ≤ a → 0 ≤ F a 0)
    (hno_int : ∀ a b, 0 < a → 0 < b →
      (∀ y ∈ Icc 0 b, F a b ≤ F a y) →
      (∀ x ∈ Icc 0 a, F a b ≤ F x b) → False) :
    0 ≤ F L1 L2 := by
  set R : ℝ := max L1 L2 + 1
  have hR : 0 < R := lt_of_le_of_lt (le_trans hL1 (le_max_left _ _)) (lt_add_one _)
  have hL1R : L1 ≤ R := le_trans (le_max_left _ _) (le_of_lt (lt_add_one _))
  have hL2R : L2 ≤ R := le_trans (le_max_right _ _) (le_of_lt (lt_add_one _))
  have hcomp : IsCompact (Icc 0 R ×ˢ Icc 0 R) := isCompact_Icc.prod isCompact_Icc
  have hne : (Icc 0 R ×ˢ Icc 0 R).Nonempty := ⟨(0, 0), ⟨⟨le_rfl, hR.le⟩, ⟨le_rfl, hR.le⟩⟩⟩
  obtain ⟨⟨a, b⟩, ⟨⟨ha0, haR⟩, ⟨hb0, hbR⟩⟩, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  have hmin' : ∀ x y, x ∈ Icc 0 R → y ∈ Icc 0 R → F a b ≤ F x y :=
    fun x y hx hy => isMinOn_iff.mp hmin (x, y) ⟨hx, hy⟩
  suffices h0 : 0 ≤ F a b from le_trans h0 (hmin' L1 L2 ⟨hL1, hL1R⟩ ⟨hL2, hL2R⟩)
  by_cases ha : a = 0
  · subst ha; exact h0x b hb0
  by_cases hb : b = 0
  · subst hb; exact hx0 a ha0
  exact False.elim (hno_int a b (lt_of_le_of_ne ha0 (Ne.symm ha)) (lt_of_le_of_ne hb0 (Ne.symm hb))
    (fun y hy => hmin' a y ⟨ha0, haR⟩ ⟨hy.1, le_trans hy.2 hbR⟩)
    (fun x hx => hmin' x b ⟨hx.1, le_trans hx.2 haR⟩ ⟨hb0, hbR⟩))

private lemma Fbox_nonneg {k L1 L2 : ℝ} (hk : 0 ≤ k) (hL1 : 0 ≤ L1) (hL2 : 0 ≤ L2) :
    0 ≤ Fbox k L1 L2 := by
  refine nonneg_of_box_min hL1 hL2 (continuous_Fbox k) ?_ ?_ ?_
  · intro b hb0
    simp only [Fbox, Sm, Cm, intervalIntegral.integral_same, add_zero, mul_zero, sub_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Sp_nonneg k hb0))
  · intro a ha0
    simp only [Fbox, Sp, Cp, intervalIntegral.integral_same, zero_add, mul_zero, zero_mul, sub_zero]
    exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (Sm_nonneg k ha0))
  · intro a b ha_pos hb_pos hmin_y hmin_x
    have hd2_le := left_deriv_nonpos_of_isMinOn hb_pos (hasDerivAt_Fbox_right k a b) hmin_y
    have hB_le : (1 + Sp k b + Sm k a) * tanh b - Cm k a ≤ 0 :=
      nonpos_of_mul_nonpos_right hd2_le (mul_pos (mul_pos (by norm_num) (exp_pos _)) (cosh_pos _))
    have hb_lt_M : b < Mfun k a := Fbox_b_lt_M hk ha_pos.le hb_pos hB_le
    have hH_pos : 0 < (1 + Sp k b + Sm k a) * tanh a - Cp k b := Fbox_H_pos hk ha_pos.le hb_lt_M
    have hd1_le := left_deriv_nonpos_of_isMinOn ha_pos (hasDerivAt_Fbox_left k a b) hmin_x
    have hd1_pos : 0 < 2 * exp (-k * a) * cosh a * ((1 + Sp k b + Sm k a) * tanh a - Cp k b) :=
      mul_pos (mul_pos (mul_pos (by norm_num) (exp_pos _)) (cosh_pos _)) hH_pos
    exact absurd hd1_pos (not_lt.mpr hd1_le)

/-! ### Section 3: Universal inequality for `0 ≤ f(x) ≤ f(0) exp(k x)` on `[a, b]` -/

private lemma universal_quad_ineq_k_nonneg {k a b : ℝ} {g h : ℝ → ℝ}
    (hk : 0 ≤ k) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hg_cont : ContinuousOn g (Icc 0 b)) (hh_cont : ContinuousOn h (Icc 0 a))
    (hg_nn : ∀ x ∈ Icc 0 b, 0 ≤ g x) (hg_ub : ∀ x ∈ Icc 0 b, g x ≤ exp (k * x))
    (hh_nn : ∀ y ∈ Icc 0 a, 0 ≤ h y) (hh_ub : ∀ y ∈ Icc 0 a, h y ≤ exp (-k * y)) :
    let Cp_g := ∫ x in (0 : ℝ)..b, g x * cosh x
    let Sp_g := ∫ x in (0 : ℝ)..b, g x * sinh x
    let Cm_h := ∫ y in (0 : ℝ)..a, h y * cosh y
    let Sm_h := ∫ y in (0 : ℝ)..a, h y * sinh y
    0 ≤ (Sp_g + Sm_h) ^ 2 + 2 * (Sp_g + Sm_h) - 2 * Cp_g * Cm_h := by
  intro Cp_g Sp_g Cm_h Sm_h
  -- Express via u = C + S, v = C - S
  set up : ℝ := ∫ x in (0 : ℝ)..b, g x * exp x
  set vp : ℝ := ∫ x in (0 : ℝ)..b, g x * exp (-x)
  set um : ℝ := ∫ y in (0 : ℝ)..a, h y * exp y
  set vm : ℝ := ∫ y in (0 : ℝ)..a, h y * exp (-y)
  have hg_int_e : IntervalIntegrable (fun x => g x * exp x) volume 0 b :=
    (hg_cont.mul continuous_exp.continuousOn).intervalIntegrable_of_Icc hb
  have hg_int_ne : IntervalIntegrable (fun x => g x * exp (-x)) volume 0 b :=
    (hg_cont.mul (continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable_of_Icc hb
  have hh_int_e : IntervalIntegrable (fun y => h y * exp y) volume 0 a :=
    (hh_cont.mul continuous_exp.continuousOn).intervalIntegrable_of_Icc ha
  have hh_int_ne : IntervalIntegrable (fun y => h y * exp (-y)) volume 0 a :=
    (hh_cont.mul (continuous_exp.comp continuous_neg).continuousOn).intervalIntegrable_of_Icc ha
  have hCp_eq : Cp_g = (up + vp) / 2 := by
    simp only [Cp_g, up, vp, cosh_eq]
    rw [← intervalIntegral.integral_add hg_int_e hg_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hSp_eq : Sp_g = (up - vp) / 2 := by
    simp only [Sp_g, up, vp, sinh_eq]
    rw [← intervalIntegral.integral_sub hg_int_e hg_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hCm_eq : Cm_h = (um + vm) / 2 := by
    simp only [Cm_h, um, vm, cosh_eq]
    rw [← intervalIntegral.integral_add hh_int_e hh_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  have hSm_eq : Sm_h = (um - vm) / 2 := by
    simp only [Sm_h, um, vm, sinh_eq]
    rw [← intervalIntegral.integral_sub hh_int_e hh_int_ne, ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  -- Step 1: Find L2 ∈ [0, b] with ∫_0^{L2} e^{(k-1)x} dx = vp, and show up ≥ ∫_0^{L2} e^{(k+1)x} dx!
  let Φp : ℝ → ℝ := fun L => ∫ x in (0 : ℝ)..L, exp (k * x) * exp (-x)
  have hΦp_cont : ContinuousOn Φp (Icc 0 b) :=
    (continuous_iff_continuousAt.mpr fun L =>
      (intervalIntegral.integral_hasDerivAt_right
        (((continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_exp.comp continuous_neg)).intervalIntegrable 0 L)
        (Continuous.stronglyMeasurableAtFilter
          ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
            (continuous_exp.comp continuous_neg)) _ _)
        ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_exp.comp continuous_neg)).continuousAt).continuousAt).continuousOn
  have hvp_nn : 0 ≤ vp := intervalIntegral.integral_nonneg hb fun x hx =>
    mul_nonneg (hg_nn x hx) (exp_pos _).le
  have hvp_ub : vp ≤ Φp b := intervalIntegral.integral_mono_on hb hg_int_ne
    (((continuous_exp.comp (continuous_const.mul continuous_id)).mul
      (continuous_exp.comp continuous_neg)).intervalIntegrable 0 b)
    fun x hx => mul_le_mul_of_nonneg_right (hg_ub x hx) (exp_pos _).le
  have hΦp0 : Φp 0 = 0 := intervalIntegral.integral_same
  obtain ⟨L2, ⟨hL2_0, hL2_b⟩, hL2_eq⟩ := intermediate_value_Icc hb hΦp_cont ⟨by linarith, hvp_ub⟩
  set up0 : ℝ := ∫ x in (0 : ℝ)..L2, exp (k * x) * exp x
  have hup_ge : up0 ≤ up := by
    -- up - up0 = ∫_0^b (g(x) - 1_{[0,L2]} e^{kx}) (e^x - e^{2 L2} e^{-x}) dx ≥ 0!
    have h1 : vp = ∫ x in (0 : ℝ)..L2, exp (k * x) * exp (-x) := hL2_eq.symm
    have heq : up - up0 =
        (∫ x in (0 : ℝ)..L2, (exp (k * x) - g x) * (exp (2 * L2) * exp (-x) - exp x)) +
        (∫ x in L2..b, g x * (exp x - exp (2 * L2) * exp (-x))) := by
      have hg_e1 : IntervalIntegrable (fun x => g x * exp x) volume 0 L2 :=
        hg_int_e.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have hg_e2 : IntervalIntegrable (fun x => g x * exp x) volume L2 b :=
        hg_int_e.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have hg_ne1 : IntervalIntegrable (fun x => g x * exp (-x)) volume 0 L2 :=
        hg_int_ne.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have hg_ne2 : IntervalIntegrable (fun x => g x * exp (-x)) volume L2 b :=
        hg_int_ne.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL2_0, hL2_b⟩)))
      have he_e1 : IntervalIntegrable (fun x => exp (k * x) * exp x) volume 0 L2 :=
        ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_exp).intervalIntegrable 0 L2
      have he_ne1 : IntervalIntegrable (fun x => exp (k * x) * exp (-x)) volume 0 L2 :=
        ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_exp.comp continuous_neg)).intervalIntegrable 0 L2
      have hvp_split : vp = (∫ x in (0 : ℝ)..L2, g x * exp (-x)) +
          ∫ x in L2..b, g x * exp (-x) := (intervalIntegral.integral_add_adjacent_intervals hg_ne1 hg_ne2).symm
      have hup_split : up = (∫ x in (0 : ℝ)..L2, g x * exp x) +
          ∫ x in L2..b, g x * exp x := (intervalIntegral.integral_add_adjacent_intervals hg_e1 hg_e2).symm
      have h_i1 : ∫ x in (0 : ℝ)..L2, (exp (k * x) - g x) * (exp (2 * L2) * exp (-x) - exp x) =
          exp (2 * L2) * (Φp L2 - ∫ x in (0 : ℝ)..L2, g x * exp (-x)) -
          (up0 - ∫ x in (0 : ℝ)..L2, g x * exp x) := by
        have hpt : ∀ x, (exp (k * x) - g x) * (exp (2 * L2) * exp (-x) - exp x) =
            (exp (2 * L2) * (exp (k * x) * exp (-x)) -
              exp (2 * L2) * (g x * exp (-x))) -
            (exp (k * x) * exp x - g x * exp x) := fun x => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub
          ((he_ne1.const_mul _).sub (hg_ne1.const_mul _)) (he_e1.sub hg_e1),
          intervalIntegral.integral_sub (he_ne1.const_mul _) (hg_ne1.const_mul _),
          intervalIntegral.integral_sub he_e1 hg_e1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        simp [Φp, up0]; ring
      have h_i2 : ∫ x in L2..b, g x * (exp x - exp (2 * L2) * exp (-x)) =
          (∫ x in L2..b, g x * exp x) -
          exp (2 * L2) * ∫ x in L2..b, g x * exp (-x) := by
        have hpt : ∀ x, g x * (exp x - exp (2 * L2) * exp (-x)) =
            g x * exp x - exp (2 * L2) * (g x * exp (-x)) := fun x => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub hg_e2 (hg_ne2.const_mul _), intervalIntegral.integral_const_mul]
      rw [h_i1, h_i2, hL2_eq, hvp_split, hup_split]
      ring
    have hnn1 : 0 ≤ ∫ x in (0 : ℝ)..L2, (exp (k * x) - g x) * (exp (2 * L2) * exp (-x) - exp x) :=
      intervalIntegral.integral_nonneg hL2_0 fun x hx => by
        apply mul_nonneg (sub_nonneg.mpr (hg_ub x ⟨hx.1, le_trans hx.2 hL2_b⟩))
        rw [sub_nonneg, ← exp_add]
        exact exp_le_exp.mpr (by linarith [hx.2])
    have hnn2 : 0 ≤ ∫ x in L2..b, g x * (exp x - exp (2 * L2) * exp (-x)) :=
      intervalIntegral.integral_nonneg hL2_b fun x hx => by
        apply mul_nonneg (hg_nn x ⟨le_trans hL2_0 hx.1, hx.2⟩)
        rw [sub_nonneg, ← exp_add]
        exact exp_le_exp.mpr (by linarith [hx.1])
    linarith
  -- Step 2: Find L1 ∈ [0, a] with ∫_0^{L1} e^{(-k+1)y} dy = um, and show vm ≤ ∫_0^{L1} e^{(-k-1)y} dy!
  let Ψm : ℝ → ℝ := fun L => ∫ y in (0 : ℝ)..L, exp (-k * y) * exp y
  have hΨm_cont : ContinuousOn Ψm (Icc 0 a) :=
    (continuous_iff_continuousAt.mpr fun L =>
      (intervalIntegral.integral_hasDerivAt_right
        (((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_exp).intervalIntegrable 0 L)
        (Continuous.stronglyMeasurableAtFilter
          ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_exp) _ _)
        ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_exp).continuousAt).continuousAt).continuousOn
  have hum_nn : 0 ≤ um := intervalIntegral.integral_nonneg ha fun y hy =>
    mul_nonneg (hh_nn y hy) (exp_pos _).le
  have hum_ub : um ≤ Ψm a := intervalIntegral.integral_mono_on ha hh_int_e
    (((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_exp).intervalIntegrable 0 a)
    fun y hy => mul_le_mul_of_nonneg_right (hh_ub y hy) (exp_pos _).le
  have hΨm0 : Ψm 0 = 0 := intervalIntegral.integral_same
  obtain ⟨L1, ⟨hL1_0, hL1_a⟩, hL1_eq⟩ := intermediate_value_Icc ha hΨm_cont ⟨by linarith, hum_ub⟩
  set vm0 : ℝ := ∫ y in (0 : ℝ)..L1, exp (-k * y) * exp (-y)
  have hvm_le : vm ≤ vm0 := by
    have heq : vm0 - vm =
        (∫ y in (0 : ℝ)..L1, (exp (-k * y) - h y) * (exp (-y) - exp (-2 * L1) * exp y)) +
        (∫ y in L1..a, h y * (exp (-2 * L1) * exp y - exp (-y))) := by
      have hh_e1 : IntervalIntegrable (fun y => h y * exp y) volume 0 L1 :=
        hh_int_e.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have hh_e2 : IntervalIntegrable (fun y => h y * exp y) volume L1 a :=
        hh_int_e.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have hh_ne1 : IntervalIntegrable (fun y => h y * exp (-y)) volume 0 L1 :=
        hh_int_ne.mono_set (uIcc_subset_uIcc_left (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have hh_ne2 : IntervalIntegrable (fun y => h y * exp (-y)) volume L1 a :=
        hh_int_ne.mono_set (uIcc_subset_uIcc_right (Set.mem_uIcc.mpr (Or.inl ⟨hL1_0, hL1_a⟩)))
      have he_e1 : IntervalIntegrable (fun y => exp (-k * y) * exp y) volume 0 L1 :=
        ((continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_exp).intervalIntegrable 0 L1
      have he_ne1 : IntervalIntegrable (fun y => exp (-k * y) * exp (-y)) volume 0 L1 :=
        ((continuous_exp.comp (continuous_const.mul continuous_id)).mul
          (continuous_exp.comp continuous_neg)).intervalIntegrable 0 L1
      have hum_split : um = (∫ y in (0 : ℝ)..L1, h y * exp y) +
          ∫ y in L1..a, h y * exp y := (intervalIntegral.integral_add_adjacent_intervals hh_e1 hh_e2).symm
      have hvm_split : vm = (∫ y in (0 : ℝ)..L1, h y * exp (-y)) +
          ∫ y in L1..a, h y * exp (-y) := (intervalIntegral.integral_add_adjacent_intervals hh_ne1 hh_ne2).symm
      have h_i1 : ∫ y in (0 : ℝ)..L1, (exp (-k * y) - h y) * (exp (-y) - exp (-2 * L1) * exp y) =
          (vm0 - ∫ y in (0 : ℝ)..L1, h y * exp (-y)) -
          exp (-2 * L1) * (Ψm L1 - ∫ y in (0 : ℝ)..L1, h y * exp y) := by
        have hpt : ∀ y, (exp (-k * y) - h y) * (exp (-y) - exp (-2 * L1) * exp y) =
            (exp (-k * y) * exp (-y) - h y * exp (-y)) -
            (exp (-2 * L1) * (exp (-k * y) * exp y) -
              exp (-2 * L1) * (h y * exp y)) := fun y => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub (he_ne1.sub hh_ne1)
          ((he_e1.const_mul _).sub (hh_e1.const_mul _)),
          intervalIntegral.integral_sub he_ne1 hh_ne1,
          intervalIntegral.integral_sub (he_e1.const_mul _) (hh_e1.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        simp [Ψm, vm0]; ring
      have h_i2 : ∫ y in L1..a, h y * (exp (-2 * L1) * exp y - exp (-y)) =
          exp (-2 * L1) * (∫ y in L1..a, h y * exp y) -
          ∫ y in L1..a, h y * exp (-y) := by
        have hpt : ∀ y, h y * (exp (-2 * L1) * exp y - exp (-y)) =
            exp (-2 * L1) * (h y * exp y) - h y * exp (-y) := fun y => by ring
        simp_rw [hpt]
        rw [intervalIntegral.integral_sub (hh_e2.const_mul _) hh_ne2, intervalIntegral.integral_const_mul]
      rw [h_i1, h_i2, hL1_eq, hum_split, hvm_split]
      ring
    have hnn1 : 0 ≤ ∫ y in (0 : ℝ)..L1, (exp (-k * y) - h y) * (exp (-y) - exp (-2 * L1) * exp y) :=
      intervalIntegral.integral_nonneg hL1_0 fun y hy => by
        apply mul_nonneg (sub_nonneg.mpr (hh_ub y ⟨hy.1, le_trans hy.2 hL1_a⟩))
        rw [sub_nonneg, ← exp_add]
        exact exp_le_exp.mpr (by linarith [hy.2])
    have hnn2 : 0 ≤ ∫ y in L1..a, h y * (exp (-2 * L1) * exp y - exp (-y)) :=
      intervalIntegral.integral_nonneg hL1_a fun y hy => by
        apply mul_nonneg (hh_nn y ⟨le_trans hL1_0 hy.1, hy.2⟩)
        rw [sub_nonneg, ← exp_add]
        exact exp_le_exp.mpr (by linarith [hy.1])
    linarith
  -- Step 3: Check vm0 ≤ 1 and monotonicity of F in up and vm!
  have hvm0_le1 : vm0 ≤ 1 := by
    calc vm0 ≤ ∫ y in (0 : ℝ)..L1, exp (-y) := by
          apply intervalIntegral.integral_mono_on hL1_0
            ((by fun_prop : Continuous fun y => exp (-k * y) * exp (-y)).intervalIntegrable 0 L1)
            ((by fun_prop : Continuous fun y => exp (-y)).intervalIntegrable 0 L1)
          intro y hy
          have he : exp (-k * y) ≤ 1 := exp_le_one_iff.mpr (by nlinarith [hy.1])
          nlinarith [exp_pos (-y)]
      _ = 1 - exp (-L1) := by
          have hF : ∀ y, HasDerivAt (fun x => -exp (-x)) (exp (-y)) y := fun y =>
            (((hasDerivAt_exp (-y)).comp y (hasDerivAt_neg y)).neg).congr_deriv (by ring)
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ => hF y)
            ((by fun_prop : Continuous fun y => exp (-y)).intervalIntegrable 0 L1)]
          simp; ring
      _ ≤ 1 := by linarith [exp_pos (-L1)]
  -- Connect (up0, vp) to (Cp k L2, Sp k L2) and (um, vm0) to (Cm k L1, Sm k L1)
  have hCp0 : Cp k L2 = (up0 + vp) / 2 := by
    rw [← hL2_eq]; simp only [Cp, up0, Φp, cosh_eq]
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun x => exp (k * x) * exp x).intervalIntegrable 0 L2)
      ((by fun_prop : Continuous fun x => exp (k * x) * exp (-x)).intervalIntegrable 0 L2),
      ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hSp0 : Sp k L2 = (up0 - vp) / 2 := by
    rw [← hL2_eq]; simp only [Sp, up0, Φp, sinh_eq]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun x => exp (k * x) * exp x).intervalIntegrable 0 L2)
      ((by fun_prop : Continuous fun x => exp (k * x) * exp (-x)).intervalIntegrable 0 L2),
      ← intervalIntegral.integral_div]
    congr 1; ext x; ring
  have hCm0 : Cm k L1 = (um + vm0) / 2 := by
    rw [← hL1_eq]; simp only [Cm, Ψm, vm0, cosh_eq]
    rw [← intervalIntegral.integral_add
      ((by fun_prop : Continuous fun y => exp (-k * y) * exp y).intervalIntegrable 0 L1)
      ((by fun_prop : Continuous fun y => exp (-k * y) * exp (-y)).intervalIntegrable 0 L1),
      ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  have hSm0 : Sm k L1 = (um - vm0) / 2 := by
    rw [← hL1_eq]; simp only [Sm, Ψm, vm0, sinh_eq]
    rw [← intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => exp (-k * y) * exp y).intervalIntegrable 0 L1)
      ((by fun_prop : Continuous fun y => exp (-k * y) * exp (-y)).intervalIntegrable 0 L1),
      ← intervalIntegral.integral_div]
    congr 1; ext y; ring
  have hF0 : 0 ≤ Fbox k L1 L2 := Fbox_nonneg hk hL1_0 hL2_0
  have hSp0_nn : 0 ≤ Sp k L2 := Sp_nonneg k hL2_0
  have hSm0_nn : 0 ≤ Sm k L1 := Sm_nonneg k hL1_0
  have hCp0_nn : 0 ≤ Cp k L2 := Cp_nonneg k hL2_0
  -- Algebraic monotonicity: replacing up ≥ up0 and vm ≤ vm0 increases F!
  set dp : ℝ := (up - up0) / 2
  set dm : ℝ := (vm0 - vm) / 2
  have hdp : 0 ≤ dp := by dsimp [dp]; linarith
  have hdm : 0 ≤ dm := by dsimp [dm]; linarith
  have h_id :
      (Sp_g + Sm_h) ^ 2 + 2 * (Sp_g + Sm_h) - 2 * Cp_g * Cm_h - Fbox k L1 L2 =
      dp ^ 2 + 2 * dp * (Sp k L2 + (1 - vm0)) +
      dm ^ 2 + 2 * dm * (Sp k L2 + Sm k L1 + 1 + Cp k L2 + 2 * dp) := by
    simp only [Fbox, hCp_eq, hSp_eq, hCm_eq, hSm_eq, hCp0, hSp0, hCm0, hSm0, dp, dm]
    ring
  have h_diff_nn : 0 ≤ dp ^ 2 + 2 * dp * (Sp k L2 + (1 - vm0)) +
      dm ^ 2 + 2 * dm * (Sp k L2 + Sm k L1 + 1 + Cp k L2 + 2 * dp) := by
    have h1 : 0 ≤ Sp k L2 + (1 - vm0) := by linarith
    have h2 : 0 ≤ Sp k L2 + Sm k L1 + 1 + Cp k L2 + 2 * dp := by linarith
    nlinarith
  linarith

private lemma universal_deriv2_bound {f : ℝ → ℝ} {u v t k : ℝ}
    (hu : u ≤ t) (htv : t ≤ v)
    (hf_cont : ContinuousOn f (Icc u v))
    (hf_pos : 0 < f t)
    (hf_nn : ∀ y ∈ Icc u v, 0 ≤ f y)
    (hf_ub : ∀ y ∈ Icc u v, f y ≤ f t * exp (k * (y - t))) :
    let Cp_t := ∫ y in t..v, f y * cosh (y - t)
    let Sp_t := ∫ y in t..v, f y * sinh (y - t)
    let Cm_t := ∫ y in u..t, f y * cosh (t - y)
    let Sm_t := ∫ y in u..t, f y * sinh (t - y)
    (Cp_t + Cm_t) ^ 2 ≤
      2 * (Cm_t - Cp_t) ^ 2 + 2 * (Sp_t + Sm_t) ^ 2 + 4 * f t * (Sp_t + Sm_t) := by
  intro Cp_t Sp_t Cm_t Sm_t
  -- Normalize by f t > 0 and shift to 0: g(x) = f(t + x) / f(t) on [0, v - t], h(y) = f(t - y) / f(t) on [0, t - u]
  let g : ℝ → ℝ := fun x => f (t + x) / f t
  let h : ℝ → ℝ := fun y => f (t - y) / f t
  have hCp_eq : Cp_t / f t = ∫ x in (0 : ℝ)..(v - t), g x * cosh x := by
    simp only [Cp_t, g]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_add_left (fun y => f y * cosh (y - t) / f t) t (a := 0) (b := v - t)
    simpa [add_sub_cancel_left, mul_div_right_comm] using hsub.symm
  have hSp_eq : Sp_t / f t = ∫ x in (0 : ℝ)..(v - t), g x * sinh x := by
    simp only [Sp_t, g]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_add_left (fun y => f y * sinh (y - t) / f t) t (a := 0) (b := v - t)
    simpa [add_sub_cancel_left, mul_div_right_comm] using hsub.symm
  have hCm_eq : Cm_t / f t = ∫ y in (0 : ℝ)..(t - u), h y * cosh y := by
    simp only [Cm_t, h]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_sub_left (fun y => f y * cosh (t - y) / f t) t (a := 0) (b := t - u)
    simpa [sub_sub_cancel, mul_div_right_comm] using hsub.symm
  have hSm_eq : Sm_t / f t = ∫ y in (0 : ℝ)..(t - u), h y * sinh y := by
    simp only [Sm_t, h]
    rw [← intervalIntegral.integral_div]
    have hsub := intervalIntegral.integral_comp_sub_left (fun y => f y * sinh (t - y) / f t) t (a := 0) (b := t - u)
    simpa [sub_sub_cancel, mul_div_right_comm] using hsub.symm
  have hg_cont : ContinuousOn g (Icc 0 (v - t)) := by
    refine (hf_cont.comp (by fun_prop : Continuous fun x => t + x).continuousOn fun x hx => ?_).div_const _
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_cont : ContinuousOn h (Icc 0 (t - u)) := by
    refine (hf_cont.comp (by fun_prop : Continuous fun y => t - y).continuousOn fun y hy => ?_).div_const _
    exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hg_nn : ∀ x ∈ Icc 0 (v - t), 0 ≤ g x := fun x hx =>
    div_nonneg (hf_nn (t + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩) hf_pos.le
  have hh_nn : ∀ y ∈ Icc 0 (t - u), 0 ≤ h y := fun y hy =>
    div_nonneg (hf_nn (t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩) hf_pos.le
  have hg_ub : ∀ x ∈ Icc 0 (v - t), g x ≤ exp (k * x) := fun x hx => by
    rw [show g x = f (t + x) / f t from rfl, div_le_iff₀ hf_pos, mul_comm]
    simpa [add_sub_cancel_left] using hf_ub (t + x) ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hh_ub : ∀ y ∈ Icc 0 (t - u), h y ≤ exp (-k * y) := fun y hy => by
    rw [show h y = f (t - y) / f t from rfl, div_le_iff₀ hf_pos, mul_comm]
    have := hf_ub (t - y) ⟨by linarith [hy.2], by linarith [hy.1]⟩
    simpa [sub_sub_cancel_left, mul_neg, neg_mul] using this
  have hF : 0 ≤ (Sp_t / f t + Sm_t / f t) ^ 2 + 2 * (Sp_t / f t + Sm_t / f t) -
      2 * (Cp_t / f t) * (Cm_t / f t) := by
    by_cases hk : 0 ≤ k
    · rw [hCp_eq, hSp_eq, hCm_eq, hSm_eq]
      exact universal_quad_ineq_k_nonneg hk (sub_nonneg.mpr hu) (sub_nonneg.mpr htv)
        hg_cont hh_cont hg_nn hg_ub hh_nn hh_ub
    · push_neg at hk
      rw [hCp_eq, hSp_eq, hCm_eq, hSm_eq]
      have hsym := universal_quad_ineq_k_nonneg (neg_nonneg.mpr hk.le) (sub_nonneg.mpr htv) (sub_nonneg.mpr hu)
        hh_cont hg_cont hh_nn (fun y hy => by simpa using hh_ub y hy) hg_nn (fun x hx => by simpa using hg_ub x hx)
      linarith
  have h_mul := mul_nonneg hF (sq_nonneg (f t))
  have h_eq : ((Sp_t / f t + Sm_t / f t) ^ 2 + 2 * (Sp_t / f t + Sm_t / f t) -
      2 * (Cp_t / f t) * (Cm_t / f t)) * f t ^ 2 =
      (Sp_t + Sm_t) ^ 2 + 2 * f t * (Sp_t + Sm_t) - 2 * Cp_t * Cm_t := by
    field_simp [hf_pos.ne']; try ring
  rw [h_eq] at h_mul
  nlinarith [sq_nonneg (Cm_t - Cp_t)]

/-! ### Section 4: One-sided log-concave tail lemma `C_+ D_+ ≤ S_+^2` -/

private lemma one_sided_CD_le_S_sq {c d L : ℝ} (hc : 0 ≤ c) (hL : 0 ≤ L) :
    let f : ℝ → ℝ := fun t => exp (-c * (t + d) ^ 2)
    let C := ∫ t in (0 : ℝ)..L, f t * cosh t
    let D := ∫ t in (0 : ℝ)..L, f t * (cosh t - 1)
    let S := ∫ t in (0 : ℝ)..L, f t * sinh t
    C * D ≤ S ^ 2 := by
  intro f C D S
  by_cases hL0 : L = 0
  · subst hL0; simp [C, D, S]
  have hLpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
  have hf_cont : Continuous f :=
    continuous_exp.comp (continuous_const.mul ((continuous_id.add continuous_const).pow 2))
  -- Define survival function G(x) = ∫_x^L f(t) dt on [0, L]
  let G : ℝ → ℝ := fun x => ∫ t in x..L, f t
  have hG_deriv : ∀ x, HasDerivAt G (-f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_left (hf_cont.intervalIntegrable x L)
      (hf_cont.stronglyMeasurableAtFilter _ _) hf_cont.continuousAt
  have hG_cont : Continuous G := continuous_iff_continuousAt.mpr fun x => (hG_deriv x).continuousAt
  have hGL : G L = 0 := intervalIntegral.integral_same
  have hG_pos : ∀ x ∈ Ico 0 L, 0 < G x := fun x hx =>
    intervalIntegral.integral_pos hx.2 hf_cont.continuousOn (fun t _ => (exp_pos _).le)
      ⟨x, ⟨le_rfl, hx.2.le⟩, exp_pos _⟩
  -- Step 1: Hazard rate f(x) / G(x) is increasing on [0, L), so G(0) G(x + y) ≤ G(x) G(y)!
  have hfG_mono : ∀ x y, 0 ≤ x → x ≤ y → y < L → f x * G y ≤ f y * G x := by
    intro x y _ hxy hyL
    have h1 : f x * G y = ∫ t in (0 : ℝ)..(L - y), f x * f (y + t) := by
      simp only [G]
      rw [← intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_add_left (fun s => f x * f s) y (a := 0) (b := L - y)
      simpa using this.symm
    have h2 : f y * G x = ∫ t in (0 : ℝ)..(L - x), f y * f (x + t) := by
      simp only [G]
      rw [← intervalIntegral.integral_const_mul]
      have := intervalIntegral.integral_comp_add_left (fun s => f y * f s) x (a := 0) (b := L - x)
      simpa using this.symm
    rw [h1, h2]
    have h_le1 : ∫ t in (0 : ℝ)..(L - y), f x * f (y + t) ≤ ∫ t in (0 : ℝ)..(L - y), f y * f (x + t) := by
      apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hyL.le)
        ((by fun_prop : Continuous fun t => f x * f (y + t)).intervalIntegrable 0 (L - y))
        ((by fun_prop : Continuous fun t => f y * f (x + t)).intervalIntegrable 0 (L - y))
      intro t ht
      simp only [f]
      rw [← exp_add, ← exp_add]
      apply exp_le_exp.mpr
      have : -c * (y + d) ^ 2 + -c * (x + t + d) ^ 2 - (-c * (x + d) ^ 2 + -c * (y + t + d) ^ 2) =
          2 * c * (y - x) * t := by ring
      have hnn : 0 ≤ 2 * c * (y - x) * t :=
        mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc) (sub_nonneg.mpr hxy)) ht.1
      linarith
    have h_le2 : ∫ t in (0 : ℝ)..(L - y), f y * f (x + t) ≤ ∫ t in (0 : ℝ)..(L - x), f y * f (x + t) := by
      have hsplit := intervalIntegral.integral_add_adjacent_intervals
        ((by fun_prop : Continuous fun t => f y * f (x + t)).intervalIntegrable (μ := volume) 0 (L - y))
        ((by fun_prop : Continuous fun t => f y * f (x + t)).intervalIntegrable (μ := volume) (L - y) (L - x))
      have hnn : 0 ≤ ∫ t in (L - y)..(L - x), f y * f (x + t) :=
        intervalIntegral.integral_nonneg (by linarith) fun t _ => mul_nonneg (exp_pos _).le (exp_pos _).le
      linarith
    exact le_trans h_le1 h_le2
  have hG_logconc : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ L → G 0 * G (x + y) ≤ G x * G y := by
    intro x y hx hy hxy
    by_cases hxyL : x + y = L
    · rw [hxyL, hGL, mul_zero]
      exact mul_nonneg (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (exp_pos _).le)
        (intervalIntegral.integral_nonneg (by linarith) fun _ _ => (exp_pos _).le)
    have hxy_lt : x + y < L := lt_of_le_of_ne hxy hxyL
    -- Show t ↦ G t / G (t + y) is monotone on [0, x]
    let q : ℝ → ℝ := fun t => G t / G (t + y)
    have hmono : MonotoneOn q (Icc 0 x) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
      · intro t ht
        have hpos : 0 < G (t + y) := hG_pos (t + y) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        exact (hG_cont.continuousAt.div (hG_cont.continuousAt.comp (continuousAt_id.add continuousAt_const))
          hpos.ne').continuousWithinAt
      · intro t ht
        have htI := interior_subset ht
        have hpos : 0 < G (t + y) := hG_pos (t + y) ⟨by linarith [htI.1], by linarith [htI.2]⟩
        have hd1 := hG_deriv t
        have hd2 := (hG_deriv (t + y)).comp t ((hasDerivAt_id t).add_const y)
        exact (hd1.div hd2 hpos.ne').differentiableAt.differentiableWithinAt
      · intro t ht
        have htI := interior_subset ht
        have hpos : 0 < G (t + y) := hG_pos (t + y) ⟨by linarith [htI.1], by linarith [htI.2]⟩
        have hd1 := hG_deriv t
        have hd2 : HasDerivAt (fun s => G (s + y)) (-f (t + y)) t := by
          simpa [Function.comp_def, mul_one] using (hG_deriv (t + y)).comp t ((hasDerivAt_id t).add_const y)
        have hd : HasDerivAt q ((-f t * G (t + y) - G t * (-f (t + y))) / G (t + y) ^ 2) t :=
          hd1.div hd2 hpos.ne'
        rw [hd.deriv]
        apply div_nonneg _ (sq_nonneg _)
        have h1 := hfG_mono t (t + y) htI.1 (by linarith) (by linarith [htI.2])
        linarith
    have hle := hmono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
    simp only [q, zero_add] at hle
    have hpos1 : 0 < G y := hG_pos y ⟨hy, by linarith⟩
    have hpos2 : 0 < G (x + y) := hG_pos (x + y) ⟨by linarith, hxy_lt⟩
    rwa [div_le_div_iff₀ hpos1 hpos2] at hle
  -- Step 2: Integration by parts identities for G
  have hIBP_D : D = ∫ t in (0 : ℝ)..L, G t * sinh t := by
    have hF : ∀ t, HasDerivAt (fun t => G t * (cosh t - 1))
        (-f t * (cosh t - 1) + G t * sinh t) t := fun t => by
      exact ((hG_deriv t).mul ((hasDerivAt_cosh t).sub_const 1)).congr_deriv (by ring)
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      ((by fun_prop : Continuous fun t => -f t * (cosh t - 1) + G t * sinh t).intervalIntegrable 0 L)
    simp only [hGL, zero_mul, cosh_zero, sub_self, mul_zero, sub_zero] at h_eq
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t => -f t * (cosh t - 1)).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun t => G t * sinh t).intervalIntegrable 0 L)] at h_eq
    have hneg : ∫ t in (0 : ℝ)..L, -f t * (cosh t - 1) = -D := by
      simp only [D, neg_mul, intervalIntegral.integral_neg]
    linarith
  have hIBP_S : S = ∫ t in (0 : ℝ)..L, G t * cosh t := by
    have hF : ∀ t, HasDerivAt (fun t => G t * sinh t)
        (-f t * sinh t + G t * cosh t) t := fun t => by
      exact ((hG_deriv t).mul (hasDerivAt_sinh t)).congr_deriv (by ring)
    have h_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hF t)
      ((by fun_prop : Continuous fun t => -f t * sinh t + G t * cosh t).intervalIntegrable 0 L)
    simp only [hGL, zero_mul, sinh_zero, mul_zero, sub_zero] at h_eq
    rw [intervalIntegral.integral_add
      ((by fun_prop : Continuous fun t => -f t * sinh t).intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun t => G t * cosh t).intervalIntegrable 0 L)] at h_eq
    have hneg : ∫ t in (0 : ℝ)..L, -f t * sinh t = -S := by
      simp only [S, neg_mul, intervalIntegral.integral_neg]
    linarith
  -- Step 3: Integrate G(0) G(x + y) e^{x - y} ≤ G(x) G(y) e^{x - y} over x ∈ [0, L], y ∈ [0, L - x]!
  have h_double : G 0 * D ≤ (S + D) * (S - D) := by
    have h_Ge : ∫ x in (0 : ℝ)..L, G x * exp x = S + D := by
      rw [hIBP_S, hIBP_D, ← intervalIntegral.integral_add
        ((by fun_prop : Continuous fun t => G t * cosh t).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun t => G t * sinh t).intervalIntegrable 0 L)]
      congr 1; ext t; rw [cosh_eq, sinh_eq]; ring
    have h_Gne : ∫ y in (0 : ℝ)..L, G y * exp (-y) = S - D := by
      rw [hIBP_S, hIBP_D, ← intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun t => G t * cosh t).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun t => G t * sinh t).intervalIntegrable 0 L)]
      congr 1; ext t; rw [cosh_eq, sinh_eq]; ring
    rw [← h_Ge, ← h_Gne]
    -- Outer integral: for each x ∈ [0, L], G(0) * ∫_0^{L-x} G(x+y) e^{x-y} dy ≤ G(x) e^x * ∫_0^L G(y) e^{-y} dy
    have h_inner : ∀ x ∈ Icc 0 L,
        G 0 * (∫ y in (0 : ℝ)..(L - x), G (x + y) * exp (x - y)) ≤
        (G x * exp x) * (∫ y in (0 : ℝ)..L, G y * exp (-y)) := by
      intro x hx
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
      have h1 : ∫ y in (0 : ℝ)..(L - x), G 0 * (G (x + y) * exp (x - y)) ≤
          ∫ y in (0 : ℝ)..(L - x), (G x * exp x) * (G y * exp (-y)) := by
        apply intervalIntegral.integral_mono_on (sub_nonneg.mpr hx.2)
          ((by fun_prop : Continuous fun y => G 0 * (G (x + y) * exp (x - y))).intervalIntegrable 0 (L - x))
          ((by fun_prop : Continuous fun y => (G x * exp x) * (G y * exp (-y))).intervalIntegrable 0 (L - x))
        intro y hy
        have hle := hG_logconc x y hx.1 hy.1 (by linarith [hy.2])
        have hexp : exp (x - y) = exp x * exp (-y) := by
          rw [sub_eq_add_neg, exp_add]
        rw [hexp]
        have hpos : 0 ≤ exp x * exp (-y) := by positivity
        nlinarith [mul_le_mul_of_nonneg_right hle hpos]
      have h2 : ∫ y in (0 : ℝ)..(L - x), (G x * exp x) * (G y * exp (-y)) ≤
          ∫ y in (0 : ℝ)..L, (G x * exp x) * (G y * exp (-y)) := by
        have hsplit := intervalIntegral.integral_add_adjacent_intervals
          ((by fun_prop : Continuous fun y => (G x * exp x) * (G y * exp (-y))).intervalIntegrable (μ := volume) 0 (L - x))
          ((by fun_prop : Continuous fun y => (G x * exp x) * (G y * exp (-y))).intervalIntegrable (μ := volume) (L - x) L)
        have hnn : 0 ≤ ∫ y in (L - x)..L, (G x * exp x) * (G y * exp (-y)) :=
          intervalIntegral.integral_nonneg (by linarith [hx.1]) fun y hy => by
            have hGx : 0 ≤ G x := intervalIntegral.integral_nonneg hx.2 fun _ _ => (exp_pos _).le
            have hGy : 0 ≤ G y := intervalIntegral.integral_nonneg hy.2 fun _ _ => (exp_pos _).le
            positivity
        linarith
      exact le_trans h1 h2
    -- Integrate h_inner over x ∈ [0, L], and identify LHS = G(0) * D via Fubini / IBP!
    have h_lhs : ∫ x in (0 : ℝ)..L, (∫ y in (0 : ℝ)..(L - x), G (x + y) * exp (x - y)) =
        ∫ t in (0 : ℝ)..L, G t * sinh t := by
      -- Prove equality of the two functions of L by differentiating in L!
      -- Wait: G depends on L! Instead, substitute t = x + y in the inner integral:
      -- ∫_0^{L-x} G(x+y) e^{x-y} dy = e^{2x} ∫_x^L G(t) e^{-t} dt!
      have h_sub : ∀ x, ∫ y in (0 : ℝ)..(L - x), G (x + y) * exp (x - y) =
          exp (2 * x) * ∫ t in x..L, G t * exp (-t) := fun x => by
        rw [← intervalIntegral.integral_const_mul]
        have hcomp := intervalIntegral.integral_comp_add_left
          (fun t => exp (2 * x) * (G t * exp (-t))) x (a := 0) (b := L - x)
        rw [add_zero, add_sub_cancel] at hcomp
        rw [← hcomp]
        congr 1; ext y
        rw [← mul_assoc, mul_comm (exp (2 * x)), mul_assoc, ← exp_add]
        congr 2; ring
      simp_rw [h_sub]
      -- Now integrate by parts! Let H(x) = ∫_x^L G(t) e^{-t} dt, H'(x) = -G(x) e^{-x}, H(L) = 0!
      let H : ℝ → ℝ := fun x => ∫ t in x..L, G t * exp (-t)
      have hH_deriv : ∀ x, HasDerivAt H (-(G x * exp (-x))) x := fun x =>
        intervalIntegral.integral_hasDerivAt_left
          ((hG_cont.mul (continuous_exp.comp continuous_neg)).intervalIntegrable x L)
          ((hG_cont.mul (continuous_exp.comp continuous_neg)).stronglyMeasurableAtFilter _ _)
          (hG_cont.mul (continuous_exp.comp continuous_neg)).continuousAt
      have hH_cont : Continuous H := continuous_iff_continuousAt.mpr fun x => (hH_deriv x).continuousAt
      have hF : ∀ x, HasDerivAt (fun x => (exp (2 * x) - 1) / 2 * H x)
          (exp (2 * x) * H x - (exp (2 * x) - 1) / 2 * (G x * exp (-x))) x := fun x => by
        have hd1 : HasDerivAt (fun x => (exp (2 * x) - 1) / 2) (exp (2 * x)) x := by
          have := ((hasDerivAt_exp (2 * x)).comp x ((hasDerivAt_id x).const_mul 2)).sub_const 1
          exact (this.div_const 2).congr_deriv (by ring)
        exact (hd1.mul (hH_deriv x)).congr_deriv (by ring)
      have h_ibp := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hF x)
        ((by fun_prop : Continuous fun x => exp (2 * x) * H x -
          (exp (2 * x) - 1) / 2 * (G x * exp (-x))).intervalIntegrable 0 L)
      have hHL : H L = 0 := intervalIntegral.integral_same
      simp only [hHL, mul_zero, zero_mul, exp_zero, sub_self, zero_div, sub_zero] at h_ibp
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun x => exp (2 * x) * H x).intervalIntegrable 0 L)
        ((by fun_prop : Continuous fun x => (exp (2 * x) - 1) / 2 * (G x * exp (-x))).intervalIntegrable 0 L)] at h_ibp
      have h_eq2 : ∫ x in (0 : ℝ)..L, (exp (2 * x) - 1) / 2 * (G x * exp (-x)) =
          ∫ t in (0 : ℝ)..L, G t * sinh t := by
        congr 1; ext t
        rw [sinh_eq]
        have hmul_e : exp (2 * t) * exp (-t) = exp t := by rw [← exp_add]; ring_nf
        linear_combination G t / 2 * hmul_e
      linarith
    -- Integrate h_inner over x ∈ [0, L]
    have h_int_ineq :
        ∫ x in (0 : ℝ)..L, G 0 * (∫ y in (0 : ℝ)..(L - x), G (x + y) * exp (x - y)) ≤
        ∫ x in (0 : ℝ)..L, (G x * exp x) * (∫ y in (0 : ℝ)..L, G y * exp (-y)) := by
      have h_cont_lhs : Continuous (fun x => G 0 * ∫ y in (0 : ℝ)..(L - x), G (x + y) * exp (x - y)) := by
        have h_eq : (fun x => G 0 * ∫ y in (0 : ℝ)..(L - x), G (x + y) * exp (x - y)) =
            fun x => G 0 * (exp (2 * x) * ∫ t in x..L, G t * exp (-t)) := by
          ext x; congr 1
          rw [← intervalIntegral.integral_const_mul]
          have hcomp := intervalIntegral.integral_comp_add_left
            (fun t => exp (2 * x) * (G t * exp (-t))) x (a := 0) (b := L - x)
          rw [add_zero, add_sub_cancel] at hcomp
          rw [← hcomp]
          congr 1; ext y
          rw [← mul_assoc, mul_comm (exp (2 * x)), mul_assoc, ← exp_add]
          congr 2; ring
        rw [h_eq]
        have hH_c : Continuous (fun x => ∫ t in x..L, G t * exp (-t)) :=
          continuous_iff_continuousAt.mpr fun x =>
            (intervalIntegral.integral_hasDerivAt_left
              ((hG_cont.mul (continuous_exp.comp continuous_neg)).intervalIntegrable x L)
              ((hG_cont.mul (continuous_exp.comp continuous_neg)).stronglyMeasurableAtFilter _ _)
              (hG_cont.mul (continuous_exp.comp continuous_neg)).continuousAt).continuousAt
        exact continuous_const.mul ((continuous_exp.comp (continuous_const.mul continuous_id)).mul hH_c)
      exact intervalIntegral.integral_mono_on hL (h_cont_lhs.intervalIntegrable 0 L)
        (((hG_cont.mul continuous_exp).mul_const _).intervalIntegrable 0 L) h_inner
    rw [intervalIntegral.integral_const_mul, h_lhs, ← hIBP_D, intervalIntegral.integral_mul_const] at h_int_ineq
    exact h_int_ineq
  have hCD : C = G 0 + D := by
    simp only [C, D, G]
    rw [← intervalIntegral.integral_add (hf_cont.intervalIntegrable 0 L)
      ((by fun_prop : Continuous fun t => f t * (cosh t - 1)).intervalIntegrable 0 L)]
    congr 1; ext t; ring
  rw [hCD]
  nlinarith only [h_double]

/-! ### Section 5: Main log-concave Gaussian inequality `C * (C - A) ≤ (2 S)^2` -/

private lemma gaussian_cosh_sinh_ineq {c d u v : ℝ} (hc : 0 ≤ c) (hu : u < 0) (hv : 0 < v)
    (h_bal : ∫ y in u..v, exp (-c * (y + d) ^ 2) * sinh y = 0) :
    let f : ℝ → ℝ := fun y => exp (-c * (y + d) ^ 2)
    let A := ∫ y in u..v, f y
    let C := ∫ y in u..v, f y * cosh y
    let S2 := ∫ y in u..v, f y * |sinh y|
    C * (C - A) ≤ S2 ^ 2 := by
  intro f A C S2
  have hf_cont : Continuous f :=
    continuous_exp.comp (continuous_const.mul ((continuous_id.add continuous_const).pow 2))
  have huv : u ≤ v := by linarith
  -- Define g(t) = ∫_t^v f(y) sinh(y - t) dy + ∫_u^t f(y) sinh(t - y) dy
  let Cp_f : ℝ → ℝ := fun t => ∫ y in t..v, f y * cosh (y - t)
  let Cm_f : ℝ → ℝ := fun t => ∫ y in u..t, f y * cosh (t - y)
  let Sp_f : ℝ → ℝ := fun t => ∫ y in t..v, f y * sinh (y - t)
  let Sm_f : ℝ → ℝ := fun t => ∫ y in u..t, f y * sinh (t - y)
  let g : ℝ → ℝ := fun t => Sp_f t + Sm_f t
  -- Exact trigonometric identities using ∫ f sinh = 0!
  have hC_sum : ∀ t, Cp_f t + Cm_f t = C * cosh t := fun t => by
    have h1 : ∀ y, f y * cosh (t - y) = f y * cosh (y - t) := fun y => by
      rw [← cosh_neg (y - t), neg_sub]
    simp only [Cp_f, Cm_f]
    simp_rw [h1]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun y => f y * cosh (y - t)).intervalIntegrable (μ := volume) u t)
      ((by fun_prop : Continuous fun y => f y * cosh (y - t)).intervalIntegrable (μ := volume) t v)
    rw [add_comm, hadd]
    have hpt : ∀ y, f y * cosh (y - t) =
        cosh t * (f y * cosh y) - sinh t * (f y * sinh y) := fun y => by
      rw [cosh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => cosh t * (f y * cosh y)).intervalIntegrable u v)
      ((by fun_prop : Continuous fun y => sinh t * (f y * sinh y)).intervalIntegrable u v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [C, f] at h_bal ⊢
    rw [h_bal]; ring
  have hS_diff : ∀ t, Sp_f t - Sm_f t = -C * sinh t := fun t => by
    have h1 : ∀ y, f y * sinh (t - y) = -(f y * sinh (y - t)) := fun y => by
      rw [show t - y = -(y - t) by ring, sinh_neg]; ring
    simp only [Sp_f, Sm_f]
    simp_rw [h1]
    rw [intervalIntegral.integral_neg, sub_neg_eq_add]
    have hadd := intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun y => f y * sinh (y - t)).intervalIntegrable (μ := volume) u t)
      ((by fun_prop : Continuous fun y => f y * sinh (y - t)).intervalIntegrable (μ := volume) t v)
    rw [add_comm, hadd]
    have hpt : ∀ y, f y * sinh (y - t) =
        cosh t * (f y * sinh y) - sinh t * (f y * cosh y) := fun y => by
      rw [sinh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => cosh t * (f y * sinh y)).intervalIntegrable u v)
      ((by fun_prop : Continuous fun y => sinh t * (f y * cosh y)).intervalIntegrable u v),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    simp only [C, f] at h_bal ⊢
    rw [h_bal]; ring
  -- Express g, g', g'' cleanly using integrals without parameter inside integrand!
  let I_ch : ℝ → ℝ := fun t => ∫ y in u..t, f y * cosh y
  let I_sh : ℝ → ℝ := fun t => ∫ y in u..t, f y * sinh y
  have hIch_d : ∀ t, HasDerivAt I_ch (f t * cosh t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((hf_cont.mul continuous_cosh).intervalIntegrable u t)
      ((hf_cont.mul continuous_cosh).stronglyMeasurableAtFilter _ _)
      (hf_cont.mul continuous_cosh).continuousAt
  have hIsh_d : ∀ t, HasDerivAt I_sh (f t * sinh t) t := fun t =>
    intervalIntegral.integral_hasDerivAt_right ((hf_cont.mul continuous_sinh).intervalIntegrable u t)
      ((hf_cont.mul continuous_sinh).stronglyMeasurableAtFilter _ _)
      (hf_cont.mul continuous_sinh).continuousAt
  have hSm_eq : ∀ t, Sm_f t = sinh t * I_ch t - cosh t * I_sh t := fun t => by
    simp only [Sm_f, I_ch, I_sh]
    have hpt : ∀ y, f y * sinh (t - y) =
        sinh t * (f y * cosh y) - cosh t * (f y * sinh y) := fun y => by
      rw [sinh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => sinh t * (f y * cosh y)).intervalIntegrable u t)
      ((by fun_prop : Continuous fun y => cosh t * (f y * sinh y)).intervalIntegrable u t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hCm_eq : ∀ t, Cm_f t = cosh t * I_ch t - sinh t * I_sh t := fun t => by
    simp only [Cm_f, I_ch, I_sh]
    have hpt : ∀ y, f y * cosh (t - y) =
        cosh t * (f y * cosh y) - sinh t * (f y * sinh y) := fun y => by
      rw [cosh_sub]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub
      ((by fun_prop : Continuous fun y => cosh t * (f y * cosh y)).intervalIntegrable u t)
      ((by fun_prop : Continuous fun y => sinh t * (f y * sinh y)).intervalIntegrable u t),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hg_eq : ∀ t, g t = 2 * Sm_f t - C * sinh t := fun t => by
    have := hS_diff t; simp only [g]; linarith
  have hgp_eq : ∀ t, Cm_f t - Cp_f t = 2 * Cm_f t - C * cosh t := fun t => by
    have := hC_sum t; linarith
  have hSm_d : ∀ t, HasDerivAt Sm_f (Cm_f t) t := fun t => by
    rw [show Sm_f = fun s => sinh s * I_ch s - cosh s * I_sh s from funext hSm_eq]
    refine (((hasDerivAt_sinh t).mul (hIch_d t)).sub ((hasDerivAt_cosh t).mul (hIsh_d t))).congr_deriv ?_
    rw [hCm_eq t]; ring
  have hCm_d : ∀ t, HasDerivAt Cm_f (Sm_f t + f t) t := fun t => by
    rw [show Cm_f = fun s => cosh s * I_ch s - sinh s * I_sh s from funext hCm_eq]
    refine (((hasDerivAt_cosh t).mul (hIch_d t)).sub ((hasDerivAt_sinh t).mul (hIsh_d t))).congr_deriv ?_
    rw [hSm_eq t]
    have := cosh_sq_sub_sinh_sq t
    linear_combination f t * this
  have hg_d : ∀ t, HasDerivAt g (Cm_f t - Cp_f t) t := fun t => by
    rw [show g = fun s => 2 * Sm_f s - C * sinh s from funext hg_eq]
    refine (((hSm_d t).const_mul 2).sub ((hasDerivAt_sinh t).const_mul C)).congr_deriv ?_
    rw [hgp_eq t]
  have hgp_d : ∀ t, HasDerivAt (fun s => Cm_f s - Cp_f s) (g t + 2 * f t) t := fun t => by
    rw [show (fun s => Cm_f s - Cp_f s) = fun s => 2 * Cm_f s - C * cosh s from funext hgp_eq]
    refine (((hCm_d t).const_mul 2).sub ((hasDerivAt_cosh t).const_mul C)).congr_deriv ?_
    rw [hg_eq t]; ring
  -- Find m ∈ [u, v] where Cm_f m = Cp_f m (i.e. g'(m) = 0) by IVT!
  have hgp_cont : Continuous (fun s => Cm_f s - Cp_f s) :=
    continuous_iff_continuousAt.mpr fun s => (hgp_d s).continuousAt
  have hgp_u : Cm_f u - Cp_f u ≤ 0 := by
    have h1 : Cm_f u = 0 := intervalIntegral.integral_same
    have h2 : 0 ≤ Cp_f u := intervalIntegral.integral_nonneg huv fun y _ =>
      mul_nonneg (exp_pos _).le (cosh_pos _).le
    linarith
  have hgp_v : 0 ≤ Cm_f v - Cp_f v := by
    have h1 : Cp_f v = 0 := intervalIntegral.integral_same
    have h2 : 0 ≤ Cm_f v := intervalIntegral.integral_nonneg huv fun y _ =>
      mul_nonneg (exp_pos _).le (cosh_pos _).le
    linarith
  obtain ⟨m, ⟨hum, hmv⟩, hm_eq⟩ := intermediate_value_Icc huv hgp_cont.continuousOn ⟨hgp_u, hgp_v⟩
  -- Step A: At t = m, C^2 - A * cosh(m) * C ≤ g(m)^2 via one_sided_CD_le_S_sq!
  have hStepA : C ^ 2 - A * cosh m * C ≤ g m ^ 2 := by
    -- Positive side [0, v - m]: y ↦ f(m + y) = exp(-c (y + (m + d))^2)
    have hpos_side := one_sided_CD_le_S_sq (d := m + d) hc (sub_nonneg.mpr hmv)
    have hneg_side := one_sided_CD_le_S_sq (d := -(m + d)) hc (sub_nonneg.mpr hum)
    -- Rewrite integrals on [0, v - m] and [0, m - u]
    have hCp_m : ∫ x in (0 : ℝ)..(v - m), exp (-c * (x + (m + d)) ^ 2) * cosh x = Cp_f m := by
      have := intervalIntegral.integral_comp_add_left (fun y => f y * cosh (y - m)) m (a := 0) (b := v - m)
      rw [add_zero, add_sub_cancel] at this
      dsimp only [Cp_f]
      rw [← this]; congr 1; ext x; simp only [f]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hSp_m : ∫ x in (0 : ℝ)..(v - m), exp (-c * (x + (m + d)) ^ 2) * sinh x = Sp_f m := by
      have := intervalIntegral.integral_comp_add_left (fun y => f y * sinh (y - m)) m (a := 0) (b := v - m)
      rw [add_zero, add_sub_cancel] at this
      dsimp only [Sp_f]
      rw [← this]; congr 1; ext x; simp only [f]
      congr 1
      · congr 1; ring
      · congr 1; ring
    have hDp_m : ∫ x in (0 : ℝ)..(v - m), exp (-c * (x + (m + d)) ^ 2) * (cosh x - 1) =
        Cp_f m - ∫ y in m..v, f y := by
      have := intervalIntegral.integral_comp_add_left (fun y => f y * (cosh (y - m) - 1)) m (a := 0) (b := v - m)
      rw [add_zero, add_sub_cancel] at this
      have h1 : ∫ x in (0 : ℝ)..(v - m), exp (-c * (x + (m + d)) ^ 2) * (cosh x - 1) =
          ∫ y in m..v, f y * (cosh (y - m) - 1) := by
        rw [← this]; congr 1; ext x; simp only [f]
        congr 1
        · congr 1; ring
        · congr 2; ring
      rw [h1]
      have hpt : ∀ y, f y * (cosh (y - m) - 1) = f y * cosh (y - m) - f y := fun y => by ring
      simp_rw [hpt]
      dsimp only [Cp_f]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => f y * cosh (y - m)).intervalIntegrable m v)
        (hf_cont.intervalIntegrable m v)]
    have hCm_m : ∫ x in (0 : ℝ)..(m - u), exp (-c * (x + -(m + d)) ^ 2) * cosh x = Cm_f m := by
      have := intervalIntegral.integral_comp_sub_left (fun y => f y * cosh (m - y)) m (a := 0) (b := m - u)
      have hsq : ∀ x, (x + -(m + d)) ^ 2 = (m - x + d) ^ 2 := fun x => by ring
      simp_rw [hsq]
      simpa only [f, sub_zero, sub_sub_cancel, sub_sub_cancel_left] using this
    have hSm_m : ∫ x in (0 : ℝ)..(m - u), exp (-c * (x + -(m + d)) ^ 2) * sinh x = Sm_f m := by
      have := intervalIntegral.integral_comp_sub_left (fun y => f y * sinh (m - y)) m (a := 0) (b := m - u)
      have hsq : ∀ x, (x + -(m + d)) ^ 2 = (m - x + d) ^ 2 := fun x => by ring
      simp_rw [hsq]
      simpa only [f, sub_zero, sub_sub_cancel, sub_sub_cancel_left] using this
    have hDm_m : ∫ x in (0 : ℝ)..(m - u), exp (-c * (x + -(m + d)) ^ 2) * (cosh x - 1) =
        Cm_f m - ∫ y in u..m, f y := by
      have := intervalIntegral.integral_comp_sub_left (fun y => f y * (cosh (m - y) - 1)) m (a := 0) (b := m - u)
      have hsq : ∀ x, (x + -(m + d)) ^ 2 = (m - x + d) ^ 2 := fun x => by ring
      simp_rw [hsq]
      have h1 : ∫ x in (0 : ℝ)..(m - u), exp (-c * (m - x + d) ^ 2) * (cosh x - 1) =
          ∫ y in u..m, f y * (cosh (m - y) - 1) := by
        simpa only [f, sub_zero, sub_sub_cancel, sub_sub_cancel_left] using this
      rw [h1]
      have hpt : ∀ y, f y * (cosh (m - y) - 1) = f y * cosh (m - y) - f y := fun y => by ring
      simp_rw [hpt]
      rw [intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => f y * cosh (m - y)).intervalIntegrable u m)
        (hf_cont.intervalIntegrable u m)]
    dsimp only at hpos_side hneg_side
    rw [hCp_m, hDp_m, hSp_m] at hpos_side
    rw [hCm_m, hDm_m, hSm_m] at hneg_side
    have hA_split : (∫ y in u..m, f y) + (∫ y in m..v, f y) = A :=
      intervalIntegral.integral_add_adjacent_intervals (hf_cont.intervalIntegrable u m) (hf_cont.intervalIntegrable m v)
    have hC_m := hC_sum m
    have hS_m := hS_diff m
    have hch2 : cosh m ^ 2 - sinh m ^ 2 = 1 := cosh_sq_sub_sinh_sq m
    have hCp_eq_Cm : Cp_f m = Cm_f m := by linarith
    have hCp_val : Cp_f m = C * cosh m / 2 := by linarith
    have hCm_val : Cm_f m = C * cosh m / 2 := by linarith
    have h_sum2 : 2 * (Sp_f m ^ 2 + Sm_f m ^ 2) = g m ^ 2 + (C * sinh m) ^ 2 := by
      simp only [g]
      linear_combination (Sp_f m - Sm_f m - C * sinh m) * hS_m
    have hadd : Cp_f m * (Cp_f m - ∫ y in m..v, f y) + Cm_f m * (Cm_f m - ∫ y in u..m, f y) ≤
        Sp_f m ^ 2 + Sm_f m ^ 2 := add_le_add hpos_side hneg_side
    rw [hCp_val, hCm_val] at hadd
    have hlhs : 2 * (C * cosh m / 2 * (C * cosh m / 2 - ∫ y in m..v, f y) +
        C * cosh m / 2 * (C * cosh m / 2 - ∫ y in u..m, f y)) =
        C ^ 2 * cosh m ^ 2 - A * cosh m * C := by
      linear_combination -(C * cosh m) * hA_split
    have hgoal_eq : C ^ 2 - A * cosh m * C -
        (C ^ 2 * cosh m ^ 2 - A * cosh m * C - (C * sinh m) ^ 2) = 0 := by
      linear_combination -C ^ 2 * hch2
    linarith only [hadd, hlhs, h_sum2, hgoal_eq]
  -- Step B: g(0)^2 - g(m)^2 ≥ A * C * (cosh m - 1) via universal_deriv2_bound!
  have hStepB : A * C * (cosh m - 1) ≤ g 0 ^ 2 - g m ^ 2 := by
    let φ : ℝ → ℝ := fun t => g t ^ 2
    have hφ_d : ∀ t, HasDerivAt φ (2 * g t * (Cm_f t - Cp_f t)) t := fun t => by
      exact ((hg_d t).pow 2).congr_deriv (by norm_num; try ring)
    have hφ'_d : ∀ t, HasDerivAt (fun s => 2 * g s * (Cm_f s - Cp_f s))
        (2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t) t := fun t => by
      exact (((hg_d t).const_mul 2).mul (hgp_d t)).congr_deriv (by ring)
    have hφ''_lb : ∀ t ∈ Icc u v, A * C * cosh t ≤
        2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t := by
      intro t ht
      have hub := universal_deriv2_bound (k := -2 * c * (t + d)) ht.1 ht.2 hf_cont.continuousOn
        (exp_pos _) (fun y _ => (exp_pos _).le) fun y _ => by
          simp only [f]
          rw [← exp_add]
          apply exp_le_exp.mpr
          have : -c * (t + d) ^ 2 + -2 * c * (t + d) * (y - t) - -c * (y + d) ^ 2 =
              c * (y - t) ^ 2 := by ring
          nlinarith [sq_nonneg (y - t)]
      have h1 : A * C * cosh t ≤ (C * cosh t) ^ 2 := by
        have hA_le_C : A ≤ C := intervalIntegral.integral_mono_on huv (hf_cont.intervalIntegrable u v)
          ((hf_cont.mul continuous_cosh).intervalIntegrable u v) fun y _ => by
            nlinarith [one_le_cosh y, exp_pos (-c * (y + d) ^ 2)]
        have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg huv fun y _ =>
          mul_nonneg (exp_pos _).le (cosh_pos _).le
        have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg huv fun y _ => (exp_pos _).le
        have hch1 : 1 ≤ cosh t := one_le_cosh t
        have hAC_le : A * C ≤ C * C := mul_le_mul_of_nonneg_right hA_le_C hC_nn
        have h1' : A * C * cosh t ≤ C * C * cosh t :=
          mul_le_mul_of_nonneg_right hAC_le (cosh_pos t).le
        have h2' : C * C * cosh t ≤ C * C * (cosh t * cosh t) := by
          have : cosh t ≤ cosh t * cosh t := by nlinarith [cosh_pos t]
          exact mul_le_mul_of_nonneg_left this (mul_nonneg hC_nn hC_nn)
        nlinarith
      dsimp only at hub
      change (Cp_f t + Cm_f t) ^ 2 ≤ 2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t at hub
      rw [hC_sum t] at hub
      exact le_trans h1 hub
    -- Compare ψ(t) = φ(t) - A * C * (t * sinh t - 2 * cosh t) ? Even simpler:
    -- Let ψ(t) = φ(t) - A * C * (t * sinh t - cosh t) if m ≥ 0, wait:
    -- Let ρ(t) = A * C * (t * sinh t - cosh t) has ρ'(t) = A * C * t * cosh t, ρ''(t) = A * C * (cosh t + t * sinh t) (too big!).
    -- Instead, compare φ'(t) with A * C * (sinh t - sinh m)!
    -- Look: (sinh t - sinh m)' = cosh t!!
    -- So on [0, m] (if m ≥ 0): φ'(t) - A * C * (sinh t - sinh m) is INCREASING and 0 at m, so ≤ 0 on [0, m]!
    -- Wait: ∫_0^m (sinh m - sinh t) dt = m * sinh m - (cosh m - 1) ≥ cosh m - 1!!
    have h_msh : cosh m - 1 ≤ m * sinh m - (cosh m - 1) := by
      -- Prove 2 (cosh x - 1) ≤ x sinh x for ALL x ∈ ℝ!
      suffices h_all : ∀ x : ℝ, 0 ≤ x → 2 * (cosh x - 1) ≤ x * sinh x by
        by_cases hm0 : 0 ≤ m
        · linarith [h_all m hm0]
        · have := h_all (-m) (by linarith)
          rw [cosh_neg, sinh_neg] at this; linarith
      intro x hx
      let w : ℝ → ℝ := fun s => s * sinh s - 2 * (cosh s - 1)
      have hw0 : w 0 = 0 := by simp [w]
      have hw_d : ∀ s, HasDerivAt w (s * cosh s - sinh s) s := fun s =>
        (((hasDerivAt_id s).mul (hasDerivAt_sinh s)).sub
          (((hasDerivAt_cosh s).sub_const 1).const_mul 2)).congr_deriv (by dsimp only [id_eq]; ring)
      have hw'_d : ∀ s, HasDerivAt (fun s => s * cosh s - sinh s) (s * sinh s) s := fun s =>
        (((hasDerivAt_id s).mul (hasDerivAt_cosh s)).sub (hasDerivAt_sinh s)).congr_deriv
          (by dsimp only [id_eq]; ring)
      have hw'_nn : ∀ s, 0 ≤ s → 0 ≤ s * cosh s - sinh s := fun s hs => by
        have hmono : MonotoneOn (fun r => r * cosh r - sinh r) (Icc 0 s) := by
          apply monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
          · exact (continuous_id.mul continuous_cosh |>.sub continuous_sinh).continuousOn
          · exact fun r _ => (hw'_d r).differentiableAt.differentiableWithinAt
          · intro r hr; rw [(hw'_d r).deriv]
            have hr0 : 0 ≤ r := (interior_subset hr).1
            exact mul_nonneg hr0 (sinh_nonneg_iff.mpr hr0)
        have := hmono ⟨le_rfl, hs⟩ ⟨hs, le_rfl⟩ hs
        simpa using this
      have hw_mono : MonotoneOn w (Icc 0 x) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 x)
        · exact ((continuous_id.mul continuous_sinh).sub
            (continuous_const.mul (continuous_cosh.sub continuous_const))).continuousOn
        · exact fun s _ => (hw_d s).differentiableAt.differentiableWithinAt
        · intro s hs; rw [(hw_d s).deriv]; exact hw'_nn s (interior_subset hs).1
      have := hw_mono ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
      linarith [hw0]
    by_cases hm0 : 0 ≤ m
    · -- Case 0 ≤ m: φ'(t) - A*C*(sinh t - sinh m) is monotone on [0, m] and = 0 at m, so ≤ 0 on [0, m]
      let ψ : ℝ → ℝ := fun t => 2 * g t * (Cm_f t - Cp_f t) - A * C * (sinh t - sinh m)
      have hψm : ψ m = 0 := by simp [ψ, hm_eq]
      have hψ_mono : MonotoneOn ψ (Icc 0 m) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc 0 m)
        · exact fun t _ => ((hφ'_d t).sub (((hasDerivAt_sinh t).sub_const _).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ'_d t).sub (((hasDerivAt_sinh t).sub_const _).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ψ
              (2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t - A * C * cosh t) t :=
            ((hφ'_d t).sub (((hasDerivAt_sinh t).sub_const (sinh m)).const_mul (A * C))).congr_deriv (by ring)
          rw [hd.deriv]
          linarith [hφ''_lb t ⟨by linarith [htI.1], by linarith [htI.2]⟩]
      -- So φ(t) - A * C * (cosh t - t * sinh m) is antitone on [0, m]!
      let ξ : ℝ → ℝ := fun t => φ t - A * C * (cosh t - t * sinh m)
      have hξ_anti : AntitoneOn ξ (Icc 0 m) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 m)
        · exact fun t _ => ((hφ_d t).sub (((hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (sinh m))).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ_d t).sub (((hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (sinh m))).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ξ (ψ t) t := by
            refine ((hφ_d t).sub (((hasDerivAt_cosh t).sub
              ((hasDerivAt_id t).mul_const (sinh m))).const_mul (A * C))).congr_deriv ?_
            simp only [ψ]; ring
          rw [hd.deriv]
          have := hψ_mono htI ⟨hm0, le_rfl⟩ htI.2
          linarith [hψm]
      have hle := hξ_anti ⟨le_rfl, hm0⟩ ⟨hm0, le_rfl⟩ hm0
      simp only [ξ, φ, cosh_zero, zero_mul, sub_zero] at hle
      have hAC : 0 ≤ A * C := mul_nonneg
        (intervalIntegral.integral_nonneg huv fun _ _ => (exp_pos _).le)
        (intervalIntegral.integral_nonneg huv fun _ _ => mul_nonneg (exp_pos _).le (cosh_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_left h_msh hAC]
    · -- Case m < 0: symmetric on [m, 0]!
      push_neg at hm0
      let ψ : ℝ → ℝ := fun t => 2 * g t * (Cm_f t - Cp_f t) - A * C * (sinh t - sinh m)
      have hψm : ψ m = 0 := by simp [ψ, hm_eq]
      have hψ_mono : MonotoneOn ψ (Icc m 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc m 0)
        · exact fun t _ => ((hφ'_d t).sub (((hasDerivAt_sinh t).sub_const _).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ'_d t).sub (((hasDerivAt_sinh t).sub_const _).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ψ
              (2 * (Cm_f t - Cp_f t) ^ 2 + 2 * g t ^ 2 + 4 * f t * g t - A * C * cosh t) t :=
            ((hφ'_d t).sub (((hasDerivAt_sinh t).sub_const (sinh m)).const_mul (A * C))).congr_deriv (by ring)
          rw [hd.deriv]
          linarith [hφ''_lb t ⟨by linarith [htI.1], by linarith [htI.2]⟩]
      let ξ : ℝ → ℝ := fun t => φ t - A * C * (cosh t - t * sinh m)
      have hξ_mono : MonotoneOn ξ (Icc m 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc m 0)
        · exact fun t _ => ((hφ_d t).sub (((hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (sinh m))).const_mul (A * C))).continuousAt.continuousWithinAt
        · exact fun t _ => ((hφ_d t).sub (((hasDerivAt_cosh t).sub
            ((hasDerivAt_id t).mul_const (sinh m))).const_mul (A * C))).differentiableAt.differentiableWithinAt
        · intro t ht
          have htI := interior_subset ht
          have hd : HasDerivAt ξ (ψ t) t := by
            refine ((hφ_d t).sub (((hasDerivAt_cosh t).sub
              ((hasDerivAt_id t).mul_const (sinh m))).const_mul (A * C))).congr_deriv ?_
            simp only [ψ]; ring
          rw [hd.deriv]
          have := hψ_mono ⟨le_rfl, hm0.le⟩ htI htI.1
          linarith [hψm]
      have hle := hξ_mono ⟨le_rfl, hm0.le⟩ ⟨hm0.le, le_rfl⟩ hm0.le
      simp only [ξ, φ, cosh_zero, zero_mul, sub_zero] at hle
      have hAC : 0 ≤ A * C := mul_nonneg
        (intervalIntegral.integral_nonneg huv fun _ _ => (exp_pos _).le)
        (intervalIntegral.integral_nonneg huv fun _ _ => mul_nonneg (exp_pos _).le (cosh_pos _).le)
      nlinarith [mul_le_mul_of_nonneg_left h_msh hAC]
  -- Step C: Identify g 0 = S2!
  have hg0 : g 0 = S2 := by
    simp only [g, Sp_f, Sm_f, S2, sub_zero, zero_sub]
    have hsplit := (intervalIntegral.integral_add_adjacent_intervals
      ((by fun_prop : Continuous fun y => f y * |sinh y|).intervalIntegrable (μ := volume) u 0)
      ((by fun_prop : Continuous fun y => f y * |sinh y|).intervalIntegrable (μ := volume) 0 v)).symm
    rw [hsplit, add_comm]
    congr 1
    · apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [uIcc_of_le hu.le] at hy
      rw [sinh_neg, abs_of_nonpos (sinh_nonpos_iff.mpr hy.2)]
    · apply intervalIntegral.integral_congr
      intro y hy
      dsimp only
      rw [uIcc_of_le hv.le] at hy
      rw [abs_of_nonneg (sinh_nonneg_iff.mpr hy.1)]
  rw [← hg0]
  linarith [hStepA, hStepB]

/-! ### Section 6: Connect `truncGaussian`, `dTV`, `dH` to `gaussian_cosh_sinh_ineq` -/

private lemma truncGaussian_eq_exp_div (m a b x : ℝ) :
    OMA.S_mo_184460.truncGaussian m a b x =
      (Icc a b).indicator (fun y => exp (-(y - m) ^ 2 / 2)) x /
        ∫ y in Icc a b, exp (-(y - m) ^ 2 / 2) := by
  simp only [OMA.S_mo_184460.truncGaussian]
  have hfun : ProbabilityTheory.gaussianPDFReal m 1 =
      fun y => (sqrt (2 * Real.pi))⁻¹ * exp (-(y - m) ^ 2 / 2) := by
    ext y; simp [ProbabilityTheory.gaussianPDFReal]
  rw [hfun, integral_const_mul]
  have hc : 0 < (sqrt (2 * Real.pi))⁻¹ := by positivity
  by_cases hx : x ∈ Icc a b
  · simp only [indicator_of_mem hx]
    exact mul_div_mul_left _ _ hc.ne'
  · simp [indicator_of_notMem hx]

private lemma integral_Icc_eq_intervalIntegral {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ y in Icc a b, f y = ∫ y in a..b, f y := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo,
    ← MeasureTheory.integral_Icc_eq_integral_Ioo]

private lemma integral_indicator_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    ∫ x, (Icc a b).indicator f x = ∫ x in a..b, f x := by
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_intervalIntegral hab]

private lemma dTV_symm (p q : ℝ → ℝ) :
    OMA.S_mo_184460.dTV p q = OMA.S_mo_184460.dTV q p := by
  simp only [OMA.S_mo_184460.dTV]
  congr 1; congr 1; ext x; exact abs_sub_comm (p x) (q x)

private lemma dH_symm (p q : ℝ → ℝ) :
    OMA.S_mo_184460.dH p q = OMA.S_mo_184460.dH q p := by
  simp only [OMA.S_mo_184460.dH]
  congr 1; congr 1; congr 1; ext x; ring

private lemma main_pos {μ a b : ℝ} (hμ : 0 < μ) (hab : a < b) :
    OMA.S_mo_184460.dH (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) ^ 2 ≤
        OMA.S_mo_184460.dH (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) ∧
      OMA.S_mo_184460.dH (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) ≤
        OMA.S_mo_184460.dTV (OMA.S_mo_184460.truncGaussian (-μ) a b) (OMA.S_mo_184460.truncGaussian μ a b) := by
  set p := OMA.S_mo_184460.truncGaussian (-μ) a b
  set q := OMA.S_mo_184460.truncGaussian μ a b
  set Am : ℝ := ∫ x in a..b, exp (-x ^ 2 / 2 - μ * x)
  set Ap : ℝ := ∫ x in a..b, exp (-x ^ 2 / 2 + μ * x)
  have hcont_m : Continuous (fun x => exp (-x ^ 2 / 2 - μ * x)) :=
    continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).sub (continuous_const.mul continuous_id))
  have hcont_p : Continuous (fun x => exp (-x ^ 2 / 2 + μ * x)) :=
    continuous_exp.comp (((continuous_id.pow 2).neg.div_const 2).add (continuous_const.mul continuous_id))
  have hAm_pos : 0 < Am := intervalIntegral.integral_pos hab hcont_m.continuousOn
    (fun _ _ => (exp_pos _).le) ⟨a, ⟨le_rfl, hab.le⟩, exp_pos _⟩
  have hAp_pos : 0 < Ap := intervalIntegral.integral_pos hab hcont_p.continuousOn
    (fun _ _ => (exp_pos _).le) ⟨a, ⟨le_rfl, hab.le⟩, exp_pos _⟩
  -- Rewrite p and q in terms of Am, Ap (canceling exp(-μ^2 / 2))
  have hp_eq : ∀ x, p x = (Icc a b).indicator (fun y => exp (-y ^ 2 / 2 - μ * y) / Am) x := fun x => by
    simp only [p, truncGaussian_eq_exp_div]
    have hfac : ∀ y, exp (-(y - -μ) ^ 2 / 2) = exp (-μ ^ 2 / 2) * exp (-y ^ 2 / 2 - μ * y) := fun y => by
      rw [← exp_add]; congr 1; ring
    simp_rw [hfac]
    rw [integral_Icc_eq_intervalIntegral hab.le, intervalIntegral.integral_const_mul]
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx]; rw [mul_div_mul_left _ _ (exp_pos _).ne']
    · simp [indicator_of_notMem hx]
  have hq_eq : ∀ x, q x = (Icc a b).indicator (fun y => exp (-y ^ 2 / 2 + μ * y) / Ap) x := fun x => by
    simp only [q, truncGaussian_eq_exp_div]
    have hfac : ∀ y, exp (-(y - μ) ^ 2 / 2) = exp (-μ ^ 2 / 2) * exp (-y ^ 2 / 2 + μ * y) := fun y => by
      rw [← exp_add]; congr 1; ring
    simp_rw [hfac]
    rw [integral_Icc_eq_intervalIntegral hab.le, intervalIntegral.integral_const_mul]
    by_cases hx : x ∈ Icc a b
    · simp only [indicator_of_mem hx]; rw [mul_div_mul_left _ _ (exp_pos _).ne']
    · simp [indicator_of_notMem hx]
  -- Define x0 = log(Ap / Am) / (2 * μ)
  set x0 : ℝ := log (Ap / Am) / (2 * μ)
  have hexp_x0 : exp (2 * μ * x0) = Ap / Am := by
    simp only [x0]
    rw [mul_div_cancel₀ _ (by positivity), exp_log (div_pos hAp_pos hAm_pos)]
  have hexp_pos : exp (μ * x0) = sqrt (Ap / Am) := by
    have hsq : exp (μ * x0) ^ 2 = Ap / Am := by
      rw [← exp_nat_mul]; simpa [mul_assoc] using hexp_x0
    rw [← hsq, sqrt_sq (exp_pos _).le]
  have hexp_neg : exp (-μ * x0) = sqrt (Am / Ap) := by
    rw [show -μ * x0 = -(μ * x0) by ring, exp_neg, hexp_pos, ← sqrt_inv, inv_div]
  set Z : ℝ := sqrt (Am * Ap)
  have hZ_pos : 0 < Z := sqrt_pos.mpr (mul_pos hAm_pos hAp_pos)
  have hAm_Z : exp (-μ * x0) / Am = 1 / Z := by
    rw [hexp_neg, div_eq_div_iff hAm_pos.ne' hZ_pos.ne']
    have : sqrt (Am / Ap) * sqrt (Am * Ap) = Am := by
      rw [← sqrt_mul (div_pos hAm_pos hAp_pos).le]
      have h1 : Am / Ap * (Am * Ap) = Am ^ 2 := by field_simp [hAp_pos.ne']; try ring
      rw [h1, sqrt_sq hAm_pos.le]
    simpa [Z] using this
  have hAp_Z : exp (μ * x0) / Ap = 1 / Z := by
    rw [hexp_pos, div_eq_div_iff hAp_pos.ne' hZ_pos.ne']
    have : sqrt (Ap / Am) * sqrt (Am * Ap) = Ap := by
      rw [← sqrt_mul (div_pos hAp_pos hAm_pos).le]
      have h1 : Ap / Am * (Am * Ap) = Ap ^ 2 := by field_simp [hAm_pos.ne']; try ring
      rw [h1, sqrt_sq hAp_pos.le]
    simpa [Z] using this
  -- Change of variables y = μ * (x - x0), u = μ * (a - x0), v = μ * (b - x0)
  set u : ℝ := μ * (a - x0)
  set v : ℝ := μ * (b - x0)
  set c : ℝ := 1 / (2 * μ ^ 2)
  set d : ℝ := μ * x0
  have hc : 0 ≤ c := by positivity
  let f : ℝ → ℝ := fun y => exp (-c * (y + d) ^ 2)
  have hf_eq : ∀ x, exp (-x ^ 2 / 2) = f (μ * (x - x0)) := fun x => by
    simp only [f, c, d]; congr 1; field_simp [hμ.ne']; try ring
  have hf_cont : Continuous f :=
    continuous_exp.comp (continuous_const.mul ((continuous_id.add continuous_const).pow 2))
  -- Compute ∫_u^v f(y) e^{-y} dy = μ * Z and ∫_u^v f(y) e^y dy = μ * Z!
  have h_int_em : ∫ y in u..v, f y * exp (-y) = μ * Z := by
    have hcomp := intervalIntegral.integral_comp_mul_left
      (fun z => f (z - μ * x0) * exp (-(z - μ * x0))) hμ.ne' (a := a) (b := b)
    have h1 : ∫ y in u..v, f y * exp (-y) =
        μ * ∫ x in a..b, exp (-x ^ 2 / 2) * exp (-μ * (x - x0)) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun z => f z * exp (-z)) (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left
        (fun z => f (z - μ * x0) * exp (-(z - μ * x0))) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x, neg_mul]
    rw [h1]
    have h2 : ∀ x, exp (-x ^ 2 / 2) * exp (-μ * (x - x0)) =
        exp (μ * x0) * exp (-x ^ 2 / 2 - μ * x) := fun x => by
      rw [← exp_add, ← exp_add]; congr 1; ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
    have h3 : exp (μ * x0) * Am = Z := by
      have hsq : (exp (μ * x0) * Am) ^ 2 = Z ^ 2 := by
        rw [mul_pow, hexp_pos, sq_sqrt (div_pos hAp_pos hAm_pos).le,
          sq_sqrt (mul_pos hAm_pos hAp_pos).le]
        field_simp [hAm_pos.ne']; try ring
      have hnn : 0 ≤ exp (μ * x0) * Am := mul_nonneg (exp_pos _).le hAm_pos.le
      nlinarith [hZ_pos]
    rw [h3]
  have h_int_ep : ∫ y in u..v, f y * exp y = μ * Z := by
    have h1 : ∫ y in u..v, f y * exp y =
        μ * ∫ x in a..b, exp (-x ^ 2 / 2) * exp (μ * (x - x0)) := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun z => f z * exp z) (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left
        (fun z => f (z - μ * x0) * exp (z - μ * x0)) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x]
    rw [h1]
    have h2 : ∀ x, exp (-x ^ 2 / 2) * exp (μ * (x - x0)) =
        exp (-μ * x0) * exp (-x ^ 2 / 2 + μ * x) := fun x => by
      rw [← exp_add, ← exp_add]; congr 1; ring
    simp_rw [h2, intervalIntegral.integral_const_mul]
    have h3 : exp (-μ * x0) * Ap = Z := by
      have hsq : (exp (-μ * x0) * Ap) ^ 2 = Z ^ 2 := by
        rw [mul_pow, hexp_neg, sq_sqrt (div_pos hAm_pos hAp_pos).le,
          sq_sqrt (mul_pos hAm_pos hAp_pos).le]
        field_simp [hAp_pos.ne']; try ring
      have hnn : 0 ≤ exp (-μ * x0) * Ap := mul_nonneg (exp_pos _).le hAp_pos.le
      nlinarith [hZ_pos]
    rw [h3]
  -- Deduce ∫_u^v f sinh = 0, ∫_u^v f cosh = μ * Z, and u < 0 < v!
  have h_bal : ∫ y in u..v, f y * sinh y = 0 := by
    have hpt : ∀ y, f y * sinh y = (f y * exp y - f y * exp (-y)) / 2 := fun y => by
      rw [sinh_eq]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_sub
        ((by fun_prop : Continuous fun y => f y * exp y).intervalIntegrable u v)
        ((by fun_prop : Continuous fun y => f y * exp (-y)).intervalIntegrable u v)]
    rw [h_int_ep, h_int_em]; ring
  have h_C : ∫ y in u..v, f y * cosh y = μ * Z := by
    have hpt : ∀ y, f y * cosh y = (f y * exp y + f y * exp (-y)) / 2 := fun y => by
      rw [cosh_eq]; ring
    simp_rw [hpt]
    rw [intervalIntegral.integral_div,
      intervalIntegral.integral_add
        ((by fun_prop : Continuous fun y => f y * exp y).intervalIntegrable u v)
        ((by fun_prop : Continuous fun y => f y * exp (-y)).intervalIntegrable u v)]
    rw [h_int_ep, h_int_em]; ring
  have huv_lt : u < v := mul_lt_mul_of_pos_left (sub_lt_sub_right hab x0) hμ
  have hu_neg : u < 0 := by
    by_contra hge; push_neg at hge
    have hpos : 0 < ∫ y in u..v, f y * sinh y :=
      intervalIntegral.integral_pos huv_lt (hf_cont.mul continuous_sinh).continuousOn
        (fun y hy => mul_nonneg (exp_pos _).le (sinh_nonneg_iff.mpr (le_trans hge hy.1.le)))
        ⟨v, ⟨huv_lt.le, le_rfl⟩, mul_pos (exp_pos _) (sinh_pos_iff.mpr (lt_of_le_of_lt hge huv_lt))⟩
    linarith
  have hv_pos : 0 < v := by
    by_contra hle; push_neg at hle
    have hneg : 0 < ∫ y in u..v, -(f y * sinh y) :=
      intervalIntegral.integral_pos huv_lt (hf_cont.mul continuous_sinh).neg.continuousOn
        (fun y hy => by
          have : sinh y ≤ 0 := sinh_nonpos_iff.mpr (le_trans hy.2 hle)
          nlinarith [exp_pos (-c * (y + d) ^ 2)])
        ⟨u, ⟨le_rfl, huv_lt.le⟩, by
          have : sinh u < 0 := sinh_neg_iff.mpr (lt_of_lt_of_le huv_lt hle)
          nlinarith [exp_pos (-c * (u + d) ^ 2)]⟩
    rw [intervalIntegral.integral_neg] at hneg
    linarith
  -- Express dTV(p, q) and dH(p, q)^2 in terms of A, C, S2!
  set A : ℝ := ∫ y in u..v, f y
  set C : ℝ := ∫ y in u..v, f y * cosh y
  set S2 : ℝ := ∫ y in u..v, f y * |sinh y|
  have hC_pos : 0 < C := by rw [show C = μ * Z from h_C]; positivity
  have hdTV_eq : OMA.S_mo_184460.dTV p q = S2 / C := by
    simp only [OMA.S_mo_184460.dTV]
    have hpt : ∀ x, |p x - q x| = (Icc a b).indicator
        (fun x => 2 * exp (-x ^ 2 / 2) * |sinh (μ * (x - x0))| / Z) x := fun x => by
      rw [hp_eq x, hq_eq x]
      by_cases hx : x ∈ Icc a b
      · simp only [indicator_of_mem hx]
        have h1 : exp (-x ^ 2 / 2 - μ * x) / Am =
            exp (-x ^ 2 / 2) * exp (-μ * (x - x0)) / Z := by
          have : exp (-x ^ 2 / 2 - μ * x) = exp (-x ^ 2 / 2) * exp (-μ * (x - x0)) * exp (-μ * x0) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
          rw [this, mul_div_assoc, hAm_Z]; ring
        have h2 : exp (-x ^ 2 / 2 + μ * x) / Ap =
            exp (-x ^ 2 / 2) * exp (μ * (x - x0)) / Z := by
          have : exp (-x ^ 2 / 2 + μ * x) = exp (-x ^ 2 / 2) * exp (μ * (x - x0)) * exp (μ * x0) := by
            rw [← exp_add, ← exp_add]; congr 1; ring
          rw [this, mul_div_assoc, hAp_Z]; ring
        rw [h1, h2, ← sub_div, abs_div, abs_of_pos hZ_pos]
        congr 1
        have hsub : exp (-x ^ 2 / 2) * exp (-μ * (x - x0)) -
            exp (-x ^ 2 / 2) * exp (μ * (x - x0)) =
            -(2 * exp (-x ^ 2 / 2) * sinh (μ * (x - x0))) := by
          rw [sinh_eq]; ring
        rw [hsub, abs_neg, abs_mul, abs_of_pos (by positivity)]
      · simp [indicator_of_notMem hx]
    simp_rw [hpt, integral_indicator_Icc hab.le, intervalIntegral.integral_div]
    have hS2_eq : S2 = μ * ∫ x in a..b, exp (-x ^ 2 / 2) * |sinh (μ * (x - x0))| := by
      have hsub := intervalIntegral.integral_comp_sub_right
        (fun z => f z * |sinh z|) (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left
        (fun z => f (z - μ * x0) * |sinh (z - μ * x0)|) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      simp only [S2]
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x]
    have h_mul2 : ∫ x in a..b, 2 * exp (-x ^ 2 / 2) * |sinh (μ * (x - x0))| =
        2 * ∫ x in a..b, exp (-x ^ 2 / 2) * |sinh (μ * (x - x0))| := by
      rw [← intervalIntegral.integral_const_mul]; congr 1; ext x; ring
    rw [h_mul2, show C = μ * Z from h_C, hS2_eq]
    field_simp [hμ.ne', hZ_pos.ne']; try ring
  have hdH_rad : (1 / 2 : ℝ) * ∫ x, (sqrt (p x) - sqrt (q x)) ^ 2 = (C - A) / C := by
    have hpt : ∀ x, (sqrt (p x) - sqrt (q x)) ^ 2 = (Icc a b).indicator
        (fun x => exp (-x ^ 2 / 2 - μ * x) / Am + exp (-x ^ 2 / 2 + μ * x) / Ap -
          2 * exp (-x ^ 2 / 2) / Z) x := fun x => by
      rw [hp_eq x, hq_eq x]
      by_cases hx : x ∈ Icc a b
      · simp only [indicator_of_mem hx]
        have hp_nn : 0 ≤ exp (-x ^ 2 / 2 - μ * x) / Am := div_nonneg (exp_pos _).le hAm_pos.le
        have hq_nn : 0 ≤ exp (-x ^ 2 / 2 + μ * x) / Ap := div_nonneg (exp_pos _).le hAp_pos.le
        rw [sub_sq, sq_sqrt hp_nn, sq_sqrt hq_nn, mul_assoc, ← sqrt_mul hp_nn]
        have hprod : exp (-x ^ 2 / 2 - μ * x) / Am * (exp (-x ^ 2 / 2 + μ * x) / Ap) =
            (exp (-x ^ 2 / 2) / Z) ^ 2 := by
          rw [div_pow, sq_sqrt (mul_pos hAm_pos hAp_pos).le, div_mul_div_comm, ← exp_add,
            ← exp_nat_mul]
          congr 1; congr 1; ring
        rw [hprod, sqrt_sq (div_nonneg (exp_pos _).le hZ_pos.le)]
        ring
      · simp [indicator_of_notMem hx]
    simp_rw [hpt, integral_indicator_Icc hab.le]
    have hi1 : IntervalIntegrable (fun x => exp (-x ^ 2 / 2 - μ * x) / Am) volume a b :=
      (hcont_m.div_const Am).intervalIntegrable a b
    have hi2 : IntervalIntegrable (fun x => exp (-x ^ 2 / 2 + μ * x) / Ap) volume a b :=
      (hcont_p.div_const Ap).intervalIntegrable a b
    have hi3 : IntervalIntegrable (fun x => 2 * exp (-x ^ 2 / 2) / Z) volume a b :=
      (((continuous_exp.comp ((continuous_id.pow 2).neg.div_const 2)).const_mul 2).div_const Z).intervalIntegrable a b
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2,
      intervalIntegral.integral_div, intervalIntegral.integral_div, intervalIntegral.integral_div,
      intervalIntegral.integral_const_mul, div_self hAm_pos.ne', div_self hAp_pos.ne']
    have hA_eq : A = μ * ∫ x in a..b, exp (-x ^ 2 / 2) := by
      have hsub := intervalIntegral.integral_comp_sub_right f (μ * x0) (a := μ * a) (b := μ * b)
      have hmul := intervalIntegral.integral_comp_mul_left (fun z => f (z - μ * x0)) hμ.ne' (a := a) (b := b)
      have h_u : μ * a - μ * x0 = u := by ring
      have h_v : μ * b - μ * x0 = v := by ring
      simp only [A]
      rw [← h_u, ← h_v, ← hsub]
      rw [smul_eq_mul, eq_inv_mul_iff_mul_eq₀ hμ.ne'] at hmul
      rw [← hmul]
      congr 1; apply intervalIntegral.integral_congr; intro x _
      dsimp only
      rw [show μ * x - μ * x0 = μ * (x - x0) by ring, ← hf_eq x]
    rw [show C = μ * Z from h_C, hA_eq]
    field_simp [hμ.ne', hZ_pos.ne']
    try ring
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg huv_lt.le fun _ _ => (exp_pos _).le
  have hA_le_C : A ≤ C := intervalIntegral.integral_mono_on huv_lt.le (hf_cont.intervalIntegrable u v)
    ((hf_cont.mul continuous_cosh).intervalIntegrable u v) fun y _ => by
      nlinarith [one_le_cosh y, exp_pos (-c * (y + d) ^ 2)]
  have hS2_nn : 0 ≤ S2 := intervalIntegral.integral_nonneg huv_lt.le fun y _ =>
    mul_nonneg (exp_pos _).le (abs_nonneg _)
  have hdH_eq : OMA.S_mo_184460.dH p q = sqrt ((C - A) / C) := by
    simp only [OMA.S_mo_184460.dH, hdH_rad]
  have hdH_sq : OMA.S_mo_184460.dH p q ^ 2 = (C - A) / C := by
    rw [hdH_eq, sq_sqrt (div_nonneg (sub_nonneg.mpr hA_le_C) hC_pos.le)]
  constructor
  · -- dH^2 ≤ dH (since 0 ≤ dH ≤ 1)
    have hdH_le1 : OMA.S_mo_184460.dH p q ≤ 1 := by
      rw [hdH_eq]
      exact sqrt_le_one.mpr ((div_le_one hC_pos).mpr (by linarith))
    have hdH_nn : 0 ≤ OMA.S_mo_184460.dH p q := by rw [hdH_eq]; exact sqrt_nonneg _
    nlinarith only [hdH_le1, hdH_nn]
  · -- dH ≤ dTV (from C * (C - A) ≤ S2^2!)
    have hkey := gaussian_cosh_sinh_ineq hc hu_neg hv_pos h_bal
    rw [hdH_eq, hdTV_eq]
    rw [sqrt_le_left (div_nonneg hS2_nn hC_pos.le), div_pow, div_le_div_iff₀ hC_pos (sq_pos_of_pos hC_pos)]
    calc (C - A) * C ^ 2 = C * (C - A) * C := by ring
      _ ≤ S2 ^ 2 * C := mul_le_mul_of_nonneg_right hkey hC_pos.le

end OMA_mo_184460_Aux

theorem OMA.solution : type_of% @OMA.S_mo_184460.main := by
  intro μ a b hab
  rcases lt_trichotomy μ 0 with hμ | rfl | hμ
  · have hsym := OMA_mo_184460_Aux.main_pos (neg_pos.mpr hμ) hab
    simpa only [neg_neg, OMA_mo_184460_Aux.dH_symm, OMA_mo_184460_Aux.dTV_symm] using hsym
  · simp [OMA.S_mo_184460.dH, OMA.S_mo_184460.dTV]
  · exact OMA_mo_184460_Aux.main_pos hμ hab
