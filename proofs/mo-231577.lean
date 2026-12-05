import OMAStatements.S_mo_231577

open Polynomial Filter Topology

namespace MO231577Proof

private noncomputable def pPoly (n : ℕ) : Polynomial ℂ :=
  (X - C (1 / 2 : ℂ)) ^ n

private noncomputable def qPoly (n : ℕ) : Polynomial ℂ :=
  C (2 : ℂ) + X ^ n

private noncomputable def rPoly (n : ℕ) : Polynomial ℂ :=
  C (1 / 2 : ℂ) * (C (1 / 2 : ℂ) * (1 + X)) ^ (n - 1)

private noncomputable def qHatPoly (n : ℕ) : Polynomial ℂ :=
  qPoly n + rPoly n

private lemma pPoly_monic (n : ℕ) : (pPoly n).Monic :=
  (Polynomial.monic_X_sub_C (1 / 2 : ℂ)).pow n

private lemma pPoly_natDegree (n : ℕ) : (pPoly n).natDegree = n := by
  unfold pPoly
  rw [(Polynomial.monic_X_sub_C (1 / 2 : ℂ)).natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

private lemma qPoly_natDegree {n : ℕ} (hn : 0 < n) : (qPoly n).natDegree = n := by
  unfold qPoly
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt]
  · simp
  · simp [hn]

private lemma rPoly_natDegree_lt {n : ℕ} (hn : 0 < n) : (rPoly n).natDegree < n := by
  unfold rPoly
  have h1 : (C (1 / 2 : ℂ) * (1 + X)).natDegree ≤ 1 := by
    calc
      (C (1 / 2 : ℂ) * (1 + X)).natDegree ≤ (1 + X : Polynomial ℂ).natDegree :=
        Polynomial.natDegree_C_mul_le _ _
      _ ≤ max (1 : Polynomial ℂ).natDegree (X : Polynomial ℂ).natDegree :=
        Polynomial.natDegree_add_le _ _
      _ = 1 := by simp
  have h2 : (C (1 / 2 : ℂ) * (C (1 / 2 : ℂ) * (1 + X)) ^ (n - 1)).natDegree ≤ n - 1 := by
    calc
      (C (1 / 2 : ℂ) * (C (1 / 2 : ℂ) * (1 + X)) ^ (n - 1)).natDegree
          ≤ ((C (1 / 2 : ℂ) * (1 + X)) ^ (n - 1)).natDegree :=
            Polynomial.natDegree_C_mul_le _ _
      _ ≤ (n - 1) * (C (1 / 2 : ℂ) * (1 + X)).natDegree := Polynomial.natDegree_pow_le
      _ ≤ (n - 1) * 1 := Nat.mul_le_mul_left (n - 1) h1
      _ = n - 1 := mul_one _
  omega

private lemma qHatPoly_natDegree {n : ℕ} (hn : 0 < n) : (qHatPoly n).natDegree = n := by
  unfold qHatPoly
  rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact qPoly_natDegree hn
  · rw [qPoly_natDegree hn]
    exact rPoly_natDegree_lt hn

private lemma pPoly_roots {n : ℕ} {z : ℂ} (hz : (pPoly n).IsRoot z) : ‖z‖ < 1 := by
  simp only [Polynomial.IsRoot, pPoly, eval_pow, eval_sub, eval_X, eval_C] at hz
  have hsub : z - 1 / 2 = 0 := eq_zero_of_pow_eq_zero hz
  have hz_eq : z = 1 / 2 := sub_eq_zero.mp hsub
  rw [hz_eq]
  norm_num

private lemma qPoly_roots {n : ℕ} {z : ℂ} (hz : (qPoly n).IsRoot z) : 1 < ‖z‖ := by
  simp only [Polynomial.IsRoot, qPoly, eval_add, eval_C, eval_pow, eval_X] at hz
  have hzn : z ^ n = -(2 : ℂ) := eq_neg_of_add_eq_zero_right hz
  have hnorm : ‖z‖ ^ n = 2 := by
    rw [← norm_pow, hzn, norm_neg]
    norm_num
  by_contra hle
  have hle' : ‖z‖ ≤ 1 := not_lt.mp hle
  have hpow : ‖z‖ ^ n ≤ 1 := pow_le_one₀ (norm_nonneg z) hle'
  linarith

private lemma qPoly_eval (n : ℕ) (z : ℂ) : (qPoly n).eval z = 2 + z ^ n := by
  simp [qPoly]

private lemma rPoly_eval (n : ℕ) (z : ℂ) :
    (rPoly n).eval z = (1 / 2 : ℂ) * ((1 / 2 : ℂ) * (1 + z)) ^ (n - 1) := by
  simp [rPoly]

private lemma qHatPoly_eval (n : ℕ) (z : ℂ) :
    (qHatPoly n).eval z = (qPoly n).eval z + (rPoly n).eval z := by
  simp [qHatPoly]

private lemma pPoly_eval (n : ℕ) (z : ℂ) : (pPoly n).eval z = (z - 1 / 2) ^ n := by
  simp [pPoly]

private lemma qPoly_norm_bounds (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    1 ≤ ‖(qPoly n).eval z‖ ∧ ‖(qPoly n).eval z‖ ≤ 3 := by
  rw [qPoly_eval]
  have hzn : ‖z ^ n‖ = 1 := by rw [norm_pow, hz, one_pow]
  constructor
  · have htri : ‖(2 : ℂ)‖ ≤ ‖(2 : ℂ) + z ^ n‖ + ‖z ^ n‖ := by
      have h := norm_sub_le ((2 : ℂ) + z ^ n) (z ^ n)
      simpa using h
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith
  · have htri : ‖(2 : ℂ) + z ^ n‖ ≤ ‖(2 : ℂ)‖ + ‖z ^ n‖ := norm_add_le _ _
    have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
    linarith

private lemma half_one_add_norm_le_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(1 / 2 : ℂ) * (1 + z)‖ ≤ 1 := by
  rw [norm_mul]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have htri : ‖(1 : ℂ) + z‖ ≤ ‖(1 : ℂ)‖ + ‖z‖ := norm_add_le _ _
  have h1 : ‖(1 : ℂ)‖ = 1 := by norm_num
  rw [h12]
  linarith

private lemma rPoly_norm_le_half (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(rPoly n).eval z‖ ≤ 1 / 2 := by
  rw [rPoly_eval, norm_mul, norm_pow]
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have hpow : ‖(1 / 2 : ℂ) * (1 + z)‖ ^ (n - 1) ≤ 1 :=
    pow_le_one₀ (norm_nonneg _) (half_one_add_norm_le_one hz)
  rw [h12]
  linarith

private lemma qHatPoly_norm_bounds (n : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    (1 / 2 : ℝ) ≤ ‖(qHatPoly n).eval z‖ ∧ ‖(qHatPoly n).eval z‖ ≤ 7 / 2 := by
  rw [qHatPoly_eval]
  have hq := qPoly_norm_bounds n hz
  have hr := rPoly_norm_le_half n hz
  constructor
  · have htri : ‖(qPoly n).eval z‖ ≤ ‖(qPoly n).eval z + (rPoly n).eval z‖ + ‖(rPoly n).eval z‖ := by
      have h := norm_sub_le ((qPoly n).eval z + (rPoly n).eval z) ((rPoly n).eval z)
      simpa using h
    linarith
  · have htri : ‖(qPoly n).eval z + (rPoly n).eval z‖ ≤ ‖(qPoly n).eval z‖ + ‖(rPoly n).eval z‖ :=
      norm_add_le _ _
    linarith

private lemma circle_product_le {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖ ≤ 4 / 5 := by
  have hns : z.re * z.re + z.im * z.im = 1 := by
    have h := Complex.normSq_eq_norm_sq z
    rw [hz, one_pow, Complex.normSq_apply] at h
    exact h
  have h1 : ‖z - 1 / 2‖ ^ 2 = 5 / 4 - z.re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
      Complex.one_re, Complex.one_im, zero_div, sub_zero]
    nlinarith
  have h2 : ‖(1 / 2 : ℂ) * (1 + z)‖ ^ 2 = (1 + z.re) / 2 := by
    rw [norm_mul, mul_pow]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, zero_add]
    nlinarith
  have hsq : (‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖) ^ 2 ≤ (4 / 5 : ℝ) ^ 2 := by
    rw [mul_pow, h1, h2]
    nlinarith [sq_nonneg (z.re - 1 / 8)]
  have hnn : 0 ≤ ‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith

private lemma approx_error_lt {n : ℕ} (hn : 0 < n) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖(pPoly n).eval z / (qPoly n).eval z - (pPoly n).eval z / (qHatPoly n).eval z‖ <
      2 * (4 / 5 : ℝ) ^ (n - 1) := by
  have hq := qPoly_norm_bounds n hz
  have hqh := qHatPoly_norm_bounds n hz
  have hq_ne : (qPoly n).eval z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hq
    linarith
  have hqh_ne : (qHatPoly n).eval z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hqh
    linarith
  have hdiff :
      (pPoly n).eval z / (qPoly n).eval z - (pPoly n).eval z / (qHatPoly n).eval z =
        ((pPoly n).eval z * (rPoly n).eval z) / ((qPoly n).eval z * (qHatPoly n).eval z) := by
    rw [qHatPoly_eval] at hqh_ne ⊢
    field_simp [hq_ne, hqh_ne]
    ring
  rw [hdiff, norm_div, norm_mul, norm_mul]
  have hden : (1 / 2 : ℝ) ≤ ‖(qPoly n).eval z‖ * ‖(qHatPoly n).eval z‖ := by
    nlinarith [hq.1, hqh.1]
  have hnum :
      ‖(pPoly n).eval z‖ * ‖(rPoly n).eval z‖ =
        (1 / 2 : ℝ) * (‖z - 1 / 2‖ * (‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖) ^ (n - 1)) := by
    rw [pPoly_eval, rPoly_eval, norm_pow, norm_mul, norm_pow]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12]
    have hpow_split : ‖z - 1 / 2‖ ^ n = ‖z - 1 / 2‖ * ‖z - 1 / 2‖ ^ (n - 1) := by
      conv_lhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      ring
    rw [hpow_split, mul_pow]
    ring
  have hdiv_le :
      (‖(pPoly n).eval z‖ * ‖(rPoly n).eval z‖) / (‖(qPoly n).eval z‖ * ‖(qHatPoly n).eval z‖) ≤
        ‖z - 1 / 2‖ * (‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖) ^ (n - 1) := by
    rw [hnum]
    have hnonneg : 0 ≤ ‖z - 1 / 2‖ * (‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖) ^ (n - 1) :=
      mul_nonneg (norm_nonneg _) (pow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _)
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hzm : ‖z - 1 / 2‖ ≤ 3 / 2 := by
    have htri := norm_sub_le z (1 / 2 : ℂ)
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    linarith
  have hprod_pow :
      (‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖) ^ (n - 1) ≤ (4 / 5 : ℝ) ^ (n - 1) :=
    pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (circle_product_le hz) (n - 1)
  have hpos : (0 : ℝ) < (4 / 5 : ℝ) ^ (n - 1) := by positivity
  calc
    (‖(pPoly n).eval z‖ * ‖(rPoly n).eval z‖) / (‖(qPoly n).eval z‖ * ‖(qHatPoly n).eval z‖)
        ≤ ‖z - 1 / 2‖ * (‖z - 1 / 2‖ * ‖(1 / 2 : ℂ) * (1 + z)‖) ^ (n - 1) := hdiv_le
    _ ≤ (3 / 2 : ℝ) * (4 / 5 : ℝ) ^ (n - 1) := by
        exact mul_le_mul hzm hprod_pow
          (pow_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)) _) (by norm_num)
    _ < 2 * (4 / 5 : ℝ) ^ (n - 1) := by linarith

private lemma gap_at_one (n : ℕ) :
    ‖(qPoly n).eval 1 - (qHatPoly n).eval 1‖ = 1 / 2 := by
  rw [qHatPoly_eval, sub_add_cancel_left, norm_neg, rPoly_eval]
  have h1 : (1 / 2 : ℂ) * (1 + 1) = 1 := by norm_num
  rw [h1, one_pow, mul_one]
  norm_num

end MO231577Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_231577.main) := by
  intro hmain
  rcases hmain with ⟨c₁, c₂, c₃, c₄, hc₁, hbound⟩
  have hlog : 0 < Real.log (5 / 4 : ℝ) := Real.log_pos (by norm_num)
  have hb : 0 < c₁ * Real.log (5 / 4 : ℝ) := mul_pos hc₁ hlog
  set K : ℝ := (5 / 2 : ℝ) ^ c₁ * (1 / 2 : ℝ) ^ c₂ * (7 / 2 : ℝ) ^ c₃
  have htend0 :
      Tendsto (fun n : ℕ => (n : ℝ) ^ c₄ * Real.exp (-(c₁ * Real.log (5 / 4 : ℝ)) * (n : ℝ)))
        atTop (𝓝 0) :=
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero c₄ (c₁ * Real.log (5 / 4 : ℝ)) hb).comp
      tendsto_natCast_atTop_atTop
  have htendK :
      Tendsto
        (fun n : ℕ => K * ((n : ℝ) ^ c₄ * Real.exp (-(c₁ * Real.log (5 / 4 : ℝ)) * (n : ℝ))))
        atTop (𝓝 0) := by
    simpa [mul_zero] using htend0.const_mul K
  have hev1 : ∀ᶠ n : ℕ in atTop,
      K * ((n : ℝ) ^ c₄ * Real.exp (-(c₁ * Real.log (5 / 4 : ℝ)) * (n : ℝ))) < 1 / 2 :=
    htendK.eventually (Iio_mem_nhds (by norm_num))
  have hev2 : ∀ᶠ n : ℕ in atTop, 0 < n := eventually_gt_atTop 0
  rcases (hev1.and hev2).exists with ⟨n, hlt, hn⟩
  have heps_pos : 0 < 2 * (4 / 5 : ℝ) ^ (n - 1) := by positivity
  have h1_norm : ‖(1 : ℂ)‖ = 1 := by norm_num
  have hineq := hbound n (2 * (4 / 5 : ℝ) ^ (n - 1)) (1 / 2) (7 / 2)
    hn heps_pos (by norm_num) (by norm_num)
    (MO231577Proof.pPoly n) (MO231577Proof.qPoly n)
    (MO231577Proof.pPoly n) (MO231577Proof.qHatPoly n)
    (MO231577Proof.pPoly_natDegree n)
    (MO231577Proof.qPoly_natDegree hn)
    (MO231577Proof.pPoly_natDegree n)
    (MO231577Proof.qHatPoly_natDegree hn)
    (MO231577Proof.pPoly_monic n)
    (MO231577Proof.pPoly_monic n)
    (fun z hz => MO231577Proof.pPoly_roots hz)
    (fun z hz => MO231577Proof.qPoly_roots hz)
    (fun z hz => by
      have hq := MO231577Proof.qPoly_norm_bounds n hz
      exact ⟨by linarith, by linarith⟩)
    (fun z hz => MO231577Proof.qHatPoly_norm_bounds n hz)
    (fun z hz => MO231577Proof.approx_error_lt hn hz)
    1 h1_norm
  rw [MO231577Proof.gap_at_one n] at hineq
  have heps_eq : 2 * (4 / 5 : ℝ) ^ (n - 1) = (5 / 2 : ℝ) * (4 / 5 : ℝ) ^ n := by
    conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
    ring
  have hrpow_eq :
      (2 * (4 / 5 : ℝ) ^ (n - 1)) ^ c₁ =
        (5 / 2 : ℝ) ^ c₁ * Real.exp (-(c₁ * Real.log (5 / 4 : ℝ)) * (n : ℝ)) := by
    rw [heps_eq, Real.mul_rpow (by norm_num) (by positivity)]
    congr 1
    rw [Real.rpow_def_of_pos (by positivity), Real.log_pow]
    have hlog_inv : Real.log (4 / 5 : ℝ) = -Real.log (5 / 4 : ℝ) := by
      have hinv : (4 / 5 : ℝ) = (5 / 4 : ℝ)⁻¹ := by norm_num
      rw [hinv, Real.log_inv]
    rw [hlog_inv]
    congr 1
    ring
  rw [hrpow_eq] at hineq
  have hrhs_eq :
      (5 / 2 : ℝ) ^ c₁ * Real.exp (-(c₁ * Real.log (5 / 4 : ℝ)) * (n : ℝ)) *
          (1 / 2 : ℝ) ^ c₂ * (7 / 2 : ℝ) ^ c₃ * (n : ℝ) ^ c₄ =
        K * ((n : ℝ) ^ c₄ * Real.exp (-(c₁ * Real.log (5 / 4 : ℝ)) * (n : ℝ))) := by
    dsimp [K]
    ring
  rw [hrhs_eq] at hineq
  linarith
