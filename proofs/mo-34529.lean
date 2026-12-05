import OMAStatements.S_mo_34529

-- Problem: Inequality concerning absolute value of a polynomial
-- Upstream: formal-conjectures statements/mo-34529.lean:0 (declaration OMA.S_mo_34529.main)

namespace OMA.Mo34529

lemma sin_sq_add_int_mul_pi (x : ℝ) (n : ℤ) :
    Real.sin (x + (n : ℝ) * Real.pi) ^ 2 = Real.sin x ^ 2 := by
  rw [Real.sin_add_int_mul_pi, mul_pow]
  have h1 : ((-1 : ℝ) ^ n) ^ (2 : ℕ) = 1 := by
    rw [← zpow_natCast, ← zpow_mul, mul_comm n ((2 : ℕ) : ℤ), zpow_mul]
    norm_num
  rw [h1, one_mul]

lemma norm_sq_diff_alg (A B c1 s1 cw sw cwm1 : ℝ)
    (hcs1 : c1 ^ 2 + s1 ^ 2 = 1) (hcsW : cw ^ 2 + sw ^ 2 = 1)
    (hcos_sub : cw * c1 + sw * s1 = cwm1) :
    ((A * cw + B * c1 - 1) * (A * cw + B * c1 - 1) +
        (A * sw + B * s1) * (A * sw + B * s1)) -
      (A + B - 1) * (A + B - 1) =
    2 * B * (1 - c1) + 2 * A * (1 - cw) - 2 * A * B * (1 - cwm1) := by
  linear_combination
    A ^ 2 * hcsW + B ^ 2 * hcs1 + 2 * A * B * hcos_sub

lemma norm_f_sq_sub (t w : ℕ) (ht : 2 ≤ t) (hw : 2 ≤ w) (φ : ℝ) :
    let r : ℝ := 1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3)
    let θ : ℝ := φ / 2
    ‖OMA.S_mo_34529.f t w ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I))‖ ^ 2 -
      ‖OMA.S_mo_34529.f t w (r : ℂ)‖ ^ 2 =
      4 * (r / (t : ℝ)) *
        (Real.sin θ ^ 2 + (1 - 1 / (t : ℝ)) * r ^ w *
          (((t : ℝ) / r) * Real.sin ((w : ℝ) * θ) ^ 2 -
            Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2)) := by
  intro r θ
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hw1 : 1 ≤ w := by omega
  have hr_nonneg : 0 ≤ r := by positivity
  have hw_cast : ((w - 1 : ℕ) : ℝ) = (w : ℝ) - 1 := by
    rw [Nat.cast_sub hw1, Nat.cast_one]
  set A : ℝ := (1 - 1 / (t : ℝ)) * r ^ w
  set B : ℝ := r / (t : ℝ)
  have h1 :
      OMA.S_mo_34529.f t w ((r : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) =
        (A : ℂ) * Complex.exp (((w : ℝ) * φ : ℝ) * Complex.I) +
          (B : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) - 1 := by
    simp only [OMA.S_mo_34529.f, A, B]
    rw [mul_pow, ← Complex.ofReal_pow, ← Complex.exp_nat_mul]
    have hexp : ((w : ℕ) : ℂ) * ((φ : ℂ) * Complex.I) = (((w : ℝ) * φ : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [hexp]
    push_cast
    ring
  have h2 : OMA.S_mo_34529.f t w (r : ℂ) = (A : ℂ) + (B : ℂ) - 1 := by
    simp only [OMA.S_mo_34529.f, A, B]
    push_cast
    ring
  rw [h1, h2, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
    Complex.sub_im, Complex.add_im, Complex.mul_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hcos_sub :
      Real.cos ((w : ℝ) * φ) * Real.cos φ + Real.sin ((w : ℝ) * φ) * Real.sin φ =
        Real.cos (((w - 1 : ℕ) : ℝ) * φ) := by
    rw [hw_cast, ← Real.cos_sub]
    congr 1
    ring
  have hcs1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
  have hcsW : Real.cos ((w : ℝ) * φ) ^ 2 + Real.sin ((w : ℝ) * φ) ^ 2 = 1 :=
    Real.cos_sq_add_sin_sq ((w : ℝ) * φ)
  have h1m1 : 1 - Real.cos φ = 2 * Real.sin θ ^ 2 := by
    have hφ : φ = 2 * θ := by ring
    rw [hφ]
    linarith [Real.cos_two_mul' θ, Real.cos_sq_add_sin_sq θ]
  have h1mW : 1 - Real.cos ((w : ℝ) * φ) = 2 * Real.sin ((w : ℝ) * θ) ^ 2 := by
    have hφ : (w : ℝ) * φ = 2 * ((w : ℝ) * θ) := by ring
    rw [hφ]
    linarith [Real.cos_two_mul' ((w : ℝ) * θ), Real.cos_sq_add_sin_sq ((w : ℝ) * θ)]
  have h1mWm1 : 1 - Real.cos (((w - 1 : ℕ) : ℝ) * φ) =
      2 * Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2 := by
    have hφ : ((w - 1 : ℕ) : ℝ) * φ = 2 * (((w - 1 : ℕ) : ℝ) * θ) := by ring
    rw [hφ]
    linarith [Real.cos_two_mul' (((w - 1 : ℕ) : ℝ) * θ),
      Real.cos_sq_add_sin_sq (((w - 1 : ℕ) : ℝ) * θ)]
  have hdiff := norm_sq_diff_alg A B (Real.cos φ) (Real.sin φ)
    (Real.cos ((w : ℝ) * φ)) (Real.sin ((w : ℝ) * φ))
    (Real.cos (((w - 1 : ℕ) : ℝ) * φ)) hcs1 hcsW hcos_sub
  simp only [mul_zero, add_zero, sub_zero, zero_mul]
  rw [hdiff, h1m1, h1mW, h1mWm1]
  have hr0 : r ≠ 0 := by positivity
  have hBt : B * ((t : ℝ) / r) = 1 := by dsimp [B]; field_simp
  calc
    2 * B * (2 * Real.sin θ ^ 2) + 2 * A * (2 * Real.sin ((w : ℝ) * θ) ^ 2) -
        2 * A * B * (2 * Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2)
      = 4 * B * Real.sin θ ^ 2 + 4 * (B * ((t : ℝ) / r)) * A * Real.sin ((w : ℝ) * θ) ^ 2 -
          4 * B * A * Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2 := by rw [hBt]; ring
    _ = 4 * B * (Real.sin θ ^ 2 + A * (((t : ℝ) / r) * Real.sin ((w : ℝ) * θ) ^ 2 -
          Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2)) := by ring

lemma cauchy_schwarz_step (r t A c1 cw s1 sw : ℝ)
    (ht0 : 0 < t) (hr0 : 0 < r) (hA : 0 ≤ A)
    (hcoef : (r / t) * c1 ^ 2 + A * cw ^ 2 ≤ 1) :
    A * (sw * c1 - cw * s1) ^ 2 ≤ s1 ^ 2 + A * ((t / r) * sw ^ 2) := by
  have hquad_nonneg : 0 ≤ s1 ^ 2 + A * ((t / r) * sw ^ 2) := by positivity
  have h1 :
      ((r / t) * c1 ^ 2 + A * cw ^ 2) * (s1 ^ 2 + A * ((t / r) * sw ^ 2)) ≤
        s1 ^ 2 + A * ((t / r) * sw ^ 2) := by
    simpa using mul_le_mul_of_nonneg_right hcoef hquad_nonneg
  have hid :
      ((r / t) * c1 ^ 2 + A * cw ^ 2) * (s1 ^ 2 + A * ((t / r) * sw ^ 2)) -
          A * (sw * c1 - cw * s1) ^ 2 =
        (r / t) * (c1 * s1 + A * (t / r) * cw * sw) ^ 2 := by
    have ht_ne : t ≠ 0 := ht0.ne'
    have hr_ne : r ≠ 0 := hr0.ne'
    field_simp
    ring
  have hsq : 0 ≤ (r / t) * (c1 * s1 + A * (t / r) * cw * sw) ^ 2 := by positivity
  linarith

lemma trig_ineq_Icc (t w : ℕ) (ht : 2 ≤ t) (hw : 2 ≤ w) (θ : ℝ)
    (hθ0 : 0 ≤ θ) (hθpi : θ ≤ Real.pi / 2) :
    let r : ℝ := 1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3)
    0 ≤ Real.sin θ ^ 2 + (1 - 1 / (t : ℝ)) * r ^ w *
      (((t : ℝ) / r) * Real.sin ((w : ℝ) * θ) ^ 2 -
        Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2) := by
  intro r
  have htR : (2 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hwR : (2 : ℝ) ≤ (w : ℝ) := by exact_mod_cast hw
  have ht0 : 0 < (t : ℝ) := by positivity
  have hw0 : 0 < (w : ℝ) := by positivity
  have hr_pos : 0 < r := by positivity
  have ha_pos : 0 < 1 - 1 / (t : ℝ) := by
    rw [sub_pos, div_lt_one ht0]
    linarith
  have hr_le : r ≤ 1 + 1 / 16 := by
    have hw2 : (4 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
    have hw3 : (8 : ℝ) ≤ (w : ℝ) ^ 3 := by nlinarith
    have htw : (16 : ℝ) ≤ (t : ℝ) * (w : ℝ) ^ 3 := by nlinarith
    have hinv : 1 / ((t : ℝ) * (w : ℝ) ^ 3) ≤ 1 / 16 := one_div_le_one_div_of_le (by norm_num) htw
    dsimp [r]
    linarith
  have htr : 1 ≤ (t : ℝ) / r := by
    rw [one_le_div hr_pos]
    linarith
  by_cases hsmall : θ ≤ Real.pi / (2 * (w : ℝ))
  · have hw1 : 1 ≤ w := by omega
    have hwm1_le : ((w - 1 : ℕ) : ℝ) * θ ≤ (w : ℝ) * θ := by
      rw [Nat.cast_sub hw1, Nat.cast_one]
      nlinarith
    have hwθ_le : (w : ℝ) * θ ≤ Real.pi / 2 := by
      have hmul := mul_le_mul_of_nonneg_left hsmall (by positivity : 0 ≤ (w : ℝ))
      have heq : (w : ℝ) * (Real.pi / (2 * (w : ℝ))) = Real.pi / 2 := by field_simp
      linarith
    have hwm1_nonneg : 0 ≤ ((w - 1 : ℕ) : ℝ) * θ := by positivity
    have hsin_wm1_nonneg : 0 ≤ Real.sin (((w - 1 : ℕ) : ℝ) * θ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hwm1_nonneg (by linarith [Real.pi_pos])
    have hsin_le : Real.sin (((w - 1 : ℕ) : ℝ) * θ) ≤ Real.sin ((w : ℝ) * θ) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos]) hwθ_le hwm1_le
    have hsq_le : Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2 ≤ Real.sin ((w : ℝ) * θ) ^ 2 := by
      nlinarith
    have htr_sq :
        Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2 ≤
          ((t : ℝ) / r) * Real.sin ((w : ℝ) * θ) ^ 2 := by
      have h1 : Real.sin ((w : ℝ) * θ) ^ 2 ≤ ((t : ℝ) / r) * Real.sin ((w : ℝ) * θ) ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) htr
      linarith
    exact add_nonneg (sq_nonneg _)
      (mul_nonneg (mul_nonneg ha_pos.le (pow_nonneg hr_pos.le w)) (sub_nonneg.mpr htr_sq))
  · rw [not_le] at hsmall
    set x : ℝ := 1 / ((t : ℝ) * (w : ℝ) ^ 3)
    have hx_nonneg : 0 ≤ x := by positivity
    have hw_sq_ge : (4 : ℝ) ≤ (w : ℝ) ^ 2 := by nlinarith
    have htw2_ge : (8 : ℝ) ≤ (t : ℝ) * (w : ℝ) ^ 2 := by nlinarith
    have htw1_pos : 0 < (t : ℝ) * (w : ℝ) ^ 2 - 1 := by linarith
    have htw1_ne : (t : ℝ) * (w : ℝ) ^ 2 - 1 ≠ 0 := htw1_pos.ne'
    have hwx_lt : (w : ℝ) * x < 1 := by
      have h1 : (w : ℝ) * x = 1 / ((t : ℝ) * (w : ℝ) ^ 2) := by
        dsimp [x]; field_simp
      rw [h1, div_lt_one (by positivity)]
      linarith
    have hx_le_one : x ≤ 1 := by
      have h1 : (w : ℝ) * x ≤ 1 := hwx_lt.le
      nlinarith
    have hbern : 1 - (w : ℝ) * x ≤ (1 - x) ^ w := by
      have h := one_add_mul_le_pow (a := -x) (by linarith) w
      simpa [sub_eq_add_neg, mul_neg] using h
    have hprod_le : (1 + x) ^ w * (1 - x) ^ w ≤ 1 := by
      rw [← mul_pow]
      have hbase_nonneg : 0 ≤ (1 + x) * (1 - x) := by nlinarith
      have hbase_le : (1 + x) * (1 - x) ≤ 1 := by nlinarith [sq_nonneg x]
      exact pow_le_one₀ hbase_nonneg hbase_le
    have hrw_mul : r ^ w * (1 - (w : ℝ) * x) ≤ 1 := by
      have hr_eq : r = 1 + x := rfl
      rw [hr_eq]
      have h1 : (1 + x) ^ w * (1 - (w : ℝ) * x) ≤ (1 + x) ^ w * (1 - x) ^ w :=
        mul_le_mul_of_nonneg_left hbern (pow_nonneg (by linarith) w)
      linarith
    have h1mwx_pos : 0 < 1 - (w : ℝ) * x := sub_pos.mpr hwx_lt
    have hrw_le : r ^ w ≤ ((t : ℝ) * (w : ℝ) ^ 2) / ((t : ℝ) * (w : ℝ) ^ 2 - 1) := by
      have h1m : 1 - (w : ℝ) * x = ((t : ℝ) * (w : ℝ) ^ 2 - 1) / ((t : ℝ) * (w : ℝ) ^ 2) := by
        dsimp [x]; field_simp
      rw [le_div_iff₀ htw1_pos]
      have := mul_le_mul_of_nonneg_right hrw_mul (by positivity : 0 ≤ (t : ℝ) * (w : ℝ) ^ 2)
      rw [mul_assoc, h1m, div_mul_cancel₀ _ (by positivity)] at this
      linarith
    have hθ_pi_w : Real.pi / (2 * (w : ℝ)) ≤ θ := hsmall.le
    have h_jord : 1 / (w : ℝ) ≤ Real.sin (Real.pi / (2 * (w : ℝ))) := by
      have h0 : 0 ≤ Real.pi / (2 * (w : ℝ)) := by positivity
      have hle : Real.pi / (2 * (w : ℝ)) ≤ Real.pi / 2 := by
        apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
        linarith
      have hj := Real.mul_le_sin h0 hle
      have hlin : 2 / Real.pi * (Real.pi / (2 * (w : ℝ))) = 1 / (w : ℝ) := by
        field_simp [Real.pi_ne_zero]
      linarith
    have hsin_ge : 1 / (w : ℝ) ≤ Real.sin θ := by
      have hmono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos, show 0 ≤ Real.pi / (2 * (w : ℝ)) by positivity])
        hθpi hθ_pi_w
      linarith
    have hcos_sq_le : Real.cos θ ^ 2 ≤ 1 - 1 / (w : ℝ) ^ 2 := by
      have hsin_sq : 1 / (w : ℝ) ^ 2 ≤ Real.sin θ ^ 2 := by
        have hsq := sq_le_sq' (by linarith [show 0 ≤ 1 / (w : ℝ) by positivity]) hsin_ge
        rwa [one_div_pow] at hsq
      linarith [Real.cos_sq_add_sin_sq θ]
    have hcoef_le :
        (r / (t : ℝ)) * Real.cos θ ^ 2 + (1 - 1 / (t : ℝ)) * r ^ w ≤ 1 := by
      have h1 :
          (r / (t : ℝ)) * Real.cos θ ^ 2 ≤ (r / (t : ℝ)) * (1 - 1 / (w : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left hcos_sq_le (by positivity)
      have h2 :
          (1 - 1 / (t : ℝ)) * r ^ w ≤
            (1 - 1 / (t : ℝ)) * (((t : ℝ) * (w : ℝ) ^ 2) / ((t : ℝ) * (w : ℝ) ^ 2 - 1)) :=
        mul_le_mul_of_nonneg_left hrw_le ha_pos.le
      have h3 :
          (r / (t : ℝ)) * (1 - 1 / (w : ℝ) ^ 2) +
            (1 - 1 / (t : ℝ)) * (((t : ℝ) * (w : ℝ) ^ 2) / ((t : ℝ) * (w : ℝ) ^ 2 - 1)) ≤ 1 := by
        rw [← sub_nonneg]
        have hden_pos : 0 < (t : ℝ) ^ 2 * (w : ℝ) ^ 5 * ((t : ℝ) * (w : ℝ) ^ 2 - 1) := by
          positivity
        have heq :
            1 - ((r / (t : ℝ)) * (1 - 1 / (w : ℝ) ^ 2) +
              (1 - 1 / (t : ℝ)) * (((t : ℝ) * (w : ℝ) ^ 2) / ((t : ℝ) * (w : ℝ) ^ 2 - 1))) =
              (((w : ℝ) ^ 2 - 1) * ((t : ℝ) * (w : ℝ) ^ 2 * ((w : ℝ) - 1) + 1)) /
                ((t : ℝ) ^ 2 * (w : ℝ) ^ 5 * ((t : ℝ) * (w : ℝ) ^ 2 - 1)) := by
          dsimp [r]
          field_simp [htw1_ne]
          ring
        rw [heq]
        have hnum1 : 0 ≤ (w : ℝ) ^ 2 - 1 := by linarith
        have hw_sub : 0 ≤ (w : ℝ) - 1 := by linarith
        have hnum2 : 0 ≤ (t : ℝ) * (w : ℝ) ^ 2 * ((w : ℝ) - 1) + 1 := by positivity
        exact div_nonneg (mul_nonneg hnum1 hnum2) hden_pos.le
      linarith
    have hcs_main :
        (1 - 1 / (t : ℝ)) * r ^ w * Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2 ≤
          Real.sin θ ^ 2 + (1 - 1 / (t : ℝ)) * r ^ w * (((t : ℝ) / r) * Real.sin ((w : ℝ) * θ) ^ 2) := by
      have hwm1_sin :
          Real.sin (((w - 1 : ℕ) : ℝ) * θ) =
            Real.sin ((w : ℝ) * θ) * Real.cos θ - Real.cos ((w : ℝ) * θ) * Real.sin θ := by
        have hw1 : 1 ≤ w := by omega
        rw [Nat.cast_sub hw1, Nat.cast_one]
        have heq : ((w : ℝ) - 1) * θ = (w : ℝ) * θ - θ := by ring
        rw [heq, Real.sin_sub]
      have hcw_sq : Real.cos ((w : ℝ) * θ) ^ 2 ≤ 1 := Real.cos_sq_le_one ((w : ℝ) * θ)
      have hA_nonneg : 0 ≤ (1 - 1 / (t : ℝ)) * r ^ w := by positivity
      have hcoef2 :
          (r / (t : ℝ)) * Real.cos θ ^ 2 +
            ((1 - 1 / (t : ℝ)) * r ^ w) * Real.cos ((w : ℝ) * θ) ^ 2 ≤ 1 := by
        have hmul := mul_le_mul_of_nonneg_left hcw_sq hA_nonneg
        linarith
      rw [hwm1_sin]
      exact cauchy_schwarz_step r (t : ℝ) ((1 - 1 / (t : ℝ)) * r ^ w)
        (Real.cos θ) (Real.cos ((w : ℝ) * θ)) (Real.sin θ) (Real.sin ((w : ℝ) * θ))
        ht0 hr_pos hA_nonneg hcoef2
    linarith

end OMA.Mo34529

theorem OMA.solution : type_of% @OMA.S_mo_34529.main := by
  intro t w ht hw φ
  have ht0 : 0 < (t : ℝ) := by positivity
  have hr_pos : 0 < (1 + 1 / ((t : ℝ) * (w : ℝ) ^ 3) : ℝ) := by positivity
  rw [ge_iff_le, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sub_nonneg]
  rw [OMA.Mo34529.norm_f_sq_sub t w ht hw φ]
  refine mul_nonneg (by positivity) ?_
  set θ : ℝ := φ / 2
  set k : ℤ := Int.floor (θ / Real.pi + 1 / 2)
  set θ₀ : ℝ := θ - (k : ℝ) * Real.pi
  have hk_le : (k : ℝ) ≤ θ / Real.pi + 1 / 2 := Int.floor_le _
  have hk_lt : θ / Real.pi + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have hθ₀_abs : |θ₀| ≤ Real.pi / 2 := by
    rw [abs_le]
    have h1 : -(1 / 2 : ℝ) ≤ θ / Real.pi - (k : ℝ) := by linarith
    have h2 : θ / Real.pi - (k : ℝ) ≤ 1 / 2 := by linarith
    have hpi : 0 < Real.pi := Real.pi_pos
    constructor
    · have := mul_le_mul_of_nonneg_right h1 hpi.le
      rw [sub_mul, div_mul_cancel₀ _ hpi.ne'] at this
      linarith
    · have := mul_le_mul_of_nonneg_right h2 hpi.le
      rw [sub_mul, div_mul_cancel₀ _ hpi.ne'] at this
      linarith
  have hsin1 : Real.sin θ ^ 2 = Real.sin |θ₀| ^ 2 := by
    have h : θ = θ₀ + (k : ℝ) * Real.pi := by ring
    rw [h, OMA.Mo34529.sin_sq_add_int_mul_pi]
    rcases le_or_gt 0 θ₀ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, Real.sin_neg, neg_sq]
  have hsinW : Real.sin ((w : ℝ) * θ) ^ 2 = Real.sin ((w : ℝ) * |θ₀|) ^ 2 := by
    have h : (w : ℝ) * θ = (w : ℝ) * θ₀ + (((w : ℤ) * k : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h, OMA.Mo34529.sin_sq_add_int_mul_pi]
    rcases le_or_gt 0 θ₀ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, mul_neg, Real.sin_neg, neg_sq]
  have hsinWm1 : Real.sin (((w - 1 : ℕ) : ℝ) * θ) ^ 2 =
      Real.sin (((w - 1 : ℕ) : ℝ) * |θ₀|) ^ 2 := by
    have h : ((w - 1 : ℕ) : ℝ) * θ =
        ((w - 1 : ℕ) : ℝ) * θ₀ + ((((w - 1 : ℕ) : ℤ) * k : ℤ) : ℝ) * Real.pi := by
      push_cast; ring
    rw [h, OMA.Mo34529.sin_sq_add_int_mul_pi]
    rcases le_or_gt 0 θ₀ with h0 | h0
    · rw [abs_of_nonneg h0]
    · rw [abs_of_neg h0, mul_neg, Real.sin_neg, neg_sq]
  rw [hsin1, hsinW, hsinWm1]
  exact OMA.Mo34529.trig_ineq_Icc t w ht hw |θ₀| (abs_nonneg θ₀) hθ₀_abs
