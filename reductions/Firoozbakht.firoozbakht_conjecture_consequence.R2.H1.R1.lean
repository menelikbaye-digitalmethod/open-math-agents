import OMAReductions.R_Firoozbakht_firoozbakht_conjecture_consequence_R2

-- Reduction Firoozbakht.firoozbakht_conjecture_consequence.R2.H1.R1 of Step H1 of Firoozbakht consequence
-- Credit: @AmitPinchasi

/-!
Reduction of `Firoozbakht.firoozbakht_conjecture_consequence.R2.H1` via Costa-Pereira and `ψ(t)`

Target (`OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2.H1`):
for all `t ≥ 1772201`, `t - 10 * t / (Real.log t) ^ 3 ≤ Chebyshev.theta t`.

Following Costa Pereira (1989), Buthe (2016), and Dusart (2018), we prove unconditionally in this
file:
1. `log_cube_le_sqrt`: for every `t ≥ 1772201`, `(Real.log t) ^ 3 ≤ (12 / 5) * Real.sqrt t`
   (hence `Real.sqrt t ≤ (12 / 5) * t / (Real.log t) ^ 3`), proved algebraically via
   `u = Real.exp (Real.log t / 12)` and `Real.log_le_sub_one_of_pos`.
2. `psi_sub_theta_le_seven`: for every `t ≥ 1772201`,
   `Chebyshev.psi t - Chebyshev.theta t ≤ 7 * t / (Real.log t) ^ 3`, proved unconditionally
   from Mathlib's Costa-Pereira inequality `Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi`
   together with `Chebyshev.psi_le` and `Chebyshev.psi_le_const_mul_self`.

Combining `7 + 3 = 10` reduces `theta` completely to two classical peer-reviewed bounds on the
first Chebyshev function `Chebyshev.psi`:
- `H1`: Buthe (2016, Math. Comp. 85, Theorem 2) finite Platt-RH-verified range `1772201 ≤ t ≤ exp 40`
  (`|ψ(t) - t| ≤ √t`),
- `H2`: Dusart (2018, Ramanujan J. 47, Theorem 1.3 / Table 3.3) asymptotic zero-free range
  `exp 40 ≤ t` (`|ψ(t) - t| ≤ 3 * t / (log t) ^ 3`).
-/

namespace OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1

private lemma log4_lt : Real.log 4 < (139 / 100 : ℝ) := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [h4, Real.log_pow]
  have h2 := Real.log_two_lt_d9
  linarith

private lemma u_bounds_of_ge {t : ℝ} (ht : 1772201 ≤ t) :
    let u := Real.exp (Real.log t / 12)
    0 < u ∧ (33 / 10 : ℝ) ≤ u ∧ (36 : ℝ) ≤ u ^ 3 ∧ u ^ 6 = Real.sqrt t ∧ u ^ 12 = t ∧
      Real.log t ≤ (442 / 100 : ℝ) * u := by
  have ht_pos : 0 < t := by linarith
  intro u
  have hu_pos : 0 < u := Real.exp_pos _
  have hu12 : u ^ 12 = t := by
    dsimp [u]
    rw [← Real.exp_nat_mul, show (12 : ℕ) * (Real.log t / 12) = Real.log t by ring,
      Real.exp_log ht_pos]
  have hu6 : u ^ 6 = Real.sqrt t := by
    have hsq : (u ^ 6) ^ 2 = t := by
      calc
        (u ^ 6) ^ 2 = u ^ 12 := by ring
        _ = t := hu12
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hu3_ge : (36 : ℝ) ≤ u ^ 3 := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ u ^ 3 := by positivity
    have hpow4 : (u ^ 3) ^ 4 < (36 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt h0 (by decide)
    have h12 : (u ^ 3) ^ 4 = t := by
      calc
        (u ^ 3) ^ 4 = u ^ 12 := by ring
        _ = t := hu12
    rw [h12] at hpow4
    norm_num at hpow4
    linarith
  have hu_ge : (33 / 10 : ℝ) ≤ u := by
    by_contra hlt
    push Not at hlt
    have hpow3 : u ^ 3 < (33 / 10 : ℝ) ^ 3 := pow_lt_pow_left₀ hlt hu_pos.le (by decide)
    norm_num at hpow3
    linarith
  have hlog_le : Real.log t ≤ (442 / 100 : ℝ) * u := by
    have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
    have hdiv_pos : 0 < u / Real.exp 1 := div_pos hu_pos hexp_pos
    have hsub := Real.log_le_sub_one_of_pos hdiv_pos
    rw [Real.log_div hu_pos.ne' hexp_pos.ne', Real.log_exp 1] at hsub
    have hlog_u : Real.log u = Real.log t / 12 := Real.log_exp _
    rw [hlog_u] at hsub
    have he_gt : (2718 / 1000 : ℝ) < Real.exp 1 := by
      have := Real.exp_one_gt_d9
      linarith
    have h1 : Real.log t ≤ 12 * (u / Real.exp 1) := by linarith
    have h2 : u / Real.exp 1 ≤ u / (2718 / 1000 : ℝ) :=
      div_le_div_of_nonneg_left hu_pos.le (by norm_num) he_gt.le
    calc
      Real.log t ≤ 12 * (u / (2718 / 1000 : ℝ)) := by linarith
      _ ≤ (442 / 100 : ℝ) * u := by linarith
  exact ⟨hu_pos, hu_ge, hu3_ge, hu6, hu12, hlog_le⟩

private lemma log_cube_le_sqrt {t : ℝ} (ht : 1772201 ≤ t) :
    0 < Real.log t ∧ (Real.log t) ^ 3 ≤ (12 / 5 : ℝ) * Real.sqrt t ∧
      Real.sqrt t ≤ (12 / 5 : ℝ) * t / (Real.log t) ^ 3 := by
  have ht1 : 1 < t := by linarith
  have hlog_pos : 0 < Real.log t := Real.log_pos ht1
  obtain ⟨hu_pos, _, hu3_ge, hu6, _, hlog_le⟩ := u_bounds_of_ge ht
  set u := Real.exp (Real.log t / 12)
  have hcube : (Real.log t) ^ 3 ≤ (442 / 100 : ℝ) ^ 3 * u ^ 3 := by
    calc
      (Real.log t) ^ 3 ≤ ((442 / 100 : ℝ) * u) ^ 3 :=
        pow_le_pow_left₀ hlog_pos.le hlog_le 3
      _ = (442 / 100 : ℝ) ^ 3 * u ^ 3 := by ring
  have hu3_le_sqrt : u ^ 3 ≤ Real.sqrt t / 36 := by
    have hmul : 36 * u ^ 3 ≤ u ^ 6 := by
      calc
        36 * u ^ 3 ≤ u ^ 3 * u ^ 3 := mul_le_mul_of_nonneg_right hu3_ge (by positivity)
        _ = u ^ 6 := by ring
    rw [hu6] at hmul
    linarith
  have hmain : (Real.log t) ^ 3 ≤ (12 / 5 : ℝ) * Real.sqrt t := by
    have hcoef : (442 / 100 : ℝ) ^ 3 / 36 ≤ (12 / 5 : ℝ) := by norm_num
    have hsqrt_nn : 0 ≤ Real.sqrt t := Real.sqrt_nonneg t
    calc
      (Real.log t) ^ 3 ≤ (442 / 100 : ℝ) ^ 3 * (Real.sqrt t / 36) :=
        le_trans hcube (mul_le_mul_of_nonneg_left hu3_le_sqrt (by positivity))
      _ = ((442 / 100 : ℝ) ^ 3 / 36) * Real.sqrt t := by ring
      _ ≤ (12 / 5 : ℝ) * Real.sqrt t := mul_le_mul_of_nonneg_right hcoef hsqrt_nn
  refine ⟨hlog_pos, hmain, ?_⟩
  have hlog3_pos : 0 < (Real.log t) ^ 3 := pow_pos hlog_pos 3
  rw [le_div_iff₀ hlog3_pos]
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt (by linarith)
  calc
    Real.sqrt t * (Real.log t) ^ 3 ≤ Real.sqrt t * ((12 / 5 : ℝ) * Real.sqrt t) :=
      mul_le_mul_of_nonneg_left hmain (Real.sqrt_nonneg t)
    _ = (12 / 5 : ℝ) * (Real.sqrt t * Real.sqrt t) := by ring
    _ = (12 / 5 : ℝ) * t := by rw [hsq]

private lemma cbrt_le_sqrt_div_eleven {t : ℝ} (ht : 1772201 ≤ t) :
    t ^ (3 : ℝ)⁻¹ ≤ Real.sqrt t / 11 ∧ t ^ (5 : ℝ)⁻¹ ≤ Real.sqrt t / 11 := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hcbrt_nn : 0 ≤ t ^ (3 : ℝ)⁻¹ := Real.rpow_nonneg ht0 _
  have hcbrt_pow : (t ^ (3 : ℝ)⁻¹) ^ 6 = t ^ 2 := by
    rw [← Real.rpow_natCast (t ^ (3 : ℝ)⁻¹) 6, ← Real.rpow_mul ht0]
    norm_num
  have hsqrt_pow : (Real.sqrt t / 11) ^ 6 = t ^ 3 / 11 ^ 6 := by
    have h6 : (Real.sqrt t) ^ 6 = (Real.sqrt t ^ 2) ^ 3 := by ring
    rw [div_pow, h6, Real.sq_sqrt ht0]
  have hcbrt : t ^ (3 : ℝ)⁻¹ ≤ Real.sqrt t / 11 := by
    by_contra hlt
    push Not at hlt
    have h0 : 0 ≤ Real.sqrt t / 11 := div_nonneg (Real.sqrt_nonneg t) (by norm_num)
    have hp6 : (Real.sqrt t / 11) ^ 6 < (t ^ (3 : ℝ)⁻¹) ^ 6 :=
      pow_lt_pow_left₀ hlt h0 (by decide)
    rw [hsqrt_pow, hcbrt_pow] at hp6
    have ht2_pos : 0 < t ^ 2 := by positivity
    have : t ^ 3 < 11 ^ 6 * t ^ 2 := by linarith
    have : t * t ^ 2 < 1771561 * t ^ 2 := by linarith
    nlinarith
  have hfifth : t ^ (5 : ℝ)⁻¹ ≤ t ^ (3 : ℝ)⁻¹ :=
    Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  exact ⟨hcbrt, le_trans hfifth hcbrt⟩

private theorem psi_sub_theta_le_seven {t : ℝ} (ht : 1772201 ≤ t) :
    Chebyshev.psi t - Chebyshev.theta t ≤ 7 * t / (Real.log t) ^ 3 := by
  have ht0 : 0 ≤ t := by linarith
  have ht1 : 1 ≤ t := by linarith
  have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi t
  have hhalf_eq : t ^ (2 : ℝ)⁻¹ = Real.sqrt t := by
    rw [Real.sqrt_eq_rpow, one_div]
  rw [hhalf_eq] at hcp
  have hsqrt1 : 1 ≤ Real.sqrt t := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ht1
  have hpsi2 := Chebyshev.psi_le hsqrt1
  have hpsi3 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 (3 : ℝ)⁻¹)
  have hpsi5 := Chebyshev.psi_le_const_mul_self (Real.rpow_nonneg ht0 (5 : ℝ)⁻¹)
  obtain ⟨hcbrt, hfifth⟩ := cbrt_le_sqrt_div_eleven ht
  have hlog4 := log4_lt
  have hconst_lt : Real.log 4 + 4 ≤ (539 / 100 : ℝ) := by linarith
  have h35 : Chebyshev.psi (t ^ (3 : ℝ)⁻¹) + Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤
      (98 / 100 : ℝ) * Real.sqrt t := by
    have hc1 : Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (539 / 100 : ℝ) * (Real.sqrt t / 11) := by
      calc
        Chebyshev.psi (t ^ (3 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * t ^ (3 : ℝ)⁻¹ := hpsi3
        _ ≤ (539 / 100 : ℝ) * t ^ (3 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hconst_lt (Real.rpow_nonneg ht0 _)
        _ ≤ (539 / 100 : ℝ) * (Real.sqrt t / 11) :=
          mul_le_mul_of_nonneg_left hcbrt (by norm_num)
    have hc2 : Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (539 / 100 : ℝ) * (Real.sqrt t / 11) := by
      calc
        Chebyshev.psi (t ^ (5 : ℝ)⁻¹) ≤ (Real.log 4 + 4) * t ^ (5 : ℝ)⁻¹ := hpsi5
        _ ≤ (539 / 100 : ℝ) * t ^ (5 : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_right hconst_lt (Real.rpow_nonneg ht0 _)
        _ ≤ (539 / 100 : ℝ) * (Real.sqrt t / 11) :=
          mul_le_mul_of_nonneg_left hfifth (by norm_num)
    linarith
  obtain ⟨hu_pos, hu_ge, _, hu6, _, hlog_le⟩ := u_bounds_of_ge ht
  set u := Real.exp (Real.log t / 12)
  have hsqrt_sqrt : Real.sqrt (Real.sqrt t) = u ^ 3 := by
    have hsq : (u ^ 3) ^ 2 = Real.sqrt t := by
      calc
        (u ^ 3) ^ 2 = u ^ 6 := by ring
        _ = Real.sqrt t := hu6
    rw [← hsq, Real.sqrt_sq (by positivity)]
  have hlog_sqrt : Real.log (Real.sqrt t) = Real.log t / 2 := Real.log_sqrt ht0
  have hrem2 : 2 * Real.sqrt (Real.sqrt t) * Real.log (Real.sqrt t) ≤
      (45 / 100 : ℝ) * Real.sqrt t := by
    rw [hsqrt_sqrt, hlog_sqrt]
    have h1 : 2 * u ^ 3 * (Real.log t / 2) ≤ (442 / 100 : ℝ) * u ^ 4 := by
      calc
        2 * u ^ 3 * (Real.log t / 2) = u ^ 3 * Real.log t := by ring
        _ ≤ u ^ 3 * ((442 / 100 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hlog_le (by positivity)
        _ = (442 / 100 : ℝ) * u ^ 4 := by ring
    have hu2_ge : (1089 / 100 : ℝ) ≤ u ^ 2 := by nlinarith
    have hu4_le : u ^ 4 ≤ (100 / 1089 : ℝ) * Real.sqrt t := by
      have : (1089 / 100 : ℝ) * u ^ 4 ≤ u ^ 6 := by
        calc
          (1089 / 100 : ℝ) * u ^ 4 ≤ u ^ 2 * u ^ 4 :=
            mul_le_mul_of_nonneg_right hu2_ge (by positivity)
          _ = u ^ 6 := by ring
      rw [hu6] at this
      linarith
    calc
      2 * u ^ 3 * (Real.log t / 2) ≤ (442 / 100 : ℝ) * ((100 / 1089 : ℝ) * Real.sqrt t) :=
        le_trans h1 (mul_le_mul_of_nonneg_left hu4_le (by norm_num))
      _ ≤ (45 / 100 : ℝ) * Real.sqrt t := by
        have : (442 / 100 : ℝ) * (100 / 1089 : ℝ) ≤ (45 / 100 : ℝ) := by norm_num
        nlinarith [Real.sqrt_nonneg t]
  have hpsi2_le : Chebyshev.psi (Real.sqrt t) ≤ (184 / 100 : ℝ) * Real.sqrt t := by
    have : Real.log 4 * Real.sqrt t ≤ (139 / 100 : ℝ) * Real.sqrt t :=
      mul_le_mul_of_nonneg_right hlog4.le (Real.sqrt_nonneg t)
    linarith
  have hdiff_sqrt : Chebyshev.psi t - Chebyshev.theta t ≤ (282 / 100 : ℝ) * Real.sqrt t := by
    linarith
  obtain ⟨hlog_pos, _, hsqrt_div⟩ := log_cube_le_sqrt ht
  calc
    Chebyshev.psi t - Chebyshev.theta t ≤
        (282 / 100 : ℝ) * ((12 / 5 : ℝ) * t / (Real.log t) ^ 3) :=
      le_trans hdiff_sqrt (mul_le_mul_of_nonneg_left hsqrt_div (by norm_num))
    _ = ((282 / 100 : ℝ) * (12 / 5 : ℝ)) * (t / (Real.log t) ^ 3) := by ring
    _ ≤ 7 * (t / (Real.log t) ^ 3) := by
      have hpos_div : 0 ≤ t / (Real.log t) ^ 3 := div_nonneg ht0 (pow_nonneg hlog_pos.le 3)
      nlinarith
    _ = 7 * t / (Real.log t) ^ 3 := by ring

/-- Buthe (2016, Math. Comp. 85, Theorem 2): on the Platt-RH-verified range `1772201 ≤ t ≤ exp 40`,
`|ψ(t) - t| ≤ √t`. -/
def H1 : Prop :=
  ∀ t : ℝ, 1772201 ≤ t → t ≤ Real.exp 40 → |Chebyshev.psi t - t| ≤ Real.sqrt t

/-- Dusart (2018, Ramanujan J. 47, Theorem 1.3 / Table 3.3): on the asymptotic zero-free range
`exp 40 ≤ t`, `|ψ(t) - t| ≤ 3 * t / (log t) ^ 3`. -/
def H2 : Prop :=
  ∀ t : ℝ, Real.exp 40 ≤ t → |Chebyshev.psi t - t| ≤ 3 * t / (Real.log t) ^ 3

theorem main : H1 → H2 → OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2.H1 := by
  intro h1 h2 t ht
  have hdiff := psi_sub_theta_le_seven ht
  have hpsi_lower : t - 3 * t / (Real.log t) ^ 3 ≤ Chebyshev.psi t := by
    rcases le_total t (Real.exp 40) with hle | hge
    · have habs := h1 t ht hle
      have hlow : t - Real.sqrt t ≤ Chebyshev.psi t := by
        linarith [(abs_le.mp habs).1]
      obtain ⟨hlog_pos, _, hsqrt_div⟩ := log_cube_le_sqrt ht
      have h3 : Real.sqrt t ≤ 3 * t / (Real.log t) ^ 3 := by
        have hpos_div : 0 ≤ t / (Real.log t) ^ 3 :=
          div_nonneg (by linarith) (pow_nonneg hlog_pos.le 3)
        have : (12 / 5 : ℝ) * t / (Real.log t) ^ 3 ≤ 3 * t / (Real.log t) ^ 3 := by
          rw [mul_div_assoc, mul_div_assoc]
          nlinarith
        exact le_trans hsqrt_div this
      linarith
    · have habs := h2 t hge
      linarith [(abs_le.mp habs).1]
  have hcomb : 10 * t / (Real.log t) ^ 3 =
      3 * t / (Real.log t) ^ 3 + 7 * t / (Real.log t) ^ 3 := by ring
  linarith

end OMA.R_Firoozbakht_firoozbakht_conjecture_consequence_R2_H1_R1
