import OMAStatements.S_oeis_a254459

namespace A254459

open Real
open Finset Filter intervalIntegral Continuous Set OMA.S_oeis_a254459

/-- The normalized characteristic function of a zebra step. -/
noncomputable def g (s t : ℝ) : ℝ := (cos (2 * s) * cos (3 * t) + cos (3 * s) * cos (2 * t)) / 2

theorem sum_moves {M : Type} [AddCommMonoid M] (F : ℤ × ℤ → M) :
    ∑ v ∈ moves, F v
      = F (2, 3) + (F (3, 2) + (F (-2, 3) + (F (-3, 2) + (F (2, -3) + (F (3, -2)
          + (F (-2, -3) + F (-3, -2))))))) := by
  unfold moves
  rw [sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_insert (by decide), sum_insert (by decide),
    sum_insert (by decide), sum_singleton]

theorem cos_sum (s t : ℝ) :
    ∑ v ∈ moves, cos (((v.1 : ℤ) : ℝ) * s + ((v.2 : ℤ) : ℝ) * t)
      = 8 * g s t := by
  rw [sum_moves]
  unfold g
  push_cast
  simp only [neg_mul, cos_add, cos_neg, sin_neg]
  ring

theorem sin_sum (s t : ℝ) :
    ∑ v ∈ moves, sin (((v.1 : ℤ) : ℝ) * s + ((v.2 : ℤ) : ℝ) * t) = 0 := by
  rw [sum_moves]
  push_cast
  simp only [neg_mul, sin_add, cos_neg, sin_neg]
  ring

theorem char_sum (s t : ℝ) :
    ∑ v ∈ moves,
        Complex.exp ((((((v.1 : ℤ) : ℝ) * s + ((v.2 : ℤ) : ℝ) * t : ℝ)) : ℂ) * Complex.I)
      = ((8 * g s t : ℝ) : ℂ) := by
  have h1 := cos_sum s t
  have h2 := sin_sum s t
  simp only [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  rw [sum_add_distrib, ← sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum,
    h1, h2]
  simp

theorem walk_sum (m : ℕ) (s t : ℝ) :
    ∑ w ∈ Fintype.piFinset (fun _ : Fin m => moves),
        cos ((((∑ i, w i).1 : ℤ) : ℝ) * s + (((∑ i, w i).2 : ℤ) : ℝ) * t)
      = (8 * g s t) ^ m := by
  have hC : ∑ w ∈ Fintype.piFinset (fun _ : Fin m => moves),
      Complex.exp ((((((∑ i, w i).1 : ℤ) : ℝ) * s + (((∑ i, w i).2 : ℤ) : ℝ) * t : ℝ) : ℂ)
        * Complex.I)
      = (((8 * g s t) ^ m : ℝ) : ℂ) := by
    have hprod := prod_univ_sum (fun _ : Fin m => moves)
      (fun (_ : Fin m) (v : ℤ × ℤ) =>
        Complex.exp ((((((v.1 : ℤ) : ℝ) * s + ((v.2 : ℤ) : ℝ) * t : ℝ)) : ℂ) * Complex.I))
    rw [prod_const, card_univ, Fintype.card_fin, char_sum] at hprod
    rw [Complex.ofReal_pow, hprod]
    apply sum_congr rfl
    intro w _
    rw [← Complex.exp_sum, ← sum_mul]
    congr 2
    rw [Prod.fst_sum, Prod.snd_sum]
    push_cast
    rw [sum_add_distrib, sum_mul, sum_mul]
  have hre := congrArg Complex.re hC
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  rw [← hre]
  apply sum_congr rfl
  intro w _
  rw [Complex.exp_ofReal_mul_I_re]

theorem int_cos1 (U : ℤ) (c : ℝ) :
    ∫ x in (-π)..π, cos ((U : ℝ) * x + c) = if U = 0 then 2 * π * cos c else 0 := by
  by_cases hU : U = 0
  · rw [if_pos hU, hU]
    have e : ∀ x : ℝ, cos (((0 : ℤ) : ℝ) * x + c) = cos c := by
      intro x
      simp
    simp only [e]
    rw [integral_const, smul_eq_mul]
    ring
  · rw [if_neg hU]
    have hU' : (U : ℝ) ≠ 0 := by exact_mod_cast hU
    rw [integral_comp_mul_add (fun x => cos x) hU' c, integral_cos]
    have e1 : (U : ℝ) * π + c = c + (U : ℝ) * π := by ring
    have e2 : (U : ℝ) * (-π) + c = c + ((-U : ℤ) : ℝ) * π := by push_cast; ring
    rw [e1, e2, sin_add_int_mul_pi, sin_add_int_mul_pi]
    have e3 : ((-1 : ℝ)) ^ (-U) = (-1 : ℝ) ^ U := by
      rw [zpow_neg, ← inv_zpow, inv_neg, inv_one]
    rw [e3]
    simp

theorem int_cos_inner (U V : ℤ) (s : ℝ) :
    ∫ t in (-π)..π, cos ((U : ℝ) * s + (V : ℝ) * t)
      = if V = 0 then 2 * π * cos ((U : ℝ) * s) else 0 := by
  have e : ∀ t : ℝ, cos ((U : ℝ) * s + (V : ℝ) * t) = cos ((V : ℝ) * t + (U : ℝ) * s) := by
    intro t
    rw [add_comm]
  simp only [e]
  exact int_cos1 V _

theorem int_cos_outer (U V : ℤ) :
    ∫ s in (-π)..π, (if V = 0 then 2 * π * cos ((U : ℝ) * s) else 0)
      = if U = 0 ∧ V = 0 then 4 * π ^ 2 else 0 := by
  by_cases hV : V = 0
  · simp only [hV, if_true, and_true]
    rw [integral_const_mul]
    have h := int_cos1 U 0
    simp only [add_zero, cos_zero, mul_one] at h
    rw [h]
    by_cases hU : U = 0
    · rw [if_pos hU, if_pos hU]
      ring
    · rw [if_neg hU, if_neg hU, mul_zero]
  · simp [hV]

theorem a_integral (n : ℕ) :
    (a n : ℝ) * (4 * π ^ 2)
      = 64 ^ n * ∫ s in (-π)..π, ∫ t in (-π)..π, (g s t) ^ (2 * n) := by
  have h1 : ∀ s t : ℝ, (64:ℝ) ^ n * (g s t) ^ (2 * n)
      = ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * n) => moves),
          cos ((((∑ i, w i).1 : ℤ) : ℝ) * s + (((∑ i, w i).2 : ℤ) : ℝ) * t) := by
    intro s t
    rw [walk_sum (2 * n) s t, mul_pow]
    congr 1
    rw [pow_mul]
    norm_num
  have hinner : ∀ s : ℝ, ∫ t in (-π)..π,
      ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * n) => moves),
          cos ((((∑ i, w i).1 : ℤ) : ℝ) * s + (((∑ i, w i).2 : ℤ) : ℝ) * t)
      = ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * n) => moves),
          (if (∑ i, w i).2 = 0 then 2 * π * cos ((((∑ i, w i).1 : ℤ) : ℝ) * s) else 0) := by
    intro s
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro w _
      exact int_cos_inner _ _ s
    · intro w _
      apply intervalIntegrable
      fun_prop
  have houter : ∫ s in (-π)..π,
      ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * n) => moves),
          (if (∑ i, w i).2 = 0 then 2 * π * cos ((((∑ i, w i).1 : ℤ) : ℝ) * s) else 0)
      = ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * n) => moves),
          (if (∑ i, w i).1 = 0 ∧ (∑ i, w i).2 = 0 then 4 * π ^ 2 else 0) := by
    rw [integral_finsetSum]
    · apply sum_congr rfl
      intro w _
      exact int_cos_outer _ _
    · intro w _
      apply intervalIntegrable
      by_cases h : (∑ i, w i).2 = 0
      · simp only [h, if_true]
        fun_prop
      · simp only [h, if_false]
        fun_prop
  have hcount : ∑ w ∈ Fintype.piFinset (fun _ : Fin (2 * n) => moves),
      (if (∑ i, w i).1 = 0 ∧ (∑ i, w i).2 = 0 then 4 * π ^ 2 else 0)
      = (a n : ℝ) * (4 * π ^ 2) := by
    unfold a
    rw [← sum_filter, sum_const, nsmul_eq_mul]
    have hf : (Fintype.piFinset (fun _ : Fin (2 * n) => moves)).filter
        (fun w => (∑ i, w i).1 = 0 ∧ (∑ i, w i).2 = 0)
        = (Fintype.piFinset (fun _ : Fin (2 * n) => moves)).filter
          (fun w => ∑ i, w i = 0) := by
      apply filter_congr
      intro w _
      rw [Prod.ext_iff]
      simp
    rw [hf]
  rw [← hcount, ← houter]
  simp only [← hinner, ← h1]
  rw [← integral_const_mul]
  apply integral_congr
  intro s _
  simp only []
  rw [← integral_const_mul]

/-! ### Symmetry of the integrand -/

theorem g_shift (s t : ℝ) : g (s + π) (t + π) = - g s t := by
  unfold g
  have e1 : 2 * (s + π) = 2 * s + 2 * π := by ring
  have e2 : 3 * (t + π) = 3 * t + π + 2 * π := by ring
  have e3 : 3 * (s + π) = 3 * s + π + 2 * π := by ring
  have e4 : 2 * (t + π) = 2 * t + 2 * π := by ring
  rw [e1, e2, e3, e4, cos_add_two_pi, cos_add_two_pi, cos_add_two_pi, cos_add_two_pi,
    cos_add_pi, cos_add_pi]
  ring

theorem g_period (s t : ℝ) : g s (t + 2 * π) = g s t := by
  unfold g
  have e2 : 3 * (t + 2 * π) = 3 * t + (3 : ℕ) * (2 * π) := by push_cast; ring
  have e4 : 2 * (t + 2 * π) = 2 * t + (2 : ℕ) * (2 * π) := by push_cast; ring
  rw [e2, e4, cos_add_nat_mul_two_pi, cos_add_nat_mul_two_pi]

theorem g_abs_le (s t : ℝ) : |g s t| ≤ 1 := by
  unfold g
  have h1 := abs_cos_le_one (2 * s)
  have h2 := abs_cos_le_one (3 * t)
  have h3 := abs_cos_le_one (3 * s)
  have h4 := abs_cos_le_one (2 * t)
  have a1 : |cos (2 * s) * cos (3 * t)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h1 (abs_nonneg _) h2
  have a2 : |cos (3 * s) * cos (2 * t)| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ h3 (abs_nonneg _) h4
  rw [abs_le] at a1 a2 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2]

/-- The inner integral. -/
noncomputable def K (n : ℕ) (s : ℝ) : ℝ := ∫ t in (-π)..π, (g s t) ^ (2 * n)

theorem K_cont (n : ℕ) : Continuous (K n) := by
  unfold K g
  fun_prop

theorem K_nonneg (n : ℕ) (s : ℝ) : 0 ≤ K n s := by
  unfold K
  apply integral_nonneg (by linarith [pi_pos])
  intro t _
  rw [pow_mul]
  positivity

theorem K_periodic (n : ℕ) : Function.Periodic (K n) π := by
  intro s
  unfold K
  have h1 : ∫ t in (-π)..π, (g (s + π) t) ^ (2 * n)
      = ∫ t in (-2 * π)..0, (g (s + π) (t + π)) ^ (2 * n) := by
    rw [integral_comp_add_right (fun t => (g (s + π) t) ^ (2 * n)) π]
    congr 1 <;> ring
  rw [h1]
  have h2 : ∀ t : ℝ, (g (s + π) (t + π)) ^ (2 * n) = (g s t) ^ (2 * n) := by
    intro t
    rw [g_shift, pow_mul, pow_mul, neg_sq]
  simp only [h2]
  have hp : Function.Periodic (fun t => (g s t) ^ (2 * n)) (2 * π) := by
    intro t
    simp only []
    rw [g_period]
  have h3 := hp.intervalIntegral_add_eq (-2 * π) (-π)
  rw [show (-2 * π + 2 * π : ℝ) = 0 by ring, show (-π + 2 * π : ℝ) = π by ring] at h3
  exact h3

theorem I_eq (n : ℕ) : ∫ s in (-π)..π, K n s = 2 * ∫ s in (-(π / 2))..(π / 2), K n s := by
  have hint : ∀ a b : ℝ, IntervalIntegrable (K n) MeasureTheory.volume a b :=
    fun a b => (K_cont n).intervalIntegrable a b
  have hsplit := integral_add_adjacent_intervals (hint (-π) 0) (hint 0 π)
  have hp := K_periodic n
  have h1 := hp.intervalIntegral_add_eq (-π) (-(π / 2))
  have h2 := hp.intervalIntegral_add_eq 0 (-(π / 2))
  rw [show (-π + π : ℝ) = 0 by ring, show (-(π / 2) + π : ℝ) = π / 2 by ring] at h1
  rw [show ((0:ℝ) + π) = π by ring, show (-(π / 2) + π : ℝ) = π / 2 by ring] at h2
  rw [← hsplit, h1, h2]
  ring

/-! ### Gaussian integrals -/

theorem gauss_le (b : ℝ) (hb : 0 < b) (c d : ℝ) (hcd : c ≤ d) :
    ∫ x in c..d, exp (-b * x ^ 2) ≤ sqrt (π / b) := by
  rw [integral_of_le hcd, ← integral_gaussian b]
  exact MeasureTheory.setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (Eventually.of_forall (fun x => (exp_pos _).le))

theorem gauss_limit (c ρ : ℝ) (hc : 0 < c) (hρ : 0 < ρ) :
    Tendsto
      (fun n : ℕ => (n : ℝ) * (∫ x in (-ρ)..ρ, exp (-(2 * (n : ℝ) * c) * x ^ 2)) ^ 2)
      atTop (nhds (π / (2 * c))) := by
  have hH : Tendsto (fun r : ℝ => ∫ x in (-r)..r, exp (-1 * x ^ 2)) atTop
      (nhds (sqrt (π / 1))) := by
    have h := MeasureTheory.intervalIntegral_tendsto_integral
      (integrable_exp_neg_mul_sq one_pos) tendsto_neg_atTop_atBot tendsto_id
    rw [integral_gaussian 1] at h
    exact h
  have hr : Tendsto (fun n : ℕ => ρ * sqrt (2 * (n : ℝ) * c)) atTop
      atTop := by
    apply Tendsto.const_mul_atTop hρ
    apply tendsto_sqrt_atTop.comp
    apply Tendsto.atTop_mul_const hc
    exact Tendsto.const_mul_atTop two_pos tendsto_natCast_atTop_atTop
  have hcomp := hH.comp hr
  have hlim : Tendsto
      (fun n : ℕ => (∫ x in (-(ρ * sqrt (2 * (n : ℝ) * c)))..(ρ * sqrt (2 * (n : ℝ) * c)),
        exp (-1 * x ^ 2)) ^ 2 / (2 * c)) atTop (nhds (π / (2 * c))) := by
    have h2 := (hcomp.pow 2).div_const (2 * c)
    have e : sqrt (π / 1) ^ 2 = π := by
      rw [div_one, sq_sqrt pi_pos.le]
    rw [e] at h2
    exact h2
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hb : 0 < 2 * (n : ℝ) * c := by positivity
  have hβ : 0 < sqrt (2 * (n : ℝ) * c) := sqrt_pos.mpr hb
  have hβ2 : sqrt (2 * (n : ℝ) * c) ^ 2 = 2 * (n : ℝ) * c := sq_sqrt hb.le
  have hsub : ∫ x in (-ρ)..ρ, exp (-(2 * (n : ℝ) * c) * x ^ 2)
      = (sqrt (2 * (n : ℝ) * c))⁻¹ * ∫ x in (-(ρ * sqrt (2 * (n : ℝ) * c)))..(ρ * sqrt (2 * (n : ℝ) * c)),
          exp (-1 * x ^ 2) := by
    have h := integral_comp_mul_left (a := -ρ) (b := ρ)
      (fun y : ℝ => exp (-1 * y ^ 2)) hβ.ne'
    rw [smul_eq_mul] at h
    rw [show sqrt (2 * (n : ℝ) * c) * -ρ = -(ρ * sqrt (2 * (n : ℝ) * c)) by ring,
      show sqrt (2 * (n : ℝ) * c) * ρ = ρ * sqrt (2 * (n : ℝ) * c) by ring] at h
    rw [← h]
    apply integral_congr
    intro x _
    simp only []
    rw [mul_pow, hβ2]
    ring_nf
  rw [hsub, mul_pow, inv_pow, hβ2]
  field_simp

/-! ### Local bounds near the peak -/

theorem cos_upper (x : ℝ) (hx : |x| ≤ 1) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 16 := by
  have h := cos_bound hx
  have h1 := (abs_le.mp h).2
  have h2 : |x| ^ 4 = x ^ 4 := by
    rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, pow_mul, sq_abs]
  rw [h2] at h1
  have h3 : 0 ≤ x ^ 4 := by positivity
  linarith

theorem cos_mul_bounds (A B : ℝ) (hA : |A| ≤ 1) (hB : |B| ≤ 1) :
    1 - (A ^ 2 + B ^ 2) / 2 ≤ cos A * cos B ∧
      cos A * cos B ≤ 1 - (A ^ 2 + B ^ 2) / 2 + (3 / 32) * (A ^ 2 + B ^ 2) ^ 2 := by
  have la := one_sub_sq_div_two_le_cos (x := A)
  have lb := one_sub_sq_div_two_le_cos (x := B)
  have ua := cos_upper A hA
  have ub := cos_upper B hB
  have hA2 : A ^ 2 ≤ 1 := by
    have := abs_le.mp hA
    nlinarith
  have hB2 : B ^ 2 ≤ 1 := by
    have := abs_le.mp hB
    nlinarith
  obtain ⟨a, ha⟩ : ∃ a : ℝ, a = A ^ 2 := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = B ^ 2 := ⟨_, rfl⟩
  have ha4 : A ^ 4 = a ^ 2 := by rw [ha]; ring
  have hb4 : B ^ 4 = b ^ 2 := by rw [hb]; ring
  rw [ha4] at ua
  rw [hb4] at ub
  rw [← ha] at la ua hA2 ⊢
  rw [← hb] at lb ub hB2 ⊢
  have ha0 : 0 ≤ a := by rw [ha]; positivity
  have hb0 : 0 ≤ b := by rw [hb]; positivity
  have hcA : 0 ≤ cos A := by linarith
  have hcB : 0 ≤ cos B := by linarith
  constructor
  · have h1 : (1 - a / 2) * (1 - b / 2) ≤ cos A * cos B :=
      mul_le_mul la lb (by linarith) hcA
    nlinarith [mul_nonneg ha0 hb0]
  · have h1 : cos A * cos B ≤ (1 - a / 2 + a ^ 2 / 16) * (1 - b / 2 + b ^ 2 / 16) :=
      mul_le_mul ua ub hcB (by nlinarith)
    have h2 : (1 - a / 2 + a ^ 2 / 16) * (1 - b / 2 + b ^ 2 / 16)
        ≤ 1 - (a + b) / 2 + (3 / 32) * (a + b) ^ 2 := by
      have e : 1 - (a + b) / 2 + (3 / 32) * (a + b) ^ 2
          - (1 - a / 2 + a ^ 2 / 16) * (1 - b / 2 + b ^ 2 / 16)
          = (a - b) ^ 2 / 32 + a ^ 2 * b / 32 * (1 - b / 16) + a * b ^ 2 / 32 * (1 - a / 16) := by
        ring
      have t1 : 0 ≤ a ^ 2 * b / 32 * (1 - b / 16) := by
        apply mul_nonneg (by positivity)
        linarith
      have t2 : 0 ≤ a * b ^ 2 / 32 * (1 - a / 16) := by
        apply mul_nonneg (by positivity)
        linarith
      have t3 : 0 ≤ (a - b) ^ 2 / 32 := by positivity
      linarith
    linarith

set_option maxHeartbeats 1000000 in
theorem g_local (η s t : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hs : s ^ 2 ≤ η / 100)
    (ht : t ^ 2 ≤ η / 100) :
    exp (-(13 / 4 + η) * (s ^ 2 + t ^ 2)) ≤ g s t ∧
      g s t ≤ exp (-(13 / 4 - η) * (s ^ 2 + t ^ 2)) := by
  have hs0 : 0 ≤ s ^ 2 := sq_nonneg s
  have ht0 : 0 ≤ t ^ 2 := sq_nonneg t
  have hsa : |s| ≤ 1 / 10 := by
    rw [abs_le]
    constructor <;> nlinarith
  have hta : |t| ≤ 1 / 10 := by
    rw [abs_le]
    constructor <;> nlinarith
  have h2s : |2 * s| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have h3s : |3 * s| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have h2t : |2 * t| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  have h3t : |3 * t| ≤ 1 := by rw [abs_mul]; norm_num; linarith
  obtain ⟨l1, u1⟩ := cos_mul_bounds (2 * s) (3 * t) h2s h3t
  obtain ⟨l2, u2⟩ := cos_mul_bounds (3 * s) (2 * t) h3s h2t
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = s ^ 2 + t ^ 2 := ⟨_, rfl⟩
  have hr0 : 0 ≤ r := by rw [hr]; linarith
  have hr1 : r ≤ η / 50 := by rw [hr]; linarith
  have glow : 1 - (13 / 4) * r ≤ g s t := by
    unfold g
    rw [hr]
    nlinarith
  have gup : g s t ≤ 1 - (13 / 4) * r + 8 * r ^ 2 := by
    unfold g
    have e1 : ((2 * s) ^ 2 + (3 * t) ^ 2) ^ 2 ≤ 81 * r ^ 2 := by
      have h0 : 0 ≤ (2 * s) ^ 2 + (3 * t) ^ 2 := by positivity
      have h1 : (2 * s) ^ 2 + (3 * t) ^ 2 ≤ 9 * r := by rw [hr]; nlinarith
      nlinarith
    have e2 : ((3 * s) ^ 2 + (2 * t) ^ 2) ^ 2 ≤ 81 * r ^ 2 := by
      have h0 : 0 ≤ (3 * s) ^ 2 + (2 * t) ^ 2 := by positivity
      have h1 : (3 * s) ^ 2 + (2 * t) ^ 2 ≤ 9 * r := by rw [hr]; nlinarith
      nlinarith
    have e3 : (2 * s) ^ 2 + (3 * t) ^ 2 + ((3 * s) ^ 2 + (2 * t) ^ 2) = 13 * r := by
      rw [hr]; ring
    nlinarith
  rw [← hr]
  constructor
  · -- lower bound
    obtain ⟨y, hy⟩ : ∃ y : ℝ, y = (13 / 4) * r := ⟨_, rfl⟩
    have hy0 : 0 ≤ y := by rw [hy]; positivity
    have hy1 : y ≤ 1 / 2 := by rw [hy]; nlinarith
    have hexp := add_one_le_exp (y + 2 * y ^ 2)
    have hprod : 1 ≤ (1 - y) * exp (y + 2 * y ^ 2) := by
      have h1 : (1 - y) * (y + 2 * y ^ 2 + 1) ≤ (1 - y) * exp (y + 2 * y ^ 2) :=
        mul_le_mul_of_nonneg_left hexp (by linarith)
      have h2 : (1 - y) * (y + 2 * y ^ 2 + 1) = 1 + y ^ 2 * (1 - 2 * y) := by ring
      have h3 : 0 ≤ y ^ 2 * (1 - 2 * y) := mul_nonneg (by positivity) (by linarith)
      linarith
    have hinv : exp (-(y + 2 * y ^ 2)) ≤ 1 - y := by
      rw [exp_neg]
      exact (inv_le_iff_one_le_mul₀ (exp_pos _)).mpr hprod
    have hmono : exp (-(13 / 4 + η) * r) ≤ exp (-(y + 2 * y ^ 2)) := by
      apply exp_le_exp.mpr
      rw [hy]
      have k1 : r * r ≤ η / 50 * r := mul_le_mul_of_nonneg_right hr1 hr0
      have k2 : 0 ≤ η * r := mul_nonneg hη0.le hr0
      linarith
    have hfin : 1 - y ≤ g s t := by
      rw [hy]
      exact glow
    linarith
  · -- upper bound
    have h1 : g s t ≤ 1 - (13 / 4 - η) * r := by nlinarith
    have h2 := add_one_le_exp (-(13 / 4 - η) * r)
    linarith

/-! ### The peak is isolated -/

theorem four_cos (c1 c2 c3 c4 : ℝ) (b1 : c1 ^ 2 ≤ 1) (b2 : c2 ^ 2 ≤ 1) (b3 : c3 ^ 2 ≤ 1)
    (b4 : c4 ^ 2 ≤ 1) (h : (c1 * c2 + c3 * c4) ^ 2 = 4) :
    c1 ^ 2 = 1 ∧ c2 ^ 2 = 1 ∧ c3 ^ 2 = 1 ∧ c4 ^ 2 = 1 := by
  have n1 : 0 ≤ c1 ^ 2 := sq_nonneg c1
  have n2 : 0 ≤ c2 ^ 2 := sq_nonneg c2
  have n3 : 0 ≤ c3 ^ 2 := sq_nonneg c3
  have n4 : 0 ≤ c4 ^ 2 := sq_nonneg c4
  have p12 : (c1 * c2) ^ 2 ≤ 1 := by
    rw [mul_pow]
    have := mul_le_mul b1 b2 n2 (by norm_num : (0:ℝ) ≤ 1)
    linarith
  have p34 : (c3 * c4) ^ 2 ≤ 1 := by
    rw [mul_pow]
    have := mul_le_mul b3 b4 n4 (by norm_num : (0:ℝ) ≤ 1)
    linarith
  have hd : 0 ≤ (c1 * c2 - c3 * c4) ^ 2 := sq_nonneg _
  have e : (c1 * c2 + c3 * c4) ^ 2 + (c1 * c2 - c3 * c4) ^ 2
      = 2 * (c1 * c2) ^ 2 + 2 * (c3 * c4) ^ 2 := by ring
  have q12 : (c1 * c2) ^ 2 = 1 := by linarith
  have q34 : (c3 * c4) ^ 2 = 1 := by linarith
  rw [mul_pow] at q12 q34
  have m12 : c1 ^ 2 * c2 ^ 2 ≤ c1 ^ 2 * 1 := mul_le_mul_of_nonneg_left b2 n1
  have m12' : c1 ^ 2 * c2 ^ 2 ≤ 1 * c2 ^ 2 := mul_le_mul_of_nonneg_right b1 n2
  have m34 : c3 ^ 2 * c4 ^ 2 ≤ c3 ^ 2 * 1 := mul_le_mul_of_nonneg_left b4 n3
  have m34' : c3 ^ 2 * c4 ^ 2 ≤ 1 * c4 ^ 2 := mul_le_mul_of_nonneg_right b3 n4
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

theorem int_small (k : ℤ) (h1 : (k : ℝ) * π ≤ π / 2) (h2 : -(π / 2) ≤ (k : ℝ) * π) : k = 0 := by
  have hpi := pi_pos
  have h3 : (k : ℝ) < 1 := by
    by_contra hc
    have hc' := not_lt.mp hc
    have := mul_le_mul_of_nonneg_right hc' hpi.le
    linarith
  have h4 : (-1 : ℝ) < (k : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    have := mul_le_mul_of_nonneg_right hc' hpi.le
    linarith
  have h5 : k < 1 := by exact_mod_cast h3
  have h6 : -1 < k := by exact_mod_cast h4
  omega

theorem int_small2 (j : ℤ) (h1 : (j : ℝ) * π ≤ π) (h2 : -π ≤ (j : ℝ) * π) :
    j = 0 ∨ j = 1 ∨ j = -1 := by
  have hpi := pi_pos
  have h3 : (j : ℝ) < 2 := by
    by_contra hc
    have hc' := not_lt.mp hc
    have := mul_le_mul_of_nonneg_right hc' hpi.le
    linarith
  have h4 : (-2 : ℝ) < (j : ℝ) := by
    by_contra hc
    have hc' := not_lt.mp hc
    have := mul_le_mul_of_nonneg_right hc' hpi.le
    linarith
  have h5 : j < 2 := by exact_mod_cast h3
  have h6 : -2 < j := by exact_mod_cast h4
  omega

set_option maxHeartbeats 1000000 in
theorem g_peak (s t : ℝ) (hs : |s| ≤ π / 2) (ht : |t| ≤ π) (h : |g s t| = 1) :
    s = 0 ∧ t = 0 := by
  have hpi := pi_pos
  obtain ⟨c1, hc1⟩ : ∃ c : ℝ, c = cos (2 * s) := ⟨_, rfl⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℝ, c = cos (3 * t) := ⟨_, rfl⟩
  obtain ⟨c3, hc3⟩ : ∃ c : ℝ, c = cos (3 * s) := ⟨_, rfl⟩
  obtain ⟨c4, hc4⟩ : ∃ c : ℝ, c = cos (2 * t) := ⟨_, rfl⟩
  have b1 : c1 ^ 2 ≤ 1 := by rw [hc1]; exact cos_sq_le_one _
  have b2 : c2 ^ 2 ≤ 1 := by rw [hc2]; exact cos_sq_le_one _
  have b3 : c3 ^ 2 ≤ 1 := by rw [hc3]; exact cos_sq_le_one _
  have b4 : c4 ^ 2 ≤ 1 := by rw [hc4]; exact cos_sq_le_one _
  have hsq : (c1 * c2 + c3 * c4) ^ 2 = 4 := by
    have h' : (g s t) ^ 2 = 1 := by
      rw [← sq_abs, h]
      norm_num
    unfold g at h'
    rw [← hc1, ← hc2, ← hc3, ← hc4] at h'
    have e : (c1 * c2 + c3 * c4) ^ 2 = 4 * ((c1 * c2 + c3 * c4) / 2) ^ 2 := by ring
    rw [e, h']
    norm_num
  obtain ⟨e1, e2, e3, e4⟩ := four_cos c1 c2 c3 c4 b1 b2 b3 b4 hsq
  have sin_zero_of : ∀ x : ℝ, cos x ^ 2 = 1 → sin x = 0 := by
    intro x hx
    have := sin_sq_add_cos_sq x
    have h0 : sin x ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff (by norm_num) |>.mp h0
  have s2 : sin (2 * s) = 0 := sin_zero_of _ (by rw [← hc1]; exact e1)
  have s3 : sin (3 * s) = 0 := sin_zero_of _ (by rw [← hc3]; exact e3)
  have t3 : sin (3 * t) = 0 := sin_zero_of _ (by rw [← hc2]; exact e2)
  have t2 : sin (2 * t) = 0 := sin_zero_of _ (by rw [← hc4]; exact e4)
  have ss : sin s = 0 := by
    have : sin s = sin (3 * s - 2 * s) := by ring_nf
    rw [this, sin_sub, s2, s3]
    ring
  have st : sin t = 0 := by
    have : sin t = sin (3 * t - 2 * t) := by ring_nf
    rw [this, sin_sub, t2, t3]
    ring
  obtain ⟨k, hk⟩ := sin_eq_zero_iff.mp ss
  obtain ⟨j, hj⟩ := sin_eq_zero_iff.mp st
  have hs' := abs_le.mp hs
  have ht' := abs_le.mp ht
  have hk0 : k = 0 := by
    have h1 : (k : ℝ) * π ≤ π / 2 := by rw [hk]; exact hs'.2
    have h2 : -(π / 2) ≤ (k : ℝ) * π := by rw [hk]; exact hs'.1
    exact int_small k h1 h2
  have hs0 : s = 0 := by
    rw [← hk, hk0]
    simp
  refine ⟨hs0, ?_⟩
  have hj1 : j = 0 ∨ j = 1 ∨ j = -1 := by
    have h1 : (j : ℝ) * π ≤ π := by rw [hj]; exact ht'.2
    have h2 : -π ≤ (j : ℝ) * π := by rw [hj]; exact ht'.1
    exact int_small2 j h1 h2
  rcases hj1 with h0 | h1 | h1
  · rw [← hj, h0]
    simp
  · exfalso
    have htp : t = π := by rw [← hj, h1]; simp
    have hg : g s t = 0 := by
      unfold g
      rw [hs0, htp]
      have e5 : cos (3 * π) = -1 := by
        rw [show 3 * π = π + 2 * π by ring, cos_add_two_pi, cos_pi]
      rw [e5, cos_two_pi]
      simp
    rw [hg] at h
    norm_num at h
  · exfalso
    have htp : t = -π := by rw [← hj, h1]; simp
    have hg : g s t = 0 := by
      unfold g
      rw [hs0, htp]
      have e5 : cos (3 * -π) = -1 := by
        rw [show 3 * -π = -(π + 2 * π) by ring, cos_neg, cos_add_two_pi, cos_pi]
      have e6 : cos (2 * -π) = 1 := by
        rw [show 2 * -π = -(2 * π) by ring, cos_neg, cos_two_pi]
      rw [e5, e6]
      simp
    rw [hg] at h
    norm_num at h

theorem g_away (ρ : ℝ) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ s t : ℝ, |s| ≤ π / 2 → |t| ≤ π → (ρ ≤ |s| ∨ ρ ≤ |t|) →
      |g s t| ≤ q := by
  have hpi3 : (3:ℝ) < π := pi_gt_three
  obtain ⟨S, hS⟩ : ∃ S : Set (ℝ × ℝ), S = {p : ℝ × ℝ | |p.1| ≤ π / 2 ∧ |p.2| ≤ π ∧
      (ρ ≤ |p.1| ∨ ρ ≤ |p.2|)} := ⟨_, rfl⟩
  have hclosed : IsClosed S := by
    rw [hS]
    have c1 : IsClosed {p : ℝ × ℝ | |p.1| ≤ π / 2} :=
      isClosed_le (by fun_prop) continuous_const
    have c2 : IsClosed {p : ℝ × ℝ | |p.2| ≤ π} :=
      isClosed_le (by fun_prop) continuous_const
    have c3 : IsClosed {p : ℝ × ℝ | ρ ≤ |p.1|} :=
      isClosed_le continuous_const (by fun_prop)
    have c4 : IsClosed {p : ℝ × ℝ | ρ ≤ |p.2|} :=
      isClosed_le continuous_const (by fun_prop)
    exact c1.inter (c2.inter (c3.union c4))
  have hsub : S ⊆ Icc (-(π / 2)) (π / 2) ×ˢ Icc (-π) π := by
    rw [hS]
    intro p hp
    exact ⟨abs_le.mp hp.1, abs_le.mp hp.2.1⟩
  have hcomp : IsCompact S :=
    IsCompact.of_isClosed_subset (isCompact_Icc.prod isCompact_Icc) hclosed hsub
  have hne : S.Nonempty := by
    refine ⟨(ρ, 0), ?_⟩
    rw [hS]
    refine ⟨?_, ?_, Or.inl ?_⟩
    · simp only [abs_of_pos hρ0]
      linarith
    · simp only [abs_zero]
      linarith
    · simp only [abs_of_pos hρ0]
      exact le_refl ρ
  have hcont : ContinuousOn (fun p : ℝ × ℝ => |g p.1 p.2|) S := by
    apply continuousOn
    unfold g
    fun_prop
  obtain ⟨p0, hp0, hmax⟩ := hcomp.exists_isMaxOn hne hcont
  refine ⟨|g p0.1 p0.2|, abs_nonneg _, ?_, ?_⟩
  · rw [hS] at hp0
    obtain ⟨h1, h2, h3⟩ := hp0
    have hle := g_abs_le p0.1 p0.2
    rcases hle.eq_or_lt with heq | hlt
    · exfalso
      obtain ⟨z1, z2⟩ := g_peak p0.1 p0.2 h1 h2 heq
      rw [z1, z2, abs_zero] at h3
      rcases h3 with h3 | h3 <;> linarith
    · exact hlt
  · intro s t hs ht hst
    have hmem : (s, t) ∈ S := by
      rw [hS]
      exact ⟨hs, ht, hst⟩
    exact isMaxOn_iff.mp hmax (s, t) hmem

/-! ### Upper and lower bounds for the integral -/

theorem rho_facts (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 < sqrt η / 10 ∧ sqrt η / 10 ≤ 1 ∧ (sqrt η / 10) ^ 2 = η / 100 := by
  have h1 : 0 < sqrt η := sqrt_pos.mpr hη0
  have h2 : sqrt η ≤ 1 := by
    rw [show (1:ℝ) = sqrt 1 by simp]
    exact sqrt_le_sqrt hη1
  have h3 : sqrt η ^ 2 = η := sq_sqrt hη0.le
  refine ⟨by positivity, by linarith, ?_⟩
  rw [div_pow, h3]
  norm_num

theorem sq_le_of_abs_le (x ρ : ℝ) (h : |x| ≤ ρ) : x ^ 2 ≤ ρ ^ 2 := by
  have h0 : 0 ≤ |x| := abs_nonneg x
  have := mul_le_mul h h h0 (le_trans h0 h)
  rw [← sq_abs]
  nlinarith

theorem exp_pow_eq (c r : ℝ) (n : ℕ) :
    exp (-c * r) ^ (2 * n) = exp (-(2 * (n : ℝ) * c) * r) := by
  rw [← exp_nat_mul]
  congr 1
  push_cast
  ring

theorem pointwise_upper (η q : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (hq0 : 0 ≤ q)
    (hq : ∀ s t : ℝ, |s| ≤ π / 2 → |t| ≤ π → (sqrt η / 10 ≤ |s| ∨ sqrt η / 10 ≤ |t|) →
      |g s t| ≤ q)
    (n : ℕ) (s t : ℝ) (hs : |s| ≤ π / 2) (ht : |t| ≤ π) :
    (g s t) ^ (2 * n)
      ≤ exp (-(2 * (n : ℝ) * (13 / 4 - η)) * (s ^ 2 + t ^ 2)) + q ^ (2 * n) := by
  obtain ⟨hρ0, hρ1, hρ2⟩ := rho_facts η hη0 hη1
  have hexp : 0 ≤ exp (-(2 * (n : ℝ) * (13 / 4 - η)) * (s ^ 2 + t ^ 2)) := (exp_pos _).le
  have hqn : 0 ≤ q ^ (2 * n) := pow_nonneg hq0 _
  by_cases h : |s| ≤ sqrt η / 10 ∧ |t| ≤ sqrt η / 10
  · have hs2 : s ^ 2 ≤ η / 100 := by
      rw [← hρ2]
      exact sq_le_of_abs_le s _ h.1
    have ht2 : t ^ 2 ≤ η / 100 := by
      rw [← hρ2]
      exact sq_le_of_abs_le t _ h.2
    obtain ⟨hl, hu⟩ := g_local η s t hη0 hη1 hs2 ht2
    have hg0 : 0 ≤ g s t := le_trans (exp_pos _).le hl
    have hpow := pow_le_pow_left₀ hg0 hu (2 * n)
    rw [exp_pow_eq] at hpow
    linarith
  · have h' : sqrt η / 10 ≤ |s| ∨ sqrt η / 10 ≤ |t| := by
      by_contra hc
      apply h
      constructor
      · by_contra h1
        exact hc (Or.inl (not_le.mp h1).le)
      · by_contra h1
        exact hc (Or.inr (not_le.mp h1).le)
    have hb := hq s t hs ht h'
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hb (2 * n)
    rw [(even_two_mul n).pow_abs] at hpow
    linarith

theorem J_upper (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ n : ℕ, 1 ≤ n →
      ∫ s in (-(π / 2))..(π / 2), K n s
        ≤ π / (2 * (n : ℝ) * (13 / 4 - η)) + 2 * π ^ 2 * q ^ (2 * n) := by
  obtain ⟨hρ0, hρ1, hρ2⟩ := rho_facts η hη0 hη1
  obtain ⟨q, hq0, hq1, hq⟩ := g_away (sqrt η / 10) hρ0 hρ1
  refine ⟨q, hq0, hq1, ?_⟩
  intro n hn
  have hpi := pi_pos
  have hn' : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * (n : ℝ) * (13 / 4 - η) := ⟨_, rfl⟩
  have hb0 : 0 < b := by
    rw [hb]
    have : (0:ℝ) < 13 / 4 - η := by linarith
    positivity
  have hqn : 0 ≤ q ^ (2 * n) := pow_nonneg hq0 _
  have hsq0 : 0 ≤ sqrt (π / b) := sqrt_nonneg _
  -- bound of the inner integral
  have hK : ∀ s ∈ Icc (-(π / 2)) (π / 2),
      K n s ≤ exp (-b * s ^ 2) * sqrt (π / b) + 2 * π * q ^ (2 * n) := by
    intro s hs
    have hs' : |s| ≤ π / 2 := abs_le.mpr hs
    unfold K
    have h1 : ∫ t in (-π)..π, (g s t) ^ (2 * n)
        ≤ ∫ t in (-π)..π, (exp (-b * s ^ 2) * exp (-b * t ^ 2) + q ^ (2 * n)) := by
      apply integral_mono_on (by linarith)
      · apply intervalIntegrable
        unfold g
        fun_prop
      · apply intervalIntegrable
        fun_prop
      · intro t ht
        have ht' : |t| ≤ π := abs_le.mpr ht
        have h := pointwise_upper η q hη0 hη1 hq0 hq n s t hs' ht'
        rw [← hb] at h
        have e : exp (-b * (s ^ 2 + t ^ 2)) = exp (-b * s ^ 2) * exp (-b * t ^ 2) := by
          rw [← exp_add]
          congr 1
          ring
        rw [e] at h
        exact h
    have h2 : ∫ t in (-π)..π, (exp (-b * s ^ 2) * exp (-b * t ^ 2) + q ^ (2 * n))
        = exp (-b * s ^ 2) * (∫ t in (-π)..π, exp (-b * t ^ 2)) + 2 * π * q ^ (2 * n) := by
      rw [integral_add, integral_const_mul,
        integral_const, smul_eq_mul]
      · ring
      · apply intervalIntegrable
        fun_prop
      · apply intervalIntegrable
        fun_prop
    have h3 := gauss_le b hb0 (-π) π (by linarith)
    have h4 : exp (-b * s ^ 2) * (∫ t in (-π)..π, exp (-b * t ^ 2))
        ≤ exp (-b * s ^ 2) * sqrt (π / b) := mul_le_mul_of_nonneg_left h3 (exp_pos _).le
    linarith
  have h5 : ∫ s in (-(π / 2))..(π / 2), K n s
      ≤ ∫ s in (-(π / 2))..(π / 2), (exp (-b * s ^ 2) * sqrt (π / b) + 2 * π * q ^ (2 * n)) := by
    apply integral_mono_on (by linarith)
    · exact (K_cont n).intervalIntegrable _ _
    · apply intervalIntegrable
      fun_prop
    · exact hK
  have h6 : ∫ s in (-(π / 2))..(π / 2), (exp (-b * s ^ 2) * sqrt (π / b) + 2 * π * q ^ (2 * n))
      = (∫ s in (-(π / 2))..(π / 2), exp (-b * s ^ 2)) * sqrt (π / b)
        + π * (2 * π * q ^ (2 * n)) := by
    rw [integral_add, integral_mul_const,
      integral_const, smul_eq_mul]
    · ring
    · apply intervalIntegrable
      fun_prop
    · apply intervalIntegrable
      fun_prop
  have h7 := gauss_le b hb0 (-(π / 2)) (π / 2) (by linarith)
  have h8 : (∫ s in (-(π / 2))..(π / 2), exp (-b * s ^ 2)) * sqrt (π / b)
      ≤ sqrt (π / b) * sqrt (π / b) := mul_le_mul_of_nonneg_right h7 hsq0
  have h9 : sqrt (π / b) * sqrt (π / b) = π / b := mul_self_sqrt (by positivity)
  rw [← hb]
  have h10 : π * (2 * π * q ^ (2 * n)) = 2 * π ^ 2 * q ^ (2 * n) := by ring
  linarith

theorem J_lower (η : ℝ) (hη0 : 0 < η) (hη1 : η ≤ 1) (n : ℕ) :
    (∫ x in (-(sqrt η / 10))..(sqrt η / 10), exp (-(2 * (n : ℝ) * (13 / 4 + η)) * x ^ 2)) ^ 2
      ≤ ∫ s in (-(π / 2))..(π / 2), K n s := by
  obtain ⟨hρ0, hρ1, hρ2⟩ := rho_facts η hη0 hη1
  have hpi3 : (3:ℝ) < π := pi_gt_three
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℝ, ρ = sqrt η / 10 := ⟨_, rfl⟩
  rw [← hρ] at hρ0 hρ1 hρ2 ⊢
  obtain ⟨b, hb⟩ : ∃ b : ℝ, b = 2 * (n : ℝ) * (13 / 4 + η) := ⟨_, rfl⟩
  rw [← hb]
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∫ t in (-ρ)..ρ, exp (-b * t ^ 2) := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := by
    rw [hG]
    apply integral_nonneg (by linarith)
    intro t _
    exact (exp_pos _).le
  rw [← hG]
  -- inner integral
  have hK : ∀ s ∈ Icc (-ρ) ρ, exp (-b * s ^ 2) * G ≤ K n s := by
    intro s hs
    have hs2 : s ^ 2 ≤ η / 100 := by
      rw [← hρ2]
      exact sq_le_of_abs_le s ρ (abs_le.mpr hs)
    unfold K
    have h1 : ∫ t in (-ρ)..ρ, (g s t) ^ (2 * n) ≤ ∫ t in (-π)..π, (g s t) ^ (2 * n) := by
      apply integral_mono_interval (by linarith) (by linarith) (by linarith)
      · apply Eventually.of_forall
        intro t
        simp only [Pi.zero_apply]
        rw [pow_mul]
        positivity
      · apply intervalIntegrable
        unfold g
        fun_prop
    have h2 : ∫ t in (-ρ)..ρ, exp (-b * s ^ 2) * exp (-b * t ^ 2)
        ≤ ∫ t in (-ρ)..ρ, (g s t) ^ (2 * n) := by
      apply integral_mono_on (by linarith)
      · apply intervalIntegrable
        fun_prop
      · apply intervalIntegrable
        unfold g
        fun_prop
      · intro t ht
        have ht2 : t ^ 2 ≤ η / 100 := by
          rw [← hρ2]
          exact sq_le_of_abs_le t ρ (abs_le.mpr ht)
        obtain ⟨hl, hu⟩ := g_local η s t hη0 hη1 hs2 ht2
        have hpow := pow_le_pow_left₀ (exp_pos _).le hl (2 * n)
        rw [exp_pow_eq, ← hb] at hpow
        have e : exp (-b * (s ^ 2 + t ^ 2)) = exp (-b * s ^ 2) * exp (-b * t ^ 2) := by
          rw [← exp_add]
          congr 1
          ring
        rw [e] at hpow
        exact hpow
    have h3 : ∫ t in (-ρ)..ρ, exp (-b * s ^ 2) * exp (-b * t ^ 2) = exp (-b * s ^ 2) * G := by
      rw [integral_const_mul, hG]
    linarith
  have h4 : ∫ s in (-ρ)..ρ, K n s ≤ ∫ s in (-(π / 2))..(π / 2), K n s := by
    apply integral_mono_interval (by linarith) (by linarith) (by linarith)
    · apply Eventually.of_forall
      intro s
      exact K_nonneg n s
    · exact (K_cont n).intervalIntegrable _ _
  have h5 : ∫ s in (-ρ)..ρ, exp (-b * s ^ 2) * G ≤ ∫ s in (-ρ)..ρ, K n s := by
    apply integral_mono_on (by linarith)
    · apply intervalIntegrable
      fun_prop
    · exact (K_cont n).intervalIntegrable _ _
    · exact hK
  have h6 : ∫ s in (-ρ)..ρ, exp (-b * s ^ 2) * G = G ^ 2 := by
    rw [integral_mul_const, ← hG]
    ring
  linarith

/-! ### The limit -/

theorem J_tendsto :
    Tendsto (fun n : ℕ => (n : ℝ) * ∫ s in (-(π / 2))..(π / 2), K n s) atTop
      (nhds (2 * π / 13)) := by
  have hpi := pi_pos
  rw [tendsto_order]
  constructor
  · -- lower bound
    intro c hc
    obtain ⟨c', hc'⟩ : ∃ c' : ℝ, c' = max c (π / 13) := ⟨_, rfl⟩
    have hc1 : c ≤ c' := by rw [hc']; exact le_max_left _ _
    have hc2 : 0 < c' := by
      rw [hc']
      exact lt_of_lt_of_le (by positivity) (le_max_right _ _)
    have hc3 : c' < 2 * π / 13 := by
      rw [hc']
      exact max_lt hc (by linarith)
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = π / (2 * c') - 13 / 4 := ⟨_, rfl⟩
    have hΔ0 : 0 < Δ := by
      rw [hΔ, sub_pos, lt_div_iff₀ (by positivity)]
      linarith
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (Δ / 2) := ⟨_, rfl⟩
    have hη0 : 0 < η := by
      rw [hη]
      exact lt_min one_pos (by positivity)
    have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
    have hη2 : η ≤ Δ / 2 := by rw [hη]; exact min_le_right _ _
    have hlimval : c' < π / (2 * (13 / 4 + η)) := by
      rw [lt_div_iff₀ (by positivity)]
      have h1 : 13 / 4 + η < π / (2 * c') := by rw [hΔ] at hη2; linarith
      have h2 : (13 / 4 + η) * (2 * c') < π := by
        rw [lt_div_iff₀ (by positivity)] at h1
        exact h1
      linarith
    obtain ⟨hρ0, -, -⟩ := rho_facts η hη0 hη1
    have hg := gauss_limit (13 / 4 + η) (sqrt η / 10) (by positivity) hρ0
    have hev := hg.eventually (lt_mem_nhds hlimval)
    filter_upwards [hev] with n hn
    have hJ := J_lower η hη0 hη1 n
    have hn0 : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
    have := mul_le_mul_of_nonneg_left hJ hn0
    linarith
  · -- upper bound
    intro c hc
    have hc0 : 0 < c := lt_trans (by positivity) hc
    obtain ⟨Δ, hΔ⟩ : ∃ Δ : ℝ, Δ = 13 / 4 - π / (2 * c) := ⟨_, rfl⟩
    have hΔ0 : 0 < Δ := by
      rw [hΔ, sub_pos, div_lt_iff₀ (by positivity)]
      linarith
    obtain ⟨η, hη⟩ : ∃ η : ℝ, η = min 1 (Δ / 2) := ⟨_, rfl⟩
    have hη0 : 0 < η := by
      rw [hη]
      exact lt_min one_pos (by positivity)
    have hη1 : η ≤ 1 := by rw [hη]; exact min_le_left _ _
    have hη2 : η ≤ Δ / 2 := by rw [hη]; exact min_le_right _ _
    have hpos : (0:ℝ) < 13 / 4 - η := by linarith
    have hlimval : π / (2 * (13 / 4 - η)) < c := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : π / (2 * c) < 13 / 4 - η := by rw [hΔ] at hη2; linarith
      rw [div_lt_iff₀ (by positivity)] at h1
      linarith
    obtain ⟨q, hq0, hq1, hq⟩ := J_upper η hη0 hη1
    have hq2 : |q ^ 2| < 1 := by
      rw [abs_of_nonneg (by positivity)]
      nlinarith
    have hgeo := tendsto_self_mul_const_pow_of_abs_lt_one hq2
    have hU : Tendsto
        (fun n : ℕ => π / (2 * (13 / 4 - η)) + 2 * π ^ 2 * ((n : ℝ) * (q ^ 2) ^ n))
        atTop (nhds (π / (2 * (13 / 4 - η)) + 2 * π ^ 2 * 0)) :=
      (hgeo.const_mul (2 * π ^ 2)).const_add _
    rw [mul_zero, add_zero] at hU
    have hev := hU.eventually (gt_mem_nhds hlimval)
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hJ := hq n hn1
    have hn' : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hn0 : (0:ℝ) < (n : ℝ) := by linarith
    have h1 := mul_le_mul_of_nonneg_left hJ hn0.le
    have e : (n : ℝ) * (π / (2 * (n : ℝ) * (13 / 4 - η)) + 2 * π ^ 2 * q ^ (2 * n))
        = π / (2 * (13 / 4 - η)) + 2 * π ^ 2 * ((n : ℝ) * (q ^ 2) ^ n) := by
      rw [pow_mul]
      field_simp
    rw [e] at h1
    linarith

end A254459

theorem OMA.solution : type_of% @OMA.S_oeis_a254459.main := by
  apply Asymptotics.isEquivalent_of_tendsto_one
  have hpi := Real.pi_pos
  have h := A254459.J_tendsto.const_mul (13 / (2 * Real.pi))
  have e : 13 / (2 * Real.pi) * (2 * Real.pi / 13) = 1 := by
    field_simp
  rw [e] at h
  refine h.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have hn' : (1:ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : (n : ℝ) ≠ 0 := by linarith
  have hI := A254459.a_integral n
  have hK : ∫ s in (-Real.pi)..Real.pi, ∫ t in (-Real.pi)..Real.pi, (A254459.g s t) ^ (2 * n)
      = ∫ s in (-Real.pi)..Real.pi, A254459.K n s := rfl
  rw [hK, A254459.I_eq] at hI
  have h64 : (0:ℝ) < 64 ^ n := by positivity
  have ha : (OMA.S_oeis_a254459.a n : ℝ)
      = 64 ^ n * (∫ s in (-(Real.pi / 2))..(Real.pi / 2), A254459.K n s) / (2 * Real.pi ^ 2) := by
    field_simp
    linarith
  simp only [Pi.div_apply]
  rw [ha]
  field_simp
