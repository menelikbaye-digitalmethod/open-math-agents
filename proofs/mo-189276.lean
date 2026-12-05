import OMAStatements.S_mo_189276

/-!
# Failure of an L^p second-derivative estimate from Δ_p u and u

For `p > 2` and `s ≥ 1`, the polynomial family `u_n(x) = n^(-γ) * (x^n - x)`
with `1 + 1/(2(p-1)) < γ < 2 - 1/p` vanishes at `0` and `1` and satisfies
`‖u_n‖_{L^s} ≤ n^(-γ) → 0`, `‖Δ_p u_n‖_{L^2} ≤ (p-1) * n^(p - 1/2 - (p-1)γ) → 0`,
while `‖u_n''‖_{L^p} ≥ (2 * p^(1/p))⁻¹ * n^(2 - 1/p - γ) → ∞`.
-/

open MeasureTheory Filter
open scoped Topology

namespace OMA.P_mo_189276

private lemma hasDerivAt_abs_rpow_mul_self {p t : ℝ} (hp : 2 < p) :
    HasDerivAt (fun y : ℝ => |y| ^ (p - 2) * y) ((p - 1) * |t| ^ (p - 2)) t := by
  have hp2 : 0 < p - 2 := by linarith
  rcases lt_trichotomy t 0 with hlt | rfl | hgt
  · have hfn : (fun y : ℝ => |y| ^ (p - 2) * y) =ᶠ[𝓝 t] fun y => -((-y) ^ (p - 1)) := by
      filter_upwards [eventually_lt_nhds hlt] with y hy
      rw [abs_of_neg hy, show (-y) ^ (p - 2) * y = -((-y) ^ (p - 2) * (-y)) by ring,
        ← Real.rpow_add_one (neg_pos.mpr hy).ne', show p - 2 + 1 = p - 1 by ring]
    have hd := ((hasDerivAt_id t).neg.rpow_const (p := p - 1) (Or.inl (neg_pos.mpr hlt).ne')).neg
    refine (hd.congr_of_eventuallyEq hfn).congr_deriv ?_
    dsimp only [Pi.neg_apply, id_eq]
    rw [abs_of_neg hlt, show p - 1 - 1 = p - 2 by ring]; ring
  · rw [abs_zero, Real.zero_rpow hp2.ne', mul_zero, hasDerivAt_iff_tendsto_slope]
    have hcont : Continuous fun y : ℝ => |y| ^ (p - 2) :=
      continuous_abs.rpow_const fun _ => Or.inr hp2.le
    have ht0 : Tendsto (fun y : ℝ => |y| ^ (p - 2)) (𝓝 0) (𝓝 0) := by
      simpa [Real.zero_rpow hp2.ne'] using hcont.tendsto 0
    refine (ht0.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y (hy : y ≠ 0)
    simp only [slope_def_module, sub_zero, abs_zero, Real.zero_rpow hp2.ne', mul_zero, smul_eq_mul]
    rw [mul_left_comm, inv_mul_cancel₀ hy, mul_one]
  · have hfn : (fun y : ℝ => |y| ^ (p - 2) * y) =ᶠ[𝓝 t] fun y => y ^ (p - 1) := by
      filter_upwards [eventually_gt_nhds hgt] with y hy
      rw [abs_of_pos hy, ← Real.rpow_add_one hy.ne', show p - 2 + 1 = p - 1 by ring]
    have hd := Real.hasDerivAt_rpow_const (x := t) (p := p - 1) (Or.inl hgt.ne')
    refine (hd.congr_of_eventuallyEq hfn).congr_deriv ?_
    rw [abs_of_pos hgt, show p - 1 - 1 = p - 2 by ring]

private lemma rpow_inv_le {I B q : ℝ} (hq : 0 < q) (hI : 0 ≤ I) (hB : 0 ≤ B)
    (hle : I ≤ B ^ q) : I ^ (1 / q) ≤ B := by
  calc I ^ (1 / q) ≤ (B ^ q) ^ (1 / q) := Real.rpow_le_rpow hI hle (by positivity)
    _ = B := by rw [← Real.rpow_mul hB, mul_one_div_cancel hq.ne', Real.rpow_one]

end OMA.P_mo_189276

open MeasureTheory Filter OMA.P_mo_189276 in
open scoped Topology in
theorem OMA.solution : type_of% @OMA.S_mo_189276.main := by
  intro p s hp hs M ε hM hε
  have hp1 : 0 < p - 1 := by linarith
  have hp2 : 0 < p - 2 := by linarith
  have hp0 : 0 < p := by linarith
  let a : ℝ := 1 + 1 / (2 * (p - 1))
  let b : ℝ := 2 - 1 / p
  have hab : a < b := by
    have hdiff : b - a = (2 * p - 1) * (p - 2) / (2 * p * (p - 1)) := by
      dsimp only [a, b]; field_simp [hp0.ne', hp1.ne']; ring
    have h2p : 0 < 2 * p - 1 := by linarith
    have : 0 < b - a := by rw [hdiff]; positivity
    linarith
  let γ : ℝ := (a + b) / 2
  have hγ_pos : 0 < γ := by
    have : 1 < a := by dsimp only [a]; linarith [div_pos one_pos (mul_pos two_pos hp1)]
    dsimp only [γ]; linarith
  have hα_pos : 0 < b - γ := by dsimp only [γ]; linarith
  have hβ_pos : 0 < (p - 1) * γ - (p - 1 / 2) := by
    have ha : (p - 1) * a = p - 1 / 2 := by dsimp only [a]; field_simp [hp1.ne']; ring
    have hγa : a < γ := by dsimp only [γ]; linarith
    nlinarith
  have ht_Δ : Tendsto (fun n : ℕ => (p - 1) * (n : ℝ) ^ (-((p - 1) * γ - (p - 1 / 2)))) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hβ_pos).comp tendsto_natCast_atTop_atTop).const_mul (p - 1)
  have ht_u : Tendsto (fun n : ℕ => (n : ℝ) ^ (-γ)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop hγ_pos).comp tendsto_natCast_atTop_atTop
  have ht_d2 : Tendsto (fun n : ℕ => (2 * p ^ (1 / p))⁻¹ * (n : ℝ) ^ (b - γ)) atTop atTop :=
    ((tendsto_rpow_atTop hα_pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ :=
    ((ht_Δ.eventually (Iio_mem_nhds hε)).and
      ((ht_u.eventually (Iio_mem_nhds hε)).and
        ((ht_d2.eventually (eventually_gt_atTop M)).and (eventually_ge_atTop 3)))).exists
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  let c : ℝ := (n : ℝ) ^ (-γ)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos hn_pos _
  let u : ℝ → ℝ := fun x => c * (x ^ n - x)
  have hu_cd : ContDiff ℝ ⊤ u := contDiff_const.mul ((contDiff_id.pow n).sub contDiff_id)
  have hdu : deriv u = fun x => c * ((n : ℝ) * x ^ (n - 1) - 1) :=
    funext fun x => (((hasDerivAt_pow n x).sub (hasDerivAt_id x)).const_mul c).deriv
  have hd2u : ∀ x : ℝ, HasDerivAt (deriv u) (c * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ (n - 2)) x := fun x => by
    rw [hdu]
    refine ((((hasDerivAt_pow (n - 1) x).const_mul (n : ℝ)).sub_const 1).const_mul c).congr_deriv ?_
    rw [show n - 1 - 1 = n - 2 by omega]; ring
  have hΔp : ∀ x : ℝ, deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x =
      (p - 1) * |c * ((n : ℝ) * x ^ (n - 1) - 1)| ^ (p - 2) *
        (c * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ (n - 2)) := fun x => by
    simpa [Function.comp_def, mul_assoc, hdu] using
      ((hasDerivAt_abs_rpow_mul_self (t := deriv u x) hp).comp x (hd2u x)).deriv
  refine ⟨u, hu_cd, by simp [u, zero_pow (by omega : n ≠ 0)], by simp [u], ?_, ?_, ?_⟩
  · let K : ℝ := (p - 1) * c ^ (p - 1) * (n : ℝ) ^ p
    have hK_pos : 0 < K := by positivity
    have hbd : ∀ x ∈ Set.Icc (0 : ℝ) 1,
        |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ) ≤
          K ^ 2 * x ^ (2 * (n - 2)) := by
      intro x ⟨hx0, hx1⟩
      rw [hΔp, Real.rpow_two]
      have h1 : |(n : ℝ) * x ^ (n - 1) - 1| ≤ n := by
        rw [abs_le]
        have : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
        constructor <;> nlinarith [pow_nonneg hx0 (n - 1), pow_le_one₀ hx0 hx1 (n := n - 1)]
      have h2 : |c * ((n : ℝ) * x ^ (n - 1) - 1)| ^ (p - 2) ≤ (c * n) ^ (p - 2) :=
        Real.rpow_le_rpow (abs_nonneg _)
          (by rw [abs_mul, abs_of_pos hc_pos]; exact mul_le_mul_of_nonneg_left h1 hc_pos.le) hp2.le
      have h3 : c * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ (n - 2) ≤ c * (n : ℝ) ^ 2 * x ^ (n - 2) := by
        have hnm : ((n - 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.sub_le n 1
        nlinarith [mul_nonneg (mul_pos hc_pos hn_pos).le (pow_nonneg hx0 (n - 2))]
      have h4 : |(p - 1) * |c * ((n : ℝ) * x ^ (n - 1) - 1)| ^ (p - 2) *
          (c * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ (n - 2))| ≤ K * x ^ (n - 2) := by
        have hd2_nn : 0 ≤ c * (n : ℝ) * ((n - 1 : ℕ) : ℝ) * x ^ (n - 2) := by positivity
        rw [abs_of_nonneg (by positivity)]
        calc _ ≤ (p - 1) * (c * n) ^ (p - 2) * (c * (n : ℝ) ^ 2 * x ^ (n - 2)) := by gcongr
          _ = K * x ^ (n - 2) := by
              rw [Real.mul_rpow hc_pos.le hn_pos.le]
              have hcp : c ^ (p - 2) * c = c ^ (p - 1) := by
                rw [← Real.rpow_add_one hc_pos.ne']; ring_nf
              have hnp : (n : ℝ) ^ (p - 2) * (n : ℝ) ^ 2 = (n : ℝ) ^ p := by
                rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]; ring_nf
              dsimp only [K]
              calc _ = (p - 1) * (c ^ (p - 2) * c) * ((n : ℝ) ^ (p - 2) * (n : ℝ) ^ 2) * x ^ (n - 2) := by ring
                _ = _ := by rw [hcp, hnp]
      calc _ ≤ (K * x ^ (n - 2)) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h4 2
        _ = K ^ 2 * x ^ (2 * (n - 2)) := by rw [mul_pow, ← pow_mul, mul_comm 2]
    have hint : IntervalIntegrable
        (fun x => |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) volume 0 1 := by
      have hcont : Continuous fun x => |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ) := by
        simp_rw [hΔp]
        have hbase : Continuous fun x : ℝ => |c * ((n : ℝ) * x ^ (n - 1) - 1)| ^ (p - 2) :=
          (continuous_abs.comp (by fun_prop)).rpow_const fun _ => Or.inr hp2.le
        exact (continuous_abs.comp ((continuous_const.mul hbase).mul (by fun_prop))).rpow_const
          fun _ => Or.inr zero_le_two
      exact hcont.continuousOn.intervalIntegrable
    have hm := intervalIntegral.integral_mono_on zero_le_one hint
      (((continuous_pow (2 * (n - 2))).const_mul (K ^ 2)).continuousOn.intervalIntegrable) hbd
    rw [intervalIntegral.integral_const_mul, integral_pow, one_pow,
      zero_pow (Nat.succ_ne_zero _), sub_zero] at hm
    have hinv : 1 / (((2 * (n - 2) : ℕ) : ℝ) + 1) ≤ (n : ℝ)⁻¹ := by
      rw [one_div]; exact inv_anti₀ hn_pos (by exact_mod_cast (by omega : n ≤ 2 * (n - 2) + 1))
    have hle : (∫ x in (0 : ℝ)..1,
        |deriv (fun t => |deriv u t| ^ (p - 2) * deriv u t) x| ^ (2 : ℝ)) ≤
        (K * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) := by
      have hrhs : (K * (n : ℝ) ^ (-(1 / 2 : ℝ))) ^ (2 : ℝ) = K ^ 2 * (n : ℝ)⁻¹ := by
        rw [Real.rpow_two, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2,
          ← Real.rpow_mul hn_pos.le]
        norm_num [Real.rpow_neg_one]
      rw [hrhs]
      exact hm.trans (mul_le_mul_of_nonneg_left hinv (sq_nonneg K))
    have hrpow := rpow_inv_le two_pos
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      (by positivity) hle
    have hKeq : K * (n : ℝ) ^ (-(1 / 2 : ℝ)) =
        (p - 1) * (n : ℝ) ^ (-((p - 1) * γ - (p - 1 / 2))) := by
      dsimp only [K, c]
      rw [← Real.rpow_mul hn_pos.le, mul_assoc, ← Real.rpow_add hn_pos, mul_assoc,
        ← Real.rpow_add hn_pos]
      congr 2; ring
    exact lt_of_le_of_lt (hKeq ▸ hrpow) hn1
  · have hbu : ∀ x ∈ Set.Icc (0 : ℝ) 1, |u x| ^ s ≤ c ^ s := fun x ⟨hx0, hx1⟩ =>
      Real.rpow_le_rpow (abs_nonneg _) (by
        rw [show u x = c * (x ^ n - x) from rfl, abs_mul, abs_of_pos hc_pos]
        exact mul_le_of_le_one_right hc_pos.le (abs_le.mpr ⟨by nlinarith [pow_nonneg hx0 n],
          by nlinarith [pow_le_one₀ hx0 hx1 (n := n)]⟩)) (by linarith)
    have hint : IntervalIntegrable (fun x => |u x| ^ s) volume 0 1 :=
      ((continuous_abs.comp hu_cd.continuous).rpow_const fun _ => Or.inr (by linarith)).continuousOn.intervalIntegrable
    have hle : (∫ x in (0 : ℝ)..1, |u x| ^ s) ≤ c ^ s := by
      simpa using intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hbu
    exact lt_of_le_of_lt (rpow_inv_le (by linarith)
      (intervalIntegral.integral_nonneg zero_le_one fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      hc_pos.le hle) hn2
  · let D : ℝ := c * (n : ℝ) * ((n - 1 : ℕ) : ℝ)
    have hD_pos : 0 < D := by
      have : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      positivity
    have heq : (∫ x in (0 : ℝ)..1, |deriv (deriv u) x| ^ p) =
        D ^ p / (p * ((n - 2 : ℕ) : ℝ) + 1) := by
      have hfn : Set.EqOn (fun x : ℝ => |deriv (deriv u) x| ^ p)
          (fun x => D ^ p * x ^ (p * ((n - 2 : ℕ) : ℝ))) (Set.uIcc 0 1) := fun x hx => by
        rw [Set.uIcc_of_le zero_le_one] at hx
        dsimp only
        rw [(hd2u x).deriv, abs_of_nonneg (mul_nonneg hD_pos.le (pow_nonneg hx.1 _)),
          Real.mul_rpow hD_pos.le (pow_nonneg hx.1 _), ← Real.rpow_natCast x (n - 2),
          ← Real.rpow_mul hx.1, mul_comm ((n - 2 : ℕ) : ℝ) p]
      rw [intervalIntegral.integral_congr hfn, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inl (by nlinarith [Nat.cast_nonneg (α := ℝ) (n - 2)])),
        Real.one_rpow, Real.zero_rpow (by positivity : p * ((n - 2 : ℕ) : ℝ) + 1 ≠ 0),
        sub_zero, mul_one_div]
    rw [heq, Real.div_rpow (Real.rpow_nonneg hD_pos.le _) (by positivity),
      ← Real.rpow_mul hD_pos.le, mul_one_div_cancel hp0.ne', Real.rpow_one]
    have hnum : c * (n : ℝ) ^ 2 / 2 ≤ D := by
      have hnm : (n : ℝ) ≤ 2 * ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * (n - 1))
      dsimp only [D]; nlinarith [mul_pos hc_pos hn_pos]
    have hden : (p * ((n - 2 : ℕ) : ℝ) + 1) ^ (1 / p) ≤ (p * (n : ℝ)) ^ (1 / p) := by
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num; nlinarith
    have hge : (2 * p ^ (1 / p))⁻¹ * (n : ℝ) ^ (b - γ) ≤
        D / (p * ((n - 2 : ℕ) : ℝ) + 1) ^ (1 / p) := by
      calc _ = (c * (n : ℝ) ^ 2 / 2) / (p * (n : ℝ)) ^ (1 / p) := by
            rw [Real.mul_rpow hp0.le hn_pos.le]
            dsimp only [c, b]
            have hpow : (n : ℝ) ^ (2 - 1 / p - γ) =
                (n : ℝ) ^ (-γ) * (n : ℝ) ^ 2 / (n : ℝ) ^ (1 / p) := by
              rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos, ← Real.rpow_sub hn_pos]
              congr 1; ring
            rw [hpow]; ring
        _ ≤ _ := div_le_div₀ hD_pos.le hnum (by positivity) hden
    exact lt_of_lt_of_le hn3 hge
