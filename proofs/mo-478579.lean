import OMAStatements.S_mo_478579

/-!
Constructive proof of `OMA.S_mo_478579.main`.

For any `d ≥ 1`, let `i0 := ⟨0, hd⟩`, `u(t) := t * log (1 + 1 / t^2)` (with `u(0) = 0`), and
`V(x) := ‖x‖^2 / 2 - ∫_0^{x_0} u(s) ds`.
1. `V` is differentiable with `∇V(x) = x - u(x_0) • e_0`, and `V(±(1/10) • e_0) < 0 = V(0)`,
   refuting convexity.
2. Since `|u| ≤ 2`, `V(x) ≥ ‖x‖^2 / 4 - 4`, so `exp (-V)` is bounded by `exp 4 * exp (-‖x‖^2 / 4)`,
   hence integrable on `ℝ^d`.
3. `V(x) ≥ -4` and `|V(x)| + ‖∇V(x)‖^2 ≤ 5 * (1 + ‖x‖^2)`.
4. `|u(x) - u(y)|^2 ≤ C_u * ψ((x - y)^2)` globally on `ℝ`, yielding
   `‖∇V(x) - ∇V(y)‖^2 ≤ C * ψ(‖x - y‖^2)` by monotonicity of `ψ` and `r ≤ ψ(r)` on `[0, ∞)`.
5. Near `0`, `(u(t) - u(0)) / t = log (1 + 1 / t^2) → ∞`, so `∇V` is not locally Lipschitz.
-/

namespace OMA.P_mo_478579

open OMA.S_mo_478579 MeasureTheory

private noncomputable def u (t : ℝ) : ℝ :=
  if t = 0 then 0 else t * Real.log (1 + 1 / t ^ 2)

private lemma u_zero : u 0 = 0 := if_pos rfl

private lemma u_neg (t : ℝ) : u (-t) = -u t := by
  by_cases ht : t = 0
  · subst ht; simp [u]
  · have hnt : -t ≠ 0 := neg_ne_zero.mpr ht
    dsimp [u]
    rw [if_neg hnt, if_neg ht]
    simp

private lemma u_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ u t := by
  by_cases h0 : t = 0
  · subst h0; simp [u]
  · dsimp [u]
    rw [if_neg h0]
    refine mul_nonneg ht (Real.log_nonneg ?_)
    have hpos : 0 ≤ 1 / t ^ 2 := by positivity
    linarith

private lemma u_abs_le_two (t : ℝ) : |u t| ≤ 2 := by
  suffices h : ∀ s : ℝ, 0 ≤ s → u s ≤ 2 by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg (u_nonneg ht)]
      exact h t ht
    · have hnt : 0 ≤ -t := neg_nonneg.mpr ht
      have heq : u t = -u (-t) := by rw [u_neg, neg_neg]
      rw [heq, abs_neg, abs_of_nonneg (u_nonneg hnt)]
      exact h (-t) hnt
  intro s hs
  by_cases h0 : s = 0
  · subst h0; simp [u]
  · have hs_pos : 0 < s := lt_of_le_of_ne hs (Ne.symm h0)
    dsimp [u]
    rw [if_neg h0]
    let y : ℝ := Real.sqrt (1 + 1 / s ^ 2)
    have hy_pos : 0 < y := Real.sqrt_pos.mpr (by positivity)
    have hy_sq : y ^ 2 = 1 + 1 / s ^ 2 := Real.sq_sqrt (by positivity)
    have hlog : Real.log (1 + 1 / s ^ 2) = 2 * Real.log y := by
      rw [← hy_sq, Real.log_pow]
      ring
    have hy_bd : y ≤ 1 + 1 / s := by
      rw [show y = Real.sqrt (1 + 1 / s ^ 2) from rfl, Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      have hsub : (1 + 1 / s) ^ 2 - (1 + 1 / s ^ 2) = 2 / s := by field_simp; ring
      have hpos : 0 ≤ 2 / s := by positivity
      linarith
    have hlog_bd : Real.log y ≤ 1 / s := by
      have h1 := Real.log_le_sub_one_of_pos hy_pos
      linarith
    calc s * Real.log (1 + 1 / s ^ 2)
        = s * (2 * Real.log y) := by rw [hlog]
      _ ≤ s * (2 * (1 / s)) := by nlinarith
      _ = 2 := by field_simp

private lemma u_abs_le_four_sqrt (t : ℝ) : |u t| ≤ 4 * Real.sqrt |t| := by
  suffices h : ∀ s : ℝ, 0 < s → u s ≤ 4 * Real.sqrt s by
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · have heq : u t = -u (-t) := by rw [u_neg, neg_neg]
      rw [heq, abs_neg, abs_of_nonneg (u_nonneg (by linarith)), abs_of_neg ht]
      exact h (-t) (by linarith)
    · simp [u]
    · rw [abs_of_nonneg (u_nonneg ht.le), abs_of_pos ht]
      exact h t ht
  intro s hs
  dsimp [u]
  rw [if_neg hs.ne']
  let z : ℝ := Real.sqrt (Real.sqrt (1 + 1 / s ^ 2))
  have hz_pos : 0 < z := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hz4 : z ^ 4 = 1 + 1 / s ^ 2 := by
    have h1 : z ^ 2 = Real.sqrt (1 + 1 / s ^ 2) := Real.sq_sqrt (Real.sqrt_nonneg _)
    calc z ^ 4 = (z ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (1 + 1 / s ^ 2)) ^ 2 := by rw [h1]
      _ = 1 + 1 / s ^ 2 := Real.sq_sqrt (by positivity)
  have hlog : Real.log (1 + 1 / s ^ 2) = 4 * Real.log z := by
    rw [← hz4, Real.log_pow]
    ring
  have hz_bd : z ≤ 1 + 1 / Real.sqrt s := by
    have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    have hrs_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have h4_le : 1 + 1 / s ^ 2 ≤ (1 + 1 / Real.sqrt s) ^ 4 := by
      have hpow4 : (1 / Real.sqrt s) ^ 4 = 1 / s ^ 2 := by
        calc (1 / Real.sqrt s) ^ 4 = 1 / ((Real.sqrt s) ^ 2) ^ 2 := by ring
          _ = 1 / s ^ 2 := by rw [hsq_s]
      have hexp : (1 + 1 / Real.sqrt s) ^ 4 =
          1 + 4 * (1 / Real.sqrt s) + 6 * (1 / Real.sqrt s) ^ 2 +
            4 * (1 / Real.sqrt s) ^ 3 + (1 / Real.sqrt s) ^ 4 := by ring
      have hrem : 0 ≤ 4 * (1 / Real.sqrt s) + 6 * (1 / Real.sqrt s) ^ 2 +
          4 * (1 / Real.sqrt s) ^ 3 := by positivity
      linarith
    have h2_le : Real.sqrt (1 + 1 / s ^ 2) ≤ (1 + 1 / Real.sqrt s) ^ 2 := by
      rw [Real.sqrt_le_iff]
      refine ⟨by positivity, ?_⟩
      calc 1 + 1 / s ^ 2 ≤ (1 + 1 / Real.sqrt s) ^ 4 := h4_le
        _ = ((1 + 1 / Real.sqrt s) ^ 2) ^ 2 := by ring
    rw [show z = Real.sqrt (Real.sqrt (1 + 1 / s ^ 2)) from rfl, Real.sqrt_le_iff]
    exact ⟨by positivity, h2_le⟩
  have hlog_bd : Real.log z ≤ 1 / Real.sqrt s := by
    have h1 := Real.log_le_sub_one_of_pos hz_pos
    linarith
  have hmul_eq : s * (4 * (1 / Real.sqrt s)) = 4 * Real.sqrt s := by
    have hrs_pos : 0 < Real.sqrt s := Real.sqrt_pos.mpr hs
    have hsq_s : Real.sqrt s ^ 2 = s := Real.sq_sqrt hs.le
    calc s * (4 * (1 / Real.sqrt s))
        = (Real.sqrt s) ^ 2 * (4 * (1 / Real.sqrt s)) := by rw [hsq_s]
      _ = 4 * Real.sqrt s := by field_simp
  calc s * Real.log (1 + 1 / s ^ 2)
      = s * (4 * Real.log z) := by rw [hlog]
    _ ≤ s * (4 * (1 / Real.sqrt s)) := by nlinarith
    _ = 4 * Real.sqrt s := hmul_eq

private lemma hasDerivAt_u {t : ℝ} (ht : t ≠ 0) :
    HasDerivAt u (Real.log (1 + 1 / t ^ 2) - 2 / (t ^ 2 + 1)) t := by
  have ht2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have harg_pos : 0 < 1 + 1 / t ^ 2 := by positivity
  have hinv : HasDerivAt (fun x : ℝ => 1 + 1 / x ^ 2) (-2 / t ^ 3) t := by
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h2 : HasDerivAt (fun x : ℝ => (x ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
      h1.inv ht2
    have h3 : HasDerivAt (fun x : ℝ => 1 + (x ^ 2)⁻¹) (-(2 * t) / (t ^ 2) ^ 2) t :=
      h2.const_add (1 : ℝ)
    have hfn : (fun x : ℝ => 1 + 1 / x ^ 2) = fun x : ℝ => 1 + (x ^ 2)⁻¹ := by
      funext x; simp [one_div]
    rw [hfn]
    convert h3 using 1
    field_simp
  have hlog : HasDerivAt (fun x : ℝ => Real.log (1 + 1 / x ^ 2))
      ((-2 / t ^ 3) / (1 + 1 / t ^ 2)) t :=
    hinv.log harg_pos.ne'
  have hmul : HasDerivAt (fun x : ℝ => x * Real.log (1 + 1 / x ^ 2))
      (1 * Real.log (1 + 1 / t ^ 2) + t * ((-2 / t ^ 3) / (1 + 1 / t ^ 2))) t :=
    (hasDerivAt_id t).mul hlog
  have hev : (fun x : ℝ => x * Real.log (1 + 1 / x ^ 2)) =ᶠ[nhds t] u := by
    filter_upwards [eventually_ne_nhds ht] with x hx
    dsimp [u]; rw [if_neg hx]
  have hu_deriv := hmul.congr_of_eventuallyEq hev.symm
  have ht2p : t ^ 2 + 1 ≠ 0 := by positivity
  have h1p : (1 + 1 / t ^ 2 : ℝ) ≠ 0 := by positivity
  have hrat : t * ((-2 / t ^ 3) / (1 + 1 / t ^ 2)) = -(2 / (t ^ 2 + 1)) := by
    field_simp
  have heq : 1 * Real.log (1 + 1 / t ^ 2) + t * ((-2 / t ^ 3) / (1 + 1 / t ^ 2)) =
      Real.log (1 + 1 / t ^ 2) - 2 / (t ^ 2 + 1) := by
    rw [one_mul, hrat, sub_eq_add_neg]
  rwa [← heq]

private lemma continuous_u : Continuous u := by
  rw [continuous_iff_continuousAt]
  intro t
  by_cases ht : t = 0
  · subst ht
    change Filter.Tendsto u (nhds 0) (nhds (u 0))
    rw [u_zero]
    have hlim : Filter.Tendsto (fun x : ℝ => 4 * Real.sqrt |x|) (nhds 0) (nhds 0) := by
      have hc : Continuous (fun x : ℝ => 4 * Real.sqrt |x|) :=
        continuous_const.mul (Real.continuous_sqrt.comp continuous_abs)
      simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto
    exact squeeze_zero_norm (fun x => by simpa [Real.norm_eq_abs] using u_abs_le_four_sqrt x) hlim
  · exact (hasDerivAt_u ht).continuousAt

private lemma alpha_pos : 0 < Real.exp (-(1 + Real.sqrt 2)) := Real.exp_pos _

private lemma alpha_lt_quarter : Real.exp (-(1 + Real.sqrt 2)) < 1 / 4 := by
  have hsq2 : 1 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ < Real.exp 1 * Real.exp 1 := by nlinarith
      _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
  have hexp_lt : (4 : ℝ) < Real.exp (1 + Real.sqrt 2) :=
    lt_trans hexp2 (Real.exp_lt_exp.mpr (by linarith))
  rw [Real.exp_neg]
  exact inv_lt_of_inv_lt₀ (by norm_num) (by linarith)

private lemma le_psi_self {r : ℝ} (hr : 0 ≤ r) : r ≤ psi r := by
  let α := Real.exp (-(1 + Real.sqrt 2))
  dsimp [psi]
  by_cases h0 : r ≤ 0
  · have : r = 0 := le_antisymm h0 hr
    subst this; simp
  · rw [if_neg h0]
    have hr_pos : 0 < r := lt_of_not_ge h0
    by_cases hα : r ≤ α
    · rw [if_pos hα]
      have hlog : Real.log r ≤ -(1 + Real.sqrt 2) := by
        calc Real.log r ≤ Real.log α := Real.log_le_log hr_pos hα
          _ = -(1 + Real.sqrt 2) := Real.log_exp _
      have hsq : 1 ≤ (Real.log r) ^ 2 := by
        have : Real.log r ≤ -1 := by linarith [Real.sqrt_nonneg 2]
        nlinarith
      exact le_mul_of_one_le_right hr hsq
    · rw [if_neg hα]
      have hlogα : Real.log α = -(1 + Real.sqrt 2) := Real.log_exp _
      have hα_pos : 0 < α := alpha_pos
      have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
      nlinarith

private lemma psi_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ psi r :=
  le_trans hr (le_psi_self hr)

private lemma psi_monotoneOn : MonotoneOn psi (Set.Ici 0) := by
  let α := Real.exp (-(1 + Real.sqrt 2))
  have hα_pos : 0 < α := alpha_pos
  have hmono_Ioc : MonotoneOn (fun r : ℝ => r * (Real.log r) ^ 2) (Set.Ioc 0 α) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 α)
    · refine ContinuousOn.mul continuousOn_id ((Real.continuousOn_log.mono ?_).pow 2)
      intro r hr; exact ne_of_gt hr.1
    · refine DifferentiableOn.mul differentiableOn_id ((DifferentiableOn.log differentiableOn_id ?_).pow 2)
      intro r hr; rw [interior_Ioc] at hr; exact ne_of_gt hr.1
    · intro r hr
      rw [interior_Ioc] at hr
      have hr_pos : 0 < r := hr.1
      have hd1 : HasDerivAt (fun x : ℝ => x * (Real.log x) ^ 2)
          (1 * (Real.log r) ^ 2 + r * (2 * Real.log r * r⁻¹)) r := by
        have hlog : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr_pos.ne'
        have hpow : HasDerivAt (fun x => (Real.log x) ^ 2) (2 * Real.log r * r⁻¹) r := by
          have hpow_raw := (hasDerivAt_pow 2 (Real.log r)).comp r hlog
          have hpow_eq : ((↑(2 : ℕ) : ℝ) * Real.log r ^ (2 - 1)) * r⁻¹ = 2 * Real.log r * r⁻¹ := by
            norm_num
          exact hpow_eq ▸ hpow_raw
        exact (hasDerivAt_id r).mul hpow
      rw [hd1.deriv]
      have heq : 1 * (Real.log r) ^ 2 + r * (2 * Real.log r * r⁻¹) =
          Real.log r * (Real.log r + 2) := by
        field_simp [hr_pos.ne']
      rw [heq]
      have hlog_le : Real.log r ≤ -(1 + Real.sqrt 2) := by
        calc Real.log r ≤ Real.log α := Real.log_le_log hr_pos hr.2.le
          _ = -(1 + Real.sqrt 2) := Real.log_exp _
      have hsq2 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
      nlinarith
  have hval_alpha : α * (Real.log α) ^ 2 = α - 2 * α * Real.log α := by
    have hlogα : Real.log α = -(1 + Real.sqrt 2) := Real.log_exp _
    rw [hlogα]
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    calc α * (-(1 + Real.sqrt 2)) ^ 2
        = α * (1 + 2 * Real.sqrt 2 + Real.sqrt 2 ^ 2) := by ring
      _ = α * (3 + 2 * Real.sqrt 2) := by rw [hsq2]; ring
      _ = α - 2 * α * (-(1 + Real.sqrt 2)) := by ring
  intro a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  by_cases ha0 : a = 0
  · subst ha0
    have hz : psi 0 = 0 := by simp [psi]
    rw [hz]
    exact psi_nonneg hb
  · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
    have hb_pos : 0 < b := lt_of_lt_of_le ha_pos hab
    by_cases ha_le : a ≤ α <;> by_cases hb_le : b ≤ α
    · have hpsi_a : psi a = a * (Real.log a) ^ 2 := by dsimp [psi]; rw [if_neg ha_pos.not_ge, if_pos ha_le]
      have hpsi_b : psi b = b * (Real.log b) ^ 2 := by dsimp [psi]; rw [if_neg hb_pos.not_ge, if_pos hb_le]
      rw [hpsi_a, hpsi_b]
      exact hmono_Ioc ⟨ha_pos, ha_le⟩ ⟨hb_pos, hb_le⟩ hab
    · have hpsi_a : psi a = a * (Real.log a) ^ 2 := by dsimp [psi]; rw [if_neg ha_pos.not_ge, if_pos ha_le]
      have hpsi_alpha : α * (Real.log α) ^ 2 = α - 2 * α * Real.log α := hval_alpha
      have h1 : a * (Real.log a) ^ 2 ≤ α * (Real.log α) ^ 2 :=
        hmono_Ioc ⟨ha_pos, ha_le⟩ ⟨hα_pos, le_rfl⟩ ha_le
      have hpsi_b : psi b = b - 2 * α * Real.log α := by dsimp [psi]; rw [if_neg hb_pos.not_ge, if_neg hb_le]
      rw [hpsi_a, hpsi_b]
      linarith
    · exact absurd (le_trans hab hb_le) ha_le
    · have hpsi_a : psi a = a - 2 * α * Real.log α := by dsimp [psi]; rw [if_neg ha_pos.not_ge, if_neg ha_le]
      have hpsi_b : psi b = b - 2 * α * Real.log α := by dsimp [psi]; rw [if_neg hb_pos.not_ge, if_neg hb_le]
      rw [hpsi_a, hpsi_b]
      linarith

private lemma u_small_abs_bound {h s : ℝ} (hh0 : 0 < h) (hh_half : h < 1 / 2)
    (hs0 : 0 ≤ s) (hs_le : s ≤ 2 * h) :
    |u s| ≤ 16 * h * |Real.log h| := by
  have hlog_neg : Real.log h < -Real.log 2 := by
    rw [← Real.log_inv]
    exact Real.log_lt_log hh0 (by linarith)
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog_abs : 1 / 2 < |Real.log h| := by
    rw [abs_of_neg (by linarith)]
    linarith
  by_cases hs_zero : s = 0
  · subst hs_zero
    rw [u_zero, abs_zero]
    positivity
  · have hs_pos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs_zero)
    have hs1 : s < 1 := by linarith
    rw [abs_of_nonneg (u_nonneg hs0)]
    dsimp [u]
    rw [if_neg hs_zero]
    have hlog_bd1 : Real.log (1 + 1 / s ^ 2) ≤ Real.log 2 + 2 * Real.log (1 / s) := by
      have hle2 : 1 + 1 / s ^ 2 ≤ 2 * (1 / s) ^ 2 := by
        have h1s : 1 ≤ (1 / s) ^ 2 := by
          have : 1 ≤ 1 / s := (one_le_div hs_pos).mpr hs1.le
          nlinarith
        have heq : 2 * (1 / s) ^ 2 = (1 / s) ^ 2 + 1 / s ^ 2 := by ring
        linarith
      calc Real.log (1 + 1 / s ^ 2)
          ≤ Real.log (2 * (1 / s) ^ 2) := Real.log_le_log (by positivity) hle2
        _ = Real.log 2 + Real.log ((1 / s) ^ 2) := Real.log_mul (by norm_num) (by positivity)
        _ = Real.log 2 + 2 * Real.log (1 / s) := by rw [Real.log_pow]; ring
    let z : ℝ := s / (2 * h)
    have hz_pos : 0 < z := by positivity
    have hz_le1 : z ≤ 1 := (div_le_one (by positivity)).mpr hs_le
    have hs_eq : s = z * (2 * h) := by dsimp [z]; field_simp
    have hlog_s : s * Real.log (1 / s) ≤ 2 * h * (1 + |Real.log h|) := by
      have h1s_eq : 1 / s = (1 / z) * (1 / (2 * h)) := by rw [hs_eq]; field_simp
      have hlog_split : Real.log (1 / s) = Real.log (1 / z) + Real.log (1 / (2 * h)) := by
        rw [h1s_eq, Real.log_mul (by positivity) (by positivity)]
      have hz_log : z * Real.log (1 / z) ≤ 1 := by
        have h := Real.log_le_sub_one_of_pos (show 0 < 1 / z by positivity)
        have hmul := mul_le_mul_of_nonneg_left h hz_pos.le
        have hzw : z * (1 / z - 1) = 1 - z := by field_simp
        linarith
      have h2h_log : Real.log (1 / (2 * h)) ≤ |Real.log h| := by
        have h2h_pos : 0 < 2 * h := by positivity
        have h1_lt : 1 / (2 * h) ≤ 1 / h := by
          exact one_div_le_one_div_of_le hh0 (by linarith)
        have hle := Real.log_le_log (by positivity) h1_lt
        rw [Real.log_div one_ne_zero hh0.ne', Real.log_one, zero_sub] at hle
        linarith [neg_le_abs (Real.log h)]
      have hz_nonneg_log : 0 ≤ Real.log (1 / (2 * h)) :=
        Real.log_nonneg ((one_le_div (by positivity)).mpr (by linarith))
      calc s * Real.log (1 / s)
          = 2 * h * (z * Real.log (1 / z)) + 2 * h * (z * Real.log (1 / (2 * h))) := by
            rw [hlog_split, hs_eq]; ring
        _ ≤ 2 * h * 1 + 2 * h * (1 * |Real.log h|) := by
            refine add_le_add (mul_le_mul_of_nonneg_left hz_log (by positivity)) ?_
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact mul_le_mul hz_le1 h2h_log hz_nonneg_log (by norm_num)
        _ = 2 * h * (1 + |Real.log h|) := by ring
    have hlog2_le : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    have hs_log2 : s * Real.log 2 ≤ 2 * h := by
      calc s * Real.log 2 ≤ (2 * h) * 1 := mul_le_mul hs_le hlog2_le (Real.log_nonneg (by norm_num)) (by positivity)
        _ = 2 * h := mul_one _
    calc s * Real.log (1 + 1 / s ^ 2)
        ≤ s * (Real.log 2 + 2 * Real.log (1 / s)) := mul_le_mul_of_nonneg_left hlog_bd1 hs0
      _ = s * Real.log 2 + 2 * (s * Real.log (1 / s)) := by ring
      _ ≤ 2 * h + 2 * (2 * h * (1 + |Real.log h|)) := by linarith
      _ = 6 * h + 4 * h * |Real.log h| := by ring
      _ ≤ 12 * h * |Real.log h| + 4 * h * |Real.log h| := by nlinarith
      _ = 16 * h * |Real.log h| := by ring

private lemma u_modulus (x y : ℝ) :
    (u x - u y) ^ 2 ≤ (256 / Real.exp (-(1 + Real.sqrt 2))) * psi ((x - y) ^ 2) := by
  let α := Real.exp (-(1 + Real.sqrt 2))
  have hα_pos : 0 < α := alpha_pos
  have hα_lt : α < 1 / 4 := alpha_lt_quarter
  let h : ℝ := |x - y|
  have hh_sq : (x - y) ^ 2 = h ^ 2 := (sq_abs (x - y)).symm
  rw [hh_sq]
  by_cases hh0 : h = 0
  · have hxy : x = y := eq_of_abs_sub_eq_zero hh0
    subst hxy
    simp [h, psi]
  · have hh_pos : 0 < h := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hh0)
    by_cases hh_big : α < h ^ 2
    · have hpsi_lb : α ≤ psi (h ^ 2) := by
        dsimp [psi]
        rw [if_neg (not_le_of_gt (sq_pos_of_pos hh_pos)), if_neg (not_le_of_gt hh_big)]
        have hlogα : Real.log α = -(1 + Real.sqrt 2) := Real.log_exp _
        have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
        nlinarith
      have hdiff_bd : |u x - u y| ≤ 4 := by
        calc |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
          _ ≤ 2 + 2 := add_le_add (u_abs_le_two x) (u_abs_le_two y)
          _ = 4 := by norm_num
      have hsq_bd : (u x - u y) ^ 2 ≤ 16 := by
        rw [← sq_abs]
        nlinarith [abs_nonneg (u x - u y)]
      calc (u x - u y) ^ 2 ≤ 16 := hsq_bd
        _ ≤ 256 := by norm_num
        _ = (256 / α) * α := by field_simp
        _ ≤ (256 / α) * psi (h ^ 2) := mul_le_mul_of_nonneg_left hpsi_lb (by positivity)
    · have hh_le : h ^ 2 ≤ α := le_of_not_gt hh_big
      have hh_half : h < 1 / 2 := by
        have hsq_lt : h ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
        nlinarith
      have hlog_neg : Real.log h < -Real.log 2 := by
        rw [← Real.log_inv]
        exact Real.log_lt_log hh_pos (by linarith)
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hlog_abs : 1 / 2 < |Real.log h| := by
        rw [abs_of_neg (by linarith)]
        linarith
      have hpsi_eq : psi (h ^ 2) = 4 * h ^ 2 * (Real.log h) ^ 2 := by
        dsimp [psi]
        rw [if_neg (not_le_of_gt (sq_pos_of_pos hh_pos)), if_pos hh_le, Real.log_pow]
        ring
      have hlin : |u x - u y| ≤ 32 * h * |Real.log h| := by
        by_cases hsmall : |x| ≤ h ∨ |y| ≤ h
        · have hxy_bd : |x| ≤ 2 * h ∧ |y| ≤ 2 * h := by
            rcases hsmall with hx | hy
            · refine ⟨by linarith, ?_⟩
              have := abs_sub_abs_le_abs_sub y x
              rw [abs_sub_comm] at this
              linarith
            · refine ⟨?_, by linarith⟩
              have := abs_sub_abs_le_abs_sub x y
              linarith
          have hx_bd : |u x| ≤ 16 * h * |Real.log h| := by
            have := u_small_abs_bound hh_pos hh_half (abs_nonneg x) hxy_bd.1
            rcases le_total 0 x with hx0 | hx0
            · rwa [abs_of_nonneg hx0] at this
            · have heq : |u (-x)| = |u x| := by rw [u_neg, abs_neg]
              rwa [abs_of_nonpos hx0, heq] at this
          have hy_bd : |u y| ≤ 16 * h * |Real.log h| := by
            have := u_small_abs_bound hh_pos hh_half (abs_nonneg y) hxy_bd.2
            rcases le_total 0 y with hy0 | hy0
            · rwa [abs_of_nonneg hy0] at this
            · have heq : |u (-y)| = |u y| := by rw [u_neg, abs_neg]
              rwa [abs_of_nonpos hy0, heq] at this
          calc |u x - u y| ≤ |u x| + |u y| := abs_sub _ _
            _ ≤ 16 * h * |Real.log h| + 16 * h * |Real.log h| := add_le_add hx_bd hy_bd
            _ = 32 * h * |Real.log h| := by ring
        · push Not at hsmall
          have hbig_x : h < |x| := hsmall.1
          have hbig_y : h < |y| := hsmall.2
          suffices hmvt : ∀ a b : ℝ, h < a → a < b → b - a = h →
              |u b - u a| ≤ 32 * h * |Real.log h| by
            rcases le_total 0 x with hx0 | hx0 <;> rcases le_total 0 y with hy0 | hy0
            · rcases lt_trichotomy x y with hlt | rfl | hgt
              · rw [abs_sub_comm]
                exact hmvt x y (by rwa [abs_of_nonneg hx0] at hbig_x) hlt
                  (by dsimp [h]; rw [abs_sub_comm, abs_of_pos (by linarith)])
              · simp; positivity
              · exact hmvt y x (by rwa [abs_of_nonneg hy0] at hbig_y) hgt
                  (by dsimp [h]; rw [abs_of_pos (by linarith)])
            · exfalso
              have hx1 : h < x := by rwa [abs_of_nonneg hx0] at hbig_x
              have hy1 : h < -y := by rwa [abs_of_nonpos hy0] at hbig_y
              have hxy1 : h = x - y := by dsimp [h]; rw [abs_of_nonneg (by linarith)]
              linarith
            · exfalso
              have hx1 : h < -x := by rwa [abs_of_nonpos hx0] at hbig_x
              have hy1 : h < y := by rwa [abs_of_nonneg hy0] at hbig_y
              have hxy1 : h = y - x := by dsimp [h]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]
              linarith
            · have heq : |u x - u y| = |u (-x) - u (-y)| := by
                rw [u_neg x, u_neg y, show -u x - -u y = -(u x - u y) by ring, abs_neg]
              rw [heq]
              rcases lt_trichotomy (-x) (-y) with hlt | heq' | hgt
              · rw [abs_sub_comm]
                exact hmvt (-x) (-y) (by rwa [abs_of_nonpos hx0] at hbig_x) hlt
                  (by dsimp [h]; rw [abs_of_nonneg (by linarith)]; ring)
              · have : x = y := by linarith
                subst this; simp; positivity
              · exact hmvt (-y) (-x) (by rwa [abs_of_nonpos hy0] at hbig_y) hgt
                  (by dsimp [h]; rw [abs_sub_comm, abs_of_nonneg (by linarith)]; ring)
          intro a b ha hab hba
          obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope u
            (fun t => Real.log (1 + 1 / t ^ 2) - 2 / (t ^ 2 + 1)) hab
            continuous_u.continuousOn fun t ht => hasDerivAt_u (by linarith [ht.1])
          have hc_gt : h < c := lt_trans ha hc.1
          have hlog_c : Real.log (1 + 1 / c ^ 2) ≤ 4 * |Real.log h| := by
            have hc2 : h ^ 2 < c ^ 2 := by nlinarith
            have hinv_le : 1 + 1 / c ^ 2 ≤ 2 / h ^ 2 := by
              have h1 : 1 / c ^ 2 ≤ 1 / h ^ 2 := one_div_le_one_div_of_le (sq_pos_of_pos hh_pos) hc2.le
              have h1h : 1 ≤ 1 / h ^ 2 := (one_le_div (sq_pos_of_pos hh_pos)).mpr (by nlinarith)
              linarith [show 2 / h ^ 2 = 1 / h ^ 2 + 1 / h ^ 2 by ring]
            have hlog_le : Real.log (1 + 1 / c ^ 2) ≤ Real.log (2 / h ^ 2) :=
              Real.log_le_log (by positivity) hinv_le
            have hlog_eq : Real.log (2 / h ^ 2) = Real.log 2 + 2 * |Real.log h| := by
              rw [Real.log_div (by norm_num) (pow_ne_zero 2 hh_pos.ne'), Real.log_pow,
                abs_of_neg (by linarith)]
              ring
            have hlog2_le : Real.log 2 ≤ 1 := by
              linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            linarith
          have hderiv_bd : |Real.log (1 + 1 / c ^ 2) - 2 / (c ^ 2 + 1)| ≤ 32 * |Real.log h| := by
            have h1 : 0 ≤ Real.log (1 + 1 / c ^ 2) := Real.log_nonneg (by linarith [show 0 ≤ 1 / c ^ 2 by positivity])
            have h2 : 0 ≤ 2 / (c ^ 2 + 1) := by positivity
            have h2_le : 2 / (c ^ 2 + 1) ≤ 2 := by
              have hden : (1 : ℝ) ≤ c ^ 2 + 1 := by nlinarith
              exact (div_le_iff₀ (by positivity)).mpr (by nlinarith)
            rw [abs_le]
            constructor <;> linarith
          have hdiff_eq : u b - u a = (Real.log (1 + 1 / c ^ 2) - 2 / (c ^ 2 + 1)) * h := by
            rw [hslope, ← hba, div_mul_cancel₀ _ (sub_ne_zero.mpr hab.ne')]
          rw [hdiff_eq, abs_mul, abs_of_pos hh_pos]
          linarith [mul_le_mul_of_nonneg_right hderiv_bd hh_pos.le]
      have hsq_lin : (u x - u y) ^ 2 ≤ 256 * psi (h ^ 2) := by
        rw [hpsi_eq, ← sq_abs (u x - u y)]
        have h2 : |u x - u y| ^ 2 ≤ (32 * h * |Real.log h|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hlin 2
        calc |u x - u y| ^ 2
            ≤ (32 * h * |Real.log h|) ^ 2 := h2
          _ = 256 * (4 * h ^ 2 * |Real.log h| ^ 2) := by ring
          _ = 256 * (4 * h ^ 2 * (Real.log h) ^ 2) := by rw [sq_abs (Real.log h)]
      have hα_one : 1 ≤ 1 / α := (one_le_div hα_pos).mpr (by linarith)
      calc (u x - u y) ^ 2 ≤ 256 * psi (h ^ 2) := hsq_lin
        _ ≤ (256 / α) * psi (h ^ 2) := by
          have := psi_nonneg (sq_nonneg h)
          have hmul : 256 ≤ 256 / α := by
            calc (256 : ℝ) = 256 * 1 := by ring
              _ ≤ 256 * (1 / α) := mul_le_mul_of_nonneg_left hα_one (by norm_num)
              _ = 256 / α := by ring
          exact mul_le_mul_of_nonneg_right hmul this

private lemma integrable_exp_neg_mul_sq_pi :
    ∀ (d : ℕ) (b : ℝ), 0 < b →
      Integrable (fun x : Fin d → ℝ => Real.exp (-b * ∑ i : Fin d, (x i) ^ 2)) volume
  | 0, b, _ => by
      have h0 : (fun x : Fin 0 → ℝ => Real.exp (-b * ∑ i : Fin 0, (x i) ^ 2)) = fun _ => 1 := by
        funext x; simp
      rw [h0]
      exact integrable_const 1
  | n + 1, b, hb => by
      have ih := integrable_exp_neg_mul_sq_pi n b hb
      have h1 := integrable_exp_neg_mul_sq hb
      have hprod : Integrable (fun p : ℝ × (Fin n → ℝ) =>
          Real.exp (-b * p.1 ^ 2) * Real.exp (-b * ∑ i : Fin n, (p.2 i) ^ 2)) volume :=
        h1.mul_prod ih
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0
      have hcomp := (hmp.integrable_comp_emb e.measurableEmbedding).mpr hprod
      refine hcomp.congr (ae_of_all _ fun x => ?_)
      simp only [Function.comp_apply, MeasurableEquiv.piFinSuccAbove_apply,
        Fin.sum_univ_succ, mul_add, Real.exp_add]
      rfl

private lemma integrable_exp_neg_mul_sq_euclid {d : ℕ} {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) => Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hpi := integrable_exp_neg_mul_sq_pi d b hb
  have hmp := PiLp.volume_preserving_ofLp (Fin d)
  let eqv := (PiLp.homeomorph 2 (fun _ : Fin d => ℝ)).toMeasurableEquiv
  have hcomp := (hmp.integrable_comp_emb eqv.measurableEmbedding).mpr hpi
  refine hcomp.congr (ae_of_all _ fun x => ?_)
  dsimp only [Function.comp_apply]
  have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, (x.ofLp i) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq x]
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm]

private theorem proof_main : ∀ (d : ℕ), 0 < d →
    ∃ V : EuclideanSpace ℝ (Fin d) → ℝ,
      Differentiable ℝ V ∧
      ¬ ConvexOn ℝ Set.univ V ∧
      Integrable (fun x => Real.exp (-V x)) ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x, -C ≤ V x ∧ |V x| + ‖gradient V x‖ ^ 2 ≤ C * (1 + ‖x‖ ^ 2)) ∧
        (∀ x y, ‖gradient V x - gradient V y‖ ^ 2 ≤ C * psi (‖x - y‖ ^ 2))) ∧
      ¬ LocallyLipschitz (gradient V) := by
  intro d hd
  let i0 : Fin d := ⟨0, hd⟩
  let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single i0 1
  let V : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun x => ‖x‖ ^ 2 / 2 - ∫ s in (0 : ℝ)..(x.ofLp i0), u s
  have hgradV : ∀ x, HasGradientAt V (x - u (x.ofLp i0) • e0) x := by
    intro x
    have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / 2)
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) x) x := by
      have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2)
          (2 • (innerSL ℝ) x ∘SL ContinuousLinearMap.id ℝ _) x :=
        (hasFDerivAt_id x).norm_sq
      have h2 := h1.const_mul (1 / 2 : ℝ)
      have hfn : (fun y : EuclideanSpace ℝ (Fin d) => (1 / 2 : ℝ) * ‖y‖ ^ 2) =
          fun y : EuclideanSpace ℝ (Fin d) => ‖y‖ ^ 2 / 2 := funext fun y => by ring
      have hmap : ((1 / 2 : ℝ) • (2 • (innerSL ℝ) x ∘SL ContinuousLinearMap.id ℝ _)) =
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) x := by
        ext v; simp
      rw [← hfn, ← hmap]
      exact h2
    have hint_u : HasDerivAt (fun t : ℝ => ∫ s in (0 : ℝ)..t, u s) (u (x.ofLp i0)) (x.ofLp i0) :=
      intervalIntegral.integral_hasDerivAt_right
        (continuous_u.intervalIntegrable _ _) (continuous_u.stronglyMeasurableAtFilter _ _)
        continuous_u.continuousAt
    let proj0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj i0
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => y.ofLp i0) proj0 x := by
      have hfn : (⇑proj0) = fun y : EuclideanSpace ℝ (Fin d) => y.ofLp i0 := rfl
      rw [← hfn]
      exact proj0.hasFDerivAt
    have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) => ∫ s in (0 : ℝ)..(y.ofLp i0), u s)
        (u (x.ofLp i0) • proj0) x := by
      have hcomp' := hint_u.comp_hasFDerivAt x hproj
      exact hcomp'
    have hdual_e0 : (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) (u (x.ofLp i0) • e0) =
        u (x.ofLp i0) • proj0 := by
      ext v
      simp [e0, proj0, EuclideanSpace.inner_single_left]
    rw [hasGradientAt_iff_hasFDerivAt, map_sub, hdual_e0]
    exact hnorm.sub hcomp
  have hgrad_eq : ∀ x, gradient V x = x - u (x.ofLp i0) • e0 :=
    fun x => (hgradV x).gradient
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro x; exact (hgradV x).differentiableAt
  · intro hconv
    have hmid : ((1 / 2 : ℝ) • ((-(1 / 10 : ℝ)) • e0) + (1 / 2 : ℝ) • ((1 / 10 : ℝ) • e0)) = 0 := by
      ext i; simp [smul_smul]
    have hineq := hconv.2 (Set.mem_univ ((-(1 / 10 : ℝ)) • e0)) (Set.mem_univ ((1 / 10 : ℝ) • e0))
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    rw [hmid] at hineq
    have hV0 : V 0 = 0 := by
      dsimp [V]
      simp
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have he0_i0 : e0.ofLp i0 = 1 := by simp [e0]
    have hI_lb : (1 / 200 : ℝ) < ∫ s in (0 : ℝ)..(1 / 10), u s := by
      have hc : ∀ s ∈ Set.Icc (1 / 20 : ℝ) (1 / 10), (1 / 5 : ℝ) ≤ u s := fun s hs => by
        have hs_pos : 0 < s := by linarith [hs.1]
        have hs_le : s ≤ 1 / 10 := hs.2
        have h1s : (101 : ℝ) ≤ 1 + 1 / s ^ 2 := by
          have : s ^ 2 ≤ 1 / 100 := by nlinarith [hs.1, hs.2]
          have : 100 ≤ 1 / s ^ 2 := (le_div_iff₀ (sq_pos_of_pos hs_pos)).mpr (by linarith)
          linarith
        have hexp4 : Real.exp 4 < 101 := by
          have he1 : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
          calc Real.exp 4 = (Real.exp 1) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
            _ < 3 ^ 4 := pow_lt_pow_left₀ he1 (Real.exp_pos _).le (by norm_num)
            _ = 81 := by norm_num
            _ < 101 := by norm_num
        have hlog4 : (4 : ℝ) < Real.log (1 + 1 / s ^ 2) := by
          calc (4 : ℝ) = Real.log (Real.exp 4) := (Real.log_exp 4).symm
            _ < Real.log 101 := Real.log_lt_log (Real.exp_pos _) hexp4
            _ ≤ Real.log (1 + 1 / s ^ 2) := Real.log_le_log (by norm_num) h1s
        dsimp [u]
        rw [if_neg hs_pos.ne']
        nlinarith [hs.1]
      have h0_int : IntervalIntegrable u volume 0 (1 / 20) := continuous_u.intervalIntegrable _ _
      have h1_int : IntervalIntegrable u volume (1 / 20) (1 / 10) := continuous_u.intervalIntegrable _ _
      have hsplit := intervalIntegral.integral_add_adjacent_intervals h0_int h1_int
      have hfirst_nn : 0 ≤ ∫ s in (0 : ℝ)..(1 / 20), u s :=
        intervalIntegral.integral_nonneg (by norm_num) fun s hs => u_nonneg hs.1
      have hsec_lb : (1 / 100 : ℝ) ≤ ∫ s in (1 / 20 : ℝ)..(1 / 10), u s := by
        have hcon : IntervalIntegrable (fun _ : ℝ => (1 / 5 : ℝ)) volume (1 / 20) (1 / 10) :=
          intervalIntegrable_const
        have hmono := intervalIntegral.integral_mono_on (by norm_num) hcon h1_int hc
        have hval : ∫ _ in (1 / 20 : ℝ)..(1 / 10), (1 / 5 : ℝ) = 1 / 100 := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; norm_num
        linarith
      linarith
    have hV_pos_pt : V ((1 / 10 : ℝ) • e0) < 0 := by
      have hp_norm : ‖(1 / 10 : ℝ) • e0‖ = 1 / 10 := by
        rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonneg (by norm_num)]
      dsimp [V]
      rw [hp_norm, he0_i0, mul_one]
      linarith
    have hV_neg_pt : V ((-(1 / 10 : ℝ)) • e0) < 0 := by
      have hn_norm : ‖(-(1 / 10 : ℝ)) • e0‖ = 1 / 10 := by
        rw [norm_smul, he0_norm, mul_one, Real.norm_of_nonpos (by norm_num)]
        norm_num
      have hneg_int : ∫ s in (0 : ℝ)..(-(1 / 10)), u s = ∫ s in (0 : ℝ)..(1 / 10), u s := by
        have hcomp := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := (1 / 10 : ℝ)) u
        simp only [neg_zero] at hcomp
        have hsym := intervalIntegral.integral_symm (-(1 / 10 : ℝ)) 0 (f := u) (μ := volume)
        have hu_neg_int : ∫ x in (0 : ℝ)..(1 / 10), u (-x) = ∫ x in (0 : ℝ)..(1 / 10), -u x :=
          intervalIntegral.integral_congr fun x _ => u_neg x
        rw [hu_neg_int, intervalIntegral.integral_neg] at hcomp
        linarith [hcomp, hsym]
      dsimp [V]
      rw [hn_norm, he0_i0, mul_one, hneg_int]
      linarith
    dsimp [smul_eq_mul] at hineq
    linarith
  · have hV_lb : ∀ x, ‖x‖ ^ 2 / 4 - 4 ≤ V x := by
      intro x
      have hx0_bd : |x.ofLp i0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i0
      have hint_bd : ∫ s in (0 : ℝ)..(x.ofLp i0), u s ≤ 2 * ‖x‖ := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x.ofLp i0)
          (C := 2) (f := u) fun s _ => by simpa [Real.norm_eq_abs] using u_abs_le_two s
        rw [Real.norm_eq_abs, sub_zero] at hnorm
        exact le_trans (le_abs_self _) (le_trans hnorm (by nlinarith))
      have hsq : 0 ≤ (‖x‖ / 2 - 2) ^ 2 := sq_nonneg _
      dsimp [V]
      linarith
    have hgauss : Integrable (fun x : EuclideanSpace ℝ (Fin d) =>
        Real.exp 4 * Real.exp (-(1 / 4 : ℝ) * ‖x‖ ^ 2)) volume :=
      (integrable_exp_neg_mul_sq_euclid (by norm_num : (0 : ℝ) < 1 / 4)).const_mul _
    refine hgauss.mono' ?_ (ae_of_all _ fun x => ?_)
    · have hV_cont : Continuous V := by
        rw [continuous_iff_continuousAt]
        intro x; exact (hgradV x).continuousAt
      exact (Real.continuous_exp.comp hV_cont.neg).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith [hV_lb x])
  · let C_u : ℝ := 256 / Real.exp (-(1 + Real.sqrt 2))
    let C : ℝ := max 7 (2 + 2 * C_u)
    have hCu_pos : 0 < C_u := by positivity
    have hC_pos : 0 < C := by positivity
    refine ⟨C, hC_pos, ?_, ?_⟩
    · intro x
      have hx0_bd : |x.ofLp i0| ≤ ‖x‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x i0
      have hint_abs : |∫ s in (0 : ℝ)..(x.ofLp i0), u s| ≤ 2 * ‖x‖ := by
        have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := x.ofLp i0)
          (C := 2) (f := u) fun s _ => by simpa [Real.norm_eq_abs] using u_abs_le_two s
        rw [Real.norm_eq_abs, sub_zero] at hnorm
        exact le_trans hnorm (by nlinarith)
      have hV_lb : -4 ≤ V x := by
        have hsq : 0 ≤ (‖x‖ / 2 - 2) ^ 2 := sq_nonneg _
        dsimp [V]
        linarith [le_abs_self (∫ s in (0 : ℝ)..(x.ofLp i0), u s), sq_nonneg ‖x‖]
      have hV_abs : |V x| ≤ ‖x‖ ^ 2 / 2 + 2 * ‖x‖ := by
        dsimp [V]
        calc |‖x‖ ^ 2 / 2 - ∫ s in (0 : ℝ)..(x.ofLp i0), u s|
            ≤ |‖x‖ ^ 2 / 2| + |∫ s in (0 : ℝ)..(x.ofLp i0), u s| := abs_sub _ _
          _ ≤ ‖x‖ ^ 2 / 2 + 2 * ‖x‖ := by rw [abs_of_nonneg (by positivity)]; linarith
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      have hgrad_norm : ‖gradient V x‖ ≤ ‖x‖ + 2 := by
        rw [hgrad_eq x]
        calc ‖x - u (x.ofLp i0) • e0‖
            ≤ ‖x‖ + ‖u (x.ofLp i0) • e0‖ := norm_sub_le _ _
          _ = ‖x‖ + |u (x.ofLp i0)| * 1 := by rw [norm_smul, Real.norm_eq_abs, he0_norm]
          _ ≤ ‖x‖ + 2 := by linarith [u_abs_le_two (x.ofLp i0)]
      have hgrad_sq : ‖gradient V x‖ ^ 2 ≤ (‖x‖ + 2) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hgrad_norm 2
      have hC_ge7 : 7 ≤ C := le_max_left _ _
      refine ⟨by linarith, ?_⟩
      have hcomb : |V x| + ‖gradient V x‖ ^ 2 ≤ 7 * (1 + ‖x‖ ^ 2) := by
        have hq : 0 ≤ (‖x‖ - 1) ^ 2 := sq_nonneg _
        have hsqx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
        linarith
      have h1x : 0 ≤ 1 + ‖x‖ ^ 2 := by positivity
      linarith [mul_le_mul_of_nonneg_right hC_ge7 h1x]
    · intro x y
      rw [hgrad_eq x, hgrad_eq y]
      have heq : (x - u (x.ofLp i0) • e0) - (y - u (y.ofLp i0) • e0) =
          (x - y) - (u (x.ofLp i0) - u (y.ofLp i0)) • e0 := by
        rw [sub_smul]; abel
      rw [heq]
      have he0_norm : ‖e0‖ = 1 := by simp [e0]
      have htri : ‖(x - y) - (u (x.ofLp i0) - u (y.ofLp i0)) • e0‖ ≤
          ‖x - y‖ + |u (x.ofLp i0) - u (y.ofLp i0)| := by
        calc ‖(x - y) - (u (x.ofLp i0) - u (y.ofLp i0)) • e0‖
            ≤ ‖x - y‖ + ‖(u (x.ofLp i0) - u (y.ofLp i0)) • e0‖ := norm_sub_le _ _
          _ = ‖x - y‖ + |u (x.ofLp i0) - u (y.ofLp i0)| := by
              rw [norm_smul, Real.norm_eq_abs, he0_norm, mul_one]
      have hsq_sum : ‖(x - y) - (u (x.ofLp i0) - u (y.ofLp i0)) • e0‖ ^ 2 ≤
          2 * ‖x - y‖ ^ 2 + 2 * (u (x.ofLp i0) - u (y.ofLp i0)) ^ 2 := by
        have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
        have h2 : 0 ≤ (‖x - y‖ - |u (x.ofLp i0) - u (y.ofLp i0)|) ^ 2 := sq_nonneg _
        have h3 : (u (x.ofLp i0) - u (y.ofLp i0)) ^ 2 = |u (x.ofLp i0) - u (y.ofLp i0)| ^ 2 :=
          (sq_abs _).symm
        nlinarith
      have hcoord_sq : (x.ofLp i0 - y.ofLp i0) ^ 2 ≤ ‖x - y‖ ^ 2 := by
        have h1 : |x.ofLp i0 - y.ofLp i0| ≤ ‖x - y‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i0
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      have hpsi_coord : psi ((x.ofLp i0 - y.ofLp i0) ^ 2) ≤ psi (‖x - y‖ ^ 2) :=
        psi_monotoneOn (Set.mem_Ici.mpr (sq_nonneg _)) (Set.mem_Ici.mpr (sq_nonneg _)) hcoord_sq
      have hu_bd := le_trans (u_modulus (x.ofLp i0) (y.ofLp i0))
        (mul_le_mul_of_nonneg_left hpsi_coord hCu_pos.le)
      have hself := le_psi_self (sq_nonneg ‖x - y‖)
      have hC_ge : 2 + 2 * C_u ≤ C := le_max_right _ _
      have hpsi_nn := psi_nonneg (sq_nonneg ‖x - y‖)
      calc ‖(x - y) - (u (x.ofLp i0) - u (y.ofLp i0)) • e0‖ ^ 2
          ≤ 2 * ‖x - y‖ ^ 2 + 2 * (u (x.ofLp i0) - u (y.ofLp i0)) ^ 2 := hsq_sum
        _ ≤ 2 * psi (‖x - y‖ ^ 2) + 2 * (C_u * psi (‖x - y‖ ^ 2)) := by linarith
        _ = (2 + 2 * C_u) * psi (‖x - y‖ ^ 2) := by ring
        _ ≤ C * psi (‖x - y‖ ^ 2) := mul_le_mul_of_nonneg_right hC_ge hpsi_nn
  · intro hloc
    obtain ⟨K, U, hU_nhds, hLip⟩ := hloc 0
    have he0_cont : Continuous (fun t : ℝ => t • e0) := continuous_id.smul continuous_const
    have hpre : (fun t : ℝ => t • e0) ⁻¹' U ∈ nhds (0 : ℝ) :=
      he0_cont.continuousAt.preimage_mem_nhds (by simpa using hU_nhds)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
    let t : ℝ := min (r / 2) (Real.exp (-((K : ℝ) + 4)))
    have ht_pos : 0 < t := lt_min (by positivity) (Real.exp_pos _)
    have ht_mem : t • e0 ∈ U := hr_sub (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht_pos]
      linarith [min_le_left (r / 2) (Real.exp (-((K : ℝ) + 4)))])
    have h0_mem : (0 : EuclideanSpace ℝ (Fin d)) ∈ U := mem_of_mem_nhds hU_nhds
    have hdist_le : dist (gradient V (t • e0)) (gradient V 0) ≤ (K : ℝ) * dist (t • e0) 0 := by
      have hed := hLip ht_mem h0_mem
      rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
        ← ENNReal.ofReal_mul K.coe_nonneg] at hed
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg K.coe_nonneg dist_nonneg)).mp hed
    have he0_norm : ‖e0‖ = 1 := by simp [e0]
    have he0_i0 : e0.ofLp i0 = 1 := by simp [e0]
    have hd_arg : dist (t • e0) 0 = t := by
      rw [dist_zero_right, norm_smul, he0_norm, mul_one, Real.norm_of_nonneg ht_pos.le]
    have hd_grad : dist (gradient V (t • e0)) (gradient V 0) = |t - u t| := by
      rw [dist_eq_norm, hgrad_eq (t • e0), hgrad_eq 0]
      simp only [PiLp.zero_apply, u_zero, zero_smul, sub_zero]
      rw [PiLp.smul_apply, smul_eq_mul, he0_i0, mul_one]
      have hvec : t • e0 - u t • e0 = (t - u t) • e0 := (sub_smul t (u t) e0).symm
      rw [hvec, norm_smul, he0_norm, mul_one, Real.norm_eq_abs]
    have ht_exp : t ≤ Real.exp (-((K : ℝ) + 4)) := min_le_right _ _
    have hlog_lb : (K : ℝ) + 2 < Real.log (1 + 1 / t ^ 2) := by
      have h1 : 1 / t ^ 2 ≥ Real.exp (2 * ((K : ℝ) + 4)) := by
        have hpos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
        have hle2 : t ^ 2 ≤ Real.exp (-2 * ((K : ℝ) + 4)) := by
          calc t ^ 2 ≤ (Real.exp (-((K : ℝ) + 4))) ^ 2 :=
                pow_le_pow_left₀ ht_pos.le ht_exp 2
            _ = Real.exp (-2 * ((K : ℝ) + 4)) := by
                rw [← Real.exp_nat_mul]; congr 1; ring
        have hexp_inv : Real.exp (2 * ((K : ℝ) + 4)) = (Real.exp (-2 * ((K : ℝ) + 4)))⁻¹ := by
          rw [← Real.exp_neg]; congr 1; ring
        rw [hexp_inv, one_div]
        exact inv_anti₀ hpos hle2
      have hlt : Real.exp (2 * ((K : ℝ) + 4)) < 1 + 1 / t ^ 2 := by linarith
      calc (K : ℝ) + 2 < 2 * ((K : ℝ) + 4) := by linarith [show (0 : ℝ) ≤ K from K.coe_nonneg]
        _ = Real.log (Real.exp (2 * ((K : ℝ) + 4))) := (Real.log_exp _).symm
        _ < Real.log (1 + 1 / t ^ 2) := Real.log_lt_log (Real.exp_pos _) hlt
    have hu_gt : ((K : ℝ) + 2) * t < u t := by
      dsimp [u]
      rw [if_neg ht_pos.ne', mul_comm t _]
      exact mul_lt_mul_of_pos_right hlog_lb ht_pos
    have habs_lb : ((K : ℝ) + 1) * t < |t - u t| := by
      have hK_nn : (0 : ℝ) ≤ K := K.coe_nonneg
      have hneg : u t - t ≤ |t - u t| := by
        have := neg_le_abs (t - u t)
        linarith
      linarith
    rw [hd_arg, hd_grad] at hdist_le
    linarith

end OMA.P_mo_478579

theorem OMA.solution : type_of% @OMA.S_mo_478579.main := OMA.P_mo_478579.proof_main
