import OMAReductions.R_oeis_a399659_R1

-- Step oeis-a399659.R1.H3: hypothesis H3 of reduction oeis-a399659.R1
-- Credit: @walterreade

namespace OMA.P_oeis_a399659_R1_H3

open Filter Topology Complex Polynomial
open scoped BigOperators

private noncomputable def phi (s : ℂ) : ℂ := s / (1 + s ^ 2)

private noncomputable def wfun (s : ℂ) : ℂ := s * (1 + s ^ 2) / (1 - s ^ 2)

private noncomputable def Theta (g : ℂ → ℂ) (s : ℂ) : ℂ := wfun s * deriv g s

private lemma one_add_sq_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : 1 + s ^ 2 ≠ 0 := by
  intro h
  have h1 : s ^ 2 = -1 := eq_neg_of_add_eq_zero_right h
  have h2 : ‖s ^ 2‖ = 1 := by rw [h1, norm_neg, norm_one]
  rw [norm_pow] at h2
  have h3 : ‖s‖ ^ 2 < 1 := by nlinarith [norm_nonneg s]
  linarith

private lemma one_sub_sq_ne_zero {s : ℂ} (hs : ‖s‖ < 1) : 1 - s ^ 2 ≠ 0 := by
  intro h
  have h1 : s ^ 2 = 1 := (sub_eq_zero.mp h).symm
  have h2 : ‖s ^ 2‖ = 1 := by rw [h1, norm_one]
  rw [norm_pow] at h2
  have h3 : ‖s‖ ^ 2 < 1 := by nlinarith [norm_nonneg s]
  linarith

private lemma analyticOnNhd_phi : AnalyticOnNhd ℂ phi {s : ℂ | ‖s‖ < 1} := by
  intro s hs
  have h1 : AnalyticAt ℂ (fun x : ℂ => x) s := analyticAt_id
  have h2 : AnalyticAt ℂ (fun x : ℂ => (1 : ℂ) + x ^ 2) s :=
    analyticAt_const.add (analyticAt_id.pow 2)
  exact h1.div h2 (one_add_sq_ne_zero hs)

private lemma analyticOnNhd_wfun : AnalyticOnNhd ℂ wfun {s : ℂ | ‖s‖ < 1} := by
  intro s hs
  have h1 : AnalyticAt ℂ (fun x : ℂ => x * (1 + x ^ 2)) s :=
    analyticAt_id.mul (analyticAt_const.add (analyticAt_id.pow 2))
  have h2 : AnalyticAt ℂ (fun x : ℂ => (1 : ℂ) - x ^ 2) s :=
    analyticAt_const.sub (analyticAt_id.pow 2)
  exact h1.div h2 (one_sub_sq_ne_zero hs)

private lemma hasDerivAt_phi {s : ℂ} (hs : ‖s‖ < 1) :
    HasDerivAt phi ((1 - s ^ 2) / (1 + s ^ 2) ^ 2) s := by
  have hnum : HasDerivAt (fun x : ℂ => x) 1 s := hasDerivAt_id s
  have hden : HasDerivAt (fun x : ℂ => (1 : ℂ) + x ^ 2) (2 * s) s := by
    have hp : HasDerivAt (fun x : ℂ => x ^ 2) (2 * s) s := by
      simpa using (hasDerivAt_pow 2 s)
    exact hp.const_add (1 : ℂ)
  have hd : HasDerivAt (fun x : ℂ => x / (1 + x ^ 2))
      ((1 * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2) s :=
    hnum.fun_div hden (one_add_sq_ne_zero hs)
  have hderiv : ((1 : ℂ) * (1 + s ^ 2) - s * (2 * s)) / (1 + s ^ 2) ^ 2 =
      (1 - s ^ 2) / (1 + s ^ 2) ^ 2 := by ring
  rw [hderiv] at hd
  exact hd

private lemma analyticOnNhd_poly_eval (p : Polynomial ℂ) (U : Set ℂ) :
    AnalyticOnNhd ℂ (fun z => p.eval z) U := by
  intro z _
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have heq : (fun x => (p + q).eval x) = (fun x => p.eval x + q.eval x) := by
      funext x; exact Polynomial.eval_add
    rw [heq]; exact hp.add hq
  | monomial n a =>
    have heq : (fun x => (Polynomial.monomial n a).eval x) = (fun x => a * x ^ n) := by
      funext x; exact Polynomial.eval_monomial
    rw [heq]; exact analyticAt_const.mul (analyticAt_id.pow n)

private lemma summable_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) := by
  simpa [Real.norm_of_nonneg hr0] using
    summable_pow_mul_geometric_of_norm_lt_one k (by rwa [Real.norm_of_nonneg hr0])

private lemma summable_series_term {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (_hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ < z₀) :
    Summable (fun n : ℕ => (n : ℂ) ^ k * (b n : ℂ) * z ^ n) := by
  have hq0 : 0 ≤ ‖z‖ / z₀ := div_nonneg (norm_nonneg z) hz₀.le
  have hq1 : ‖z‖ / z₀ < 1 := (div_lt_one hz₀).mpr hz
  have hdom : Summable (fun n : ℕ => M * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n)) :=
    (summable_pow_mul_geom hq0 hq1 k).mul_left M
  refine Summable.of_norm_bounded hdom fun n => ?_
  rw [norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
  have hdiv : ‖z‖ ^ n = z₀ ^ n * (‖z‖ / z₀) ^ n := by
    rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero n hz₀.ne')]
  rw [hdiv]
  have h1 : (n : ℝ) ^ k * (b n : ℝ) * (z₀ ^ n * (‖z‖ / z₀) ^ n) =
      ((b n : ℝ) * z₀ ^ n) * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n) := by ring
  rw [h1]
  have hnn : 0 ≤ (n : ℝ) ^ k * (‖z‖ / z₀) ^ n := by positivity
  calc ((b n : ℝ) * z₀ ^ n) * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n)
      ≤ M * ((n : ℝ) ^ k * (‖z‖ / z₀) ^ n) := mul_le_mul_of_nonneg_right (hb n) hnn

private lemma hasDerivAt_F {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ < z₀) :
    HasDerivAt (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n)
      (∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * ((n : ℂ) * z ^ (n - 1))) z := by
  let r : ℝ := (‖z‖ + z₀) / 2
  have hr_pos : 0 < r := by dsimp [r]; linarith [norm_nonneg z]
  have hr_lt : r < z₀ := by dsimp [r]; linarith
  have hz_lt_r : ‖z‖ < r := by dsimp [r]; linarith
  have hq0 : 0 ≤ r / z₀ := div_nonneg hr_pos.le hz₀.le
  have hq1 : r / z₀ < 1 := (div_lt_one hz₀).mpr hr_lt
  let u : ℕ → ℝ := fun n => (M / r) * ((n : ℝ) ^ (k + 1) * (r / z₀) ^ n)
  have hu : Summable u := (summable_pow_mul_geom hq0 hq1 (k + 1)).mul_left (M / r)
  have hopen : IsOpen (Metric.ball (0 : ℂ) r) := Metric.isOpen_ball
  have hconn : IsPreconnected (Metric.ball (0 : ℂ) r) := (convex_ball (0 : ℂ) r).isPreconnected
  have h0mem : (0 : ℂ) ∈ Metric.ball (0 : ℂ) r := Metric.mem_ball_self hr_pos
  have hzmem : z ∈ Metric.ball (0 : ℂ) r := by simpa [Metric.mem_ball, dist_zero_right] using hz_lt_r
  have hsum0 : Summable (fun n : ℕ => (n : ℂ) ^ k * (b n : ℂ) * (0 : ℂ) ^ n) :=
    summable_series_term hz₀ hM hb k (by simpa using hz₀)
  refine @hasDerivAt_tsum_of_isPreconnected ℕ ℂ ℂ _ _ _ _ u _
    (fun n x => (n : ℂ) ^ k * (b n : ℂ) * x ^ n)
    (fun n x => (n : ℂ) ^ k * (b n : ℂ) * ((n : ℂ) * x ^ (n - 1)))
    (Metric.ball (0 : ℂ) r) 0 z hu hopen hconn ?_ ?_ h0mem hsum0 hzmem
  · intro n y _
    exact (hasDerivAt_pow n y).const_mul ((n : ℂ) ^ k * (b n : ℂ))
  · intro n y hy
    have hyr : ‖y‖ ≤ r := le_of_lt (by simpa [Metric.mem_ball, dist_zero_right] using hy)
    rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_natCast]
    cases n with
    | zero =>
      have hu0 : 0 ≤ u 0 := by dsimp [u]; positivity
      simp [hu0]
    | succ m =>
      have hy_pow : ‖y‖ ^ m ≤ r ^ m := pow_le_pow_left₀ (norm_nonneg y) hyr m
      have hdiv : r ^ m = z₀ ^ (m + 1) * (r / z₀) ^ (m + 1) / r := by
        have h1 : z₀ ^ (m + 1) * (r / z₀) ^ (m + 1) = r ^ (m + 1) := by
          rw [div_pow, mul_div_cancel₀ _ (pow_ne_zero (m + 1) hz₀.ne')]
        rw [h1, pow_succ, mul_div_cancel_right₀ _ hr_pos.ne']
      have hfac_nn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) := by positivity
      have hstep1 : ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * ‖y‖ ^ m) ≤
          ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * r ^ m) := by
        have hmul := mul_le_mul_of_nonneg_left hy_pow hfac_nn
        linarith
      calc ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * ‖y‖ ^ m)
          ≤ ((m + 1 : ℕ) : ℝ) ^ k * (b (m + 1) : ℝ) * (((m + 1 : ℕ) : ℝ) * r ^ m) := hstep1
        _ = ((b (m + 1) : ℝ) * z₀ ^ (m + 1)) *
              (((m + 1 : ℕ) : ℝ) ^ (k + 1) * (r / z₀) ^ (m + 1)) / r := by
            rw [hdiv, pow_succ]; ring
        _ ≤ M * (((m + 1 : ℕ) : ℝ) ^ (k + 1) * (r / z₀) ^ (m + 1)) / r := by
            have hnn : 0 ≤ ((m + 1 : ℕ) : ℝ) ^ (k + 1) * (r / z₀) ^ (m + 1) := by positivity
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hb (m + 1)) hnn) hr_pos.le
        _ = u (m + 1) := by dsimp [u]; ring

private lemma z_mul_deriv_F {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) (k : ℕ) {z : ℂ} (hz : ‖z‖ < z₀) :
    z * deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) z =
      ∑' n : ℕ, (n : ℂ) ^ (k + 1) * (b n : ℂ) * z ^ n := by
  rw [(hasDerivAt_F hz₀ hM hb k hz).deriv, ← tsum_mul_left]
  congr 1
  funext n
  cases n with
  | zero => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    rw [pow_succ, pow_succ]
    ring

private lemma theta_iter_comp_phi {b : ℕ → ℕ} {z₀ M : ℝ} (hz₀ : 0 < z₀) (hM : 0 ≤ M)
    (hb : ∀ n, (b n : ℝ) * z₀ ^ n ≤ M) :
    ∀ k : ℕ, ∀ᶠ s : ℂ in 𝓝 0,
      (Theta^[k] (fun t => ∑' n : ℕ, (b n : ℂ) * (phi t) ^ n)) s =
        ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi s) ^ n := by
  intro k
  induction k with
  | zero =>
    filter_upwards with s
    simp
  | succ k ih =>
    have hphi_cont : ContinuousAt phi 0 :=
      (analyticOnNhd_phi 0 (by simp)).continuousAt
    have hphi0 : phi 0 = 0 := by simp [phi]
    have hball : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 ∧ ‖phi s‖ < z₀ := by
      have h1 : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 :=
        Metric.ball_mem_nhds 0 one_pos |> Filter.mem_of_superset <| fun s hs => by
          simpa [Metric.mem_ball, dist_zero_right] using hs
      have h2 : ∀ᶠ s : ℂ in 𝓝 0, ‖phi s‖ < z₀ := by
        have hm : Metric.ball (0 : ℂ) z₀ ∈ 𝓝 (phi 0) := by
          rw [hphi0]; exact Metric.ball_mem_nhds 0 hz₀
        exact hphi_cont.preimage_mem_nhds hm |> Filter.mem_of_superset <| fun s hs => by
          simpa [Metric.mem_ball, dist_zero_right] using hs
      exact h1.and h2
    have hderiv_eq : ∀ᶠ s : ℂ in 𝓝 0,
        deriv (Theta^[k] (fun t => ∑' n : ℕ, (b n : ℂ) * (phi t) ^ n)) s =
          deriv (fun t => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi t) ^ n) s :=
      (Filter.EventuallyEq.eventuallyEq_nhds ih).mono fun s hs => hs.deriv_eq
    filter_upwards [hball, hderiv_eq] with s ⟨hs1, hphis⟩ hdeq
    rw [Function.iterate_succ_apply', Theta, hdeq]
    have hFk : HasDerivAt (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n)
        (deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s)) (phi s) :=
      (hasDerivAt_F hz₀ hM hb k hphis).differentiableAt.hasDerivAt
    have hcomp : HasDerivAt (fun t : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi t) ^ n)
        (deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) *
          ((1 - s ^ 2) / (1 + s ^ 2) ^ 2)) s :=
      HasDerivAt.comp s hFk (hasDerivAt_phi hs1)
    rw [hcomp.deriv]
    have hw : wfun s * ((1 - s ^ 2) / (1 + s ^ 2) ^ 2) = phi s := by
      dsimp [wfun, phi]
      field_simp [one_add_sq_ne_zero hs1, one_sub_sq_ne_zero hs1]
    calc wfun s * (deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) *
            ((1 - s ^ 2) / (1 + s ^ 2) ^ 2))
        = (wfun s * ((1 - s ^ 2) / (1 + s ^ 2) ^ 2)) *
            deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) := by ring
      _ = phi s * deriv (fun x : ℂ => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * x ^ n) (phi s) := by
            rw [hw]
      _ = ∑' n : ℕ, (n : ℂ) ^ (k + 1) * (b n : ℂ) * (phi s) ^ n :=
            z_mul_deriv_F hz₀ hM hb k hphis

private noncomputable def hnum (A B : ℂ → ℂ) : ℕ → ℂ → ℂ
  | 0, s => A s
  | k + 1, s => wfun s * (deriv (hnum A B k) s * B s - ((k + 1 : ℕ) : ℂ) * hnum A B k s * deriv B s)

private lemma analyticOnNhd_hnum {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1})
    (hB : AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1}) :
    ∀ k : ℕ, AnalyticOnNhd ℂ (hnum A B k) {s : ℂ | ‖s‖ < 1} := by
  intro k
  induction k with
  | zero => exact hA
  | succ k ih =>
    intro s hs
    have hw := analyticOnNhd_wfun s hs
    have hh := ih s hs
    have hdh := ih.deriv s hs
    have hb := hB s hs
    have hdb := hB.deriv s hs
    exact hw.mul ((hdh.mul hb).sub ((analyticAt_const.mul hh).mul hdb))

private lemma theta_iter_div {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1})
    (hB : AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1}) :
    ∀ k : ℕ, ∀ s : ℂ, ‖s‖ < 1 → B s ≠ 0 →
      (Theta^[k] (fun t => A t / B t)) s = hnum A B k s / (B s) ^ (k + 1) := by
  intro k
  induction k with
  | zero =>
    intro s _ _
    simp [hnum]
  | succ k ih =>
    intro s hs hBs
    have hBcont : ContinuousAt B s := (hB s hs).continuousAt
    have hopen : IsOpen {t : ℂ | ‖t‖ < 1} := by
      simpa [Metric.ball, dist_zero_right] using (Metric.isOpen_ball (x := (0 : ℂ)) (ε := 1))
    have hev : (Theta^[k] (fun u => A u / B u)) =ᶠ[𝓝 s] (fun t => hnum A B k t / (B t) ^ (k + 1)) := by
      have h1 : ∀ᶠ t in 𝓝 s, ‖t‖ < 1 := hopen.mem_nhds hs
      have h2 : ∀ᶠ t in 𝓝 s, B t ≠ 0 := hBcont.eventually_ne hBs
      filter_upwards [h1, h2] with t ht1 ht2
      exact ih t ht1 ht2
    rw [Function.iterate_succ_apply', Theta, hev.deriv_eq]
    have hdh : HasDerivAt (hnum A B k) (deriv (hnum A B k) s) s :=
      (analyticOnNhd_hnum hA hB k s hs).differentiableAt.hasDerivAt
    have hdB : HasDerivAt B (deriv B s) s := (hB s hs).differentiableAt.hasDerivAt
    have hdBpow : HasDerivAt (fun t => (B t) ^ (k + 1))
        (((k + 1 : ℕ) : ℂ) * (B s) ^ k * deriv B s) s := by
      simpa only [Nat.add_sub_cancel] using hdB.fun_pow (k + 1)
    have hdiv := hdh.fun_div hdBpow (pow_ne_zero (k + 1) hBs)
    rw [hdiv.deriv]
    simp only [hnum]
    field_simp [hBs]
    ring

private lemma hasDerivAt_sub_pow_mul (s₀ : ℂ) {f : ℂ → ℂ} (a : ℕ)
    (s : ℂ) (hfs : DifferentiableAt ℂ f s) :
    HasDerivAt (fun t => (t - s₀) ^ a * f t)
      ((a : ℂ) * (s - s₀) ^ (a - 1) * f s + (s - s₀) ^ a * deriv f s) s := by
  have h1 : HasDerivAt (fun t => (t - s₀) ^ a) ((a : ℂ) * (s - s₀) ^ (a - 1)) s := by
    have hsub : HasDerivAt (fun t : ℂ => t - s₀) 1 s := (hasDerivAt_id s).sub_const s₀
    simpa only [mul_one] using hsub.fun_pow a
  exact h1.fun_mul hfs.hasDerivAt

private lemma pow_mul_nat_sub_one (x : ℂ) (a m : ℕ) (hm : 1 ≤ m) :
    x ^ m * ((a : ℂ) * x ^ (a - 1)) = (a : ℂ) * x ^ (a + m - 1) := by
  cases a with
  | zero => simp
  | succ a' =>
    simp only [Nat.add_sub_cancel]
    have h1 : a' + 1 + m - 1 = m + a' := by omega
    rw [h1, pow_add]
    ring

private lemma hnum_factor_at_pole {A B : ℂ → ℂ}
    (hA : AnalyticOnNhd ℂ A {s : ℂ | ‖s‖ < 1})
    (_hB : AnalyticOnNhd ℂ B {s : ℂ | ‖s‖ < 1})
    {s₀ : ℂ} (hs₀ : ‖s₀‖ < 1) (hs₀_ne : s₀ ≠ 0) (hAs₀ : A s₀ ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) {u : ℂ → ℂ} (hu : AnalyticAt ℂ u s₀) (hus₀ : u s₀ ≠ 0)
    (hBfac : ∀ᶠ s in 𝓝 s₀, B s = (s - s₀) ^ m * u s) :
    ∀ k : ℕ, ∃ v : ℂ → ℂ, AnalyticAt ℂ v s₀ ∧ v s₀ ≠ 0 ∧
      ∀ᶠ s in 𝓝 s₀, hnum A B k s = (s - s₀) ^ (k * (m - 1)) * v s := by
  have hw0 : wfun s₀ ≠ 0 := by
    dsimp [wfun]
    exact div_ne_zero (mul_ne_zero hs₀_ne (one_add_sq_ne_zero hs₀)) (one_sub_sq_ne_zero hs₀)
  intro k
  induction k with
  | zero =>
    refine ⟨A, hA s₀ hs₀, hAs₀, ?_⟩
    filter_upwards with s
    simp [hnum]
  | succ k ih =>
    obtain ⟨v, hv, hvs₀, hvfac⟩ := ih
    set coeff : ℂ := ((k * (m - 1) : ℕ) : ℂ) - (((k + 1) * m : ℕ) : ℂ)
    set v' : ℂ → ℂ := fun s =>
      wfun s * (coeff * v s * u s +
        (s - s₀) * (deriv v s * u s - ((k + 1 : ℕ) : ℂ) * v s * deriv u s))
    refine ⟨v', ?_, ?_, ?_⟩
    · have hw := analyticOnNhd_wfun s₀ hs₀
      have hdv := hv.deriv
      have hdu := hu.deriv
      exact hw.mul ((analyticAt_const.mul hv |>.mul hu).add
        ((analyticAt_id.sub analyticAt_const).mul
          ((hdv.mul hu).sub ((analyticAt_const.mul hv).mul hdu))))
    · have hcoeff : coeff ≠ 0 := by
        dsimp [coeff]
        have hkm : (k + 1) * m = k * (m - 1) + (k + m) := by
          have : k * (m - 1) + k = k * m := by
            cases m with
            | zero => omega
            | succ m' => simp [Nat.mul_succ]
          linarith
        rw [hkm]
        push_cast
        have hpos : (k + m : ℕ) ≠ 0 := by omega
        have hne : ((k : ℂ) + (m : ℂ)) ≠ 0 := by
          exact_mod_cast hpos
        intro h
        apply hne
        linear_combination -h
      dsimp [v']
      simp only [sub_self, zero_mul, add_zero]
      exact mul_ne_zero hw0 (mul_ne_zero (mul_ne_zero hcoeff hvs₀) hus₀)
    · have hB_ev := Filter.EventuallyEq.eventuallyEq_nhds hBfac
      have hv_ev := Filter.EventuallyEq.eventuallyEq_nhds hvfac
      have hu_an : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ u s := hu.eventually_analyticAt
      have hv_an : ∀ᶠ s in 𝓝 s₀, AnalyticAt ℂ v s := hv.eventually_analyticAt
      filter_upwards [hBfac, hvfac, hB_ev, hv_ev, hu_an, hv_an] with s hBs hvs hB_nhds hv_nhds hus hvs_an
      simp only [hnum]
      rw [hv_nhds.deriv_eq, hB_nhds.deriv_eq, hBs, hvs]
      have hd1 := (hasDerivAt_sub_pow_mul s₀ (k * (m - 1)) s hvs_an.differentiableAt).deriv
      have hd2 := (hasDerivAt_sub_pow_mul s₀ m s hus.differentiableAt).deriv
      rw [hd1, hd2]
      set x : ℂ := s - s₀
      have hpow1 : x ^ m * ((k * (m - 1) : ℕ) * x ^ (k * (m - 1) - 1)) =
          ((k * (m - 1) : ℕ) : ℂ) * x ^ ((k + 1) * (m - 1)) := by
        have h := pow_mul_nat_sub_one x (k * (m - 1)) m hm
        have hexp : k * (m - 1) + m - 1 = (k + 1) * (m - 1) := by
          cases m with
          | zero => omega
          | succ m' => simp; ring
        rwa [hexp] at h
      have hpow2 : x ^ (k * (m - 1)) * ((m : ℂ) * x ^ (m - 1)) =
          (m : ℂ) * x ^ ((k + 1) * (m - 1)) := by
        have hexp : k * (m - 1) + (m - 1) = (k + 1) * (m - 1) := by ring
        rw [← hexp, pow_add]; ring
      have hpow3 : x ^ (k * (m - 1)) * x ^ m = x ^ ((k + 1) * (m - 1)) * x := by
        have hexp : k * (m - 1) + m = (k + 1) * (m - 1) + 1 := by
          cases m with
          | zero => omega
          | succ m' => simp; ring
        rw [← pow_add, hexp, pow_succ]
      dsimp [v', coeff]
      have hLHS :
          (((k * (m - 1) : ℕ) : ℂ) * x ^ (k * (m - 1) - 1) * v s + x ^ (k * (m - 1)) * deriv v s) *
            (x ^ m * u s) -
          ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * v s) *
            ((m : ℂ) * x ^ (m - 1) * u s + x ^ m * deriv u s) =
          x ^ ((k + 1) * (m - 1)) *
            ((((k * (m - 1) : ℕ) : ℂ) - (((k + 1) * m : ℕ) : ℂ)) * v s * u s +
              x * (deriv v s * u s - ((k + 1 : ℕ) : ℂ) * v s * deriv u s)) := by
        have hcast : (((k + 1) * m : ℕ) : ℂ) = ((k + 1 : ℕ) : ℂ) * (m : ℂ) := by push_cast; ring
        rw [hcast]
        calc (((k * (m - 1) : ℕ) : ℂ) * x ^ (k * (m - 1) - 1) * v s + x ^ (k * (m - 1)) * deriv v s) *
              (x ^ m * u s) -
            ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * v s) *
              ((m : ℂ) * x ^ (m - 1) * u s + x ^ m * deriv u s)
            = (x ^ m * (((k * (m - 1) : ℕ) : ℂ) * x ^ (k * (m - 1) - 1))) * (v s * u s) +
              (x ^ (k * (m - 1)) * x ^ m) * (deriv v s * u s) -
              ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * ((m : ℂ) * x ^ (m - 1))) * (v s * u s) -
              ((k + 1 : ℕ) : ℂ) * (x ^ (k * (m - 1)) * x ^ m) * (v s * deriv u s) := by ring
          _ = (((k * (m - 1) : ℕ) : ℂ) * x ^ ((k + 1) * (m - 1))) * (v s * u s) +
              (x ^ ((k + 1) * (m - 1)) * x) * (deriv v s * u s) -
              ((k + 1 : ℕ) : ℂ) * ((m : ℂ) * x ^ ((k + 1) * (m - 1))) * (v s * u s) -
              ((k + 1 : ℕ) : ℂ) * (x ^ ((k + 1) * (m - 1)) * x) * (v s * deriv u s) := by
                rw [hpow1, hpow2, hpow3]
          _ = x ^ ((k + 1) * (m - 1)) *
              ((((k * (m - 1) : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ) * (m : ℂ)) * v s * u s +
                x * (deriv v s * u s - ((k + 1 : ℕ) : ℂ) * v s * deriv u s)) := by ring
      rw [hLHS]
      ring

private lemma finite_preimage_phi (z : ℂ) :
    Set.Finite {s : ℂ | ‖s‖ < 1 ∧ phi s = z} := by
  let q : Polynomial ℂ := Polynomial.C z * Polynomial.X ^ 2 - Polynomial.X + Polynomial.C z
  have hq : q ≠ 0 := by
    intro h
    have hc := congrArg (fun p => p.coeff 1) h
    simp [q, Polynomial.coeff_X, Polynomial.coeff_X_pow] at hc
  refine (q.roots.toFinset.finite_toSet).subset fun s hs => ?_
  simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hq, Polynomial.IsRoot.def]
  have h1 : 1 + s ^ 2 ≠ 0 := one_add_sq_ne_zero hs.1
  have h2 : s = z * (1 + s ^ 2) := (div_eq_iff h1).mp hs.2
  simp only [q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X]
  linear_combination -h2

end OMA.P_oeis_a399659_R1_H3

open OMA.P_oeis_a399659_R1_H3 Filter Topology Complex Polynomial
open scoped BigOperators

theorem OMA.solution : OMA.R_oeis_a399659_R1.H3 := by
  intro b d P hPne hrec A B hA hB hB0 hsum_ev
  -- Step 1: Extract a positive radius z₀ > 0 and bound (b n) * z₀^n ≤ M
  have hrad : ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧
      ∀ s : ℂ, ‖s‖ < δ → HasSum (fun n : ℕ => (b n : ℂ) * (phi s) ^ n) (A s / B s) := by
    obtain ⟨δ, hδ0, hδ⟩ := Metric.eventually_nhds_iff.mp hsum_ev
    refine ⟨min δ (1 / 2), lt_min hδ0 (by norm_num), (min_le_right _ _).trans_lt (by norm_num), ?_⟩
    intro s hs
    exact hδ (by simpa [dist_zero_right] using hs.trans_le (min_le_left _ _))
  obtain ⟨δ, hδ0, hδ1, hhas⟩ := hrad
  set s₁ : ℝ := δ / 2
  have hs₁_pos : 0 < s₁ := half_pos hδ0
  have hs₁_lt : s₁ < δ := half_lt_self hδ0
  have hs₁_norm : ‖(s₁ : ℂ)‖ < δ := by
    rwa [Complex.norm_real, Real.norm_of_nonneg hs₁_pos.le]
  set z₀ : ℝ := s₁ / (1 + s₁ ^ 2)
  have hz₀_pos : 0 < z₀ := div_pos hs₁_pos (by positivity)
  have hphi_s₁ : phi (s₁ : ℂ) = (z₀ : ℂ) := by
    dsimp [phi, z₀]; push_cast; rfl
  have hsumm_z₀ : Summable (fun n : ℕ => (b n : ℂ) * (z₀ : ℂ) ^ n) := by
    have h := (hhas (s₁ : ℂ) hs₁_norm).summable
    rwa [hphi_s₁] at h
  have htend0 : Tendsto (fun n : ℕ => ‖(b n : ℂ) * (z₀ : ℂ) ^ n‖) atTop (𝓝 0) := by
    simpa using hsumm_z₀.tendsto_atTop_zero.norm
  obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp htend0) 1 one_pos
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, (b n : ℝ) * z₀ ^ n ≤ M := by
    refine ⟨1 + ∑ n ∈ Finset.range N₀, (b n : ℝ) * z₀ ^ n, by positivity, fun n => ?_⟩
    by_cases hn : n < N₀
    · have hmem : n ∈ Finset.range N₀ := Finset.mem_range.mpr hn
      have hle : (b n : ℝ) * z₀ ^ n ≤ ∑ k ∈ Finset.range N₀, (b k : ℝ) * z₀ ^ k :=
        Finset.single_le_sum (f := fun k => (b k : ℝ) * z₀ ^ k) (fun k _ => by positivity) hmem
      linarith
    · have h1 := hN₀ n (le_of_not_gt hn)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul, norm_pow,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hz₀_pos.le] at h1
      have hsum_nn : 0 ≤ ∑ k ∈ Finset.range N₀, (b k : ℝ) * z₀ ^ k :=
        Finset.sum_nonneg fun k _ => by positivity
      linarith
  obtain ⟨M, hM0, hbM⟩ := hM_ex
  -- Step 2: Shift polynomials P i to Q i so P_i(n) = Q_i(n + i)
  let Q : Fin (d + 1) → Polynomial ℤ :=
    fun i => (P i).comp (Polynomial.X - Polynomial.C (i.val : ℤ))
  have hQeval : ∀ (i : Fin (d + 1)) (n : ℕ),
      (Q i).eval (((n + i.val : ℕ) : ℤ)) = (P i).eval (n : ℤ) := by
    intro i n
    simp [Q, Polynomial.eval_comp]
  have hQne : ∃ i : Fin (d + 1), Q i ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := hPne
    refine ⟨i₀, fun h => hi₀ ?_⟩
    have hcomp : (Q i₀).comp (Polynomial.X + Polynomial.C (i₀.val : ℤ)) = P i₀ := by
      dsimp [Q]
      rw [Polynomial.comp_assoc]
      have hsub : (Polynomial.X - Polynomial.C (i₀.val : ℤ)).comp
          (Polynomial.X + Polynomial.C (i₀.val : ℤ)) = Polynomial.X := by
        simp [Polynomial.sub_comp, Polynomial.X_comp]
      rw [hsub, Polynomial.comp_X]
    rw [← hcomp, h, Polynomial.zero_comp]
  let m : ℕ := Finset.univ.sup (fun i : Fin (d + 1) => (Q i).natDegree)
  let Ac : ℕ → Polynomial ℂ := fun k =>
    ∑ i : Fin (d + 1), Polynomial.C (((Q i).coeff k : ℤ) : ℂ) * Polynomial.X ^ (d - i.val)
  have hAc_coeff : ∀ (k : ℕ) (i : Fin (d + 1)),
      (Ac k).coeff (d - i.val) = (((Q i).coeff k : ℤ) : ℂ) := by
    intro k i
    dsimp [Ac]
    rw [Polynomial.finsetSum_coeff]
    rw [Finset.sum_eq_single i]
    · simp [Polynomial.coeff_X_pow]
    · intro j _ hji
      have hne : d - i.val ≠ d - j.val := by
        intro heq
        apply hji
        apply Fin.ext
        omega
      simp [Polynomial.coeff_X_pow, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  have hSnz : ((Finset.range (m + 1)).filter (fun k => Ac k ≠ 0)).Nonempty := by
    obtain ⟨i₀, hi₀⟩ := hQne
    refine ⟨(Q i₀).natDegree, Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · apply Finset.mem_range.mpr
      have hle : (Q i₀).natDegree ≤ m := Finset.le_sup (f := fun i : Fin (d + 1) => (Q i).natDegree) (Finset.mem_univ i₀)
      omega
    · intro h0
      have hc := hAc_coeff (Q i₀).natDegree i₀
      rw [h0, Polynomial.coeff_zero] at hc
      have hlc : (Q i₀).coeff (Q i₀).natDegree = 0 := Int.cast_eq_zero.mp hc.symm
      exact Polynomial.leadingCoeff_ne_zero.mpr hi₀ hlc
  set r : ℕ := ((Finset.range (m + 1)).filter (fun k => Ac k ≠ 0)).max' hSnz
  have hr_mem : r ∈ (Finset.range (m + 1)).filter (fun k => Ac k ≠ 0) := Finset.max'_mem _ hSnz
  have hr_le : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  have hAr_ne : Ac r ≠ 0 := (Finset.mem_filter.mp hr_mem).2
  have hAc_gt : ∀ k : ℕ, r < k → k ≤ m → Ac k = 0 := by
    intro k hkr hkm
    by_contra hne
    have hmem : k ∈ (Finset.range (m + 1)).filter (fun j => Ac j ≠ 0) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hkm), hne⟩
    have hle := Finset.le_max' _ _ hmem
    omega
  let Rpoly : Polynomial ℂ :=
    ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
      Polynomial.C (((Q i).coeff k : ℤ) : ℂ) * Polynomial.X ^ (d - i.val) *
        (∑ N ∈ Finset.range i.val, Polynomial.C ((N : ℂ) ^ k * (b N : ℂ)) * Polynomial.X ^ N)
  -- Step 3: Derive the ODE on Metric.ball 0 z₀
  have hODE_z : ∀ z : ℂ, ‖z‖ < z₀ →
      ∑ k ∈ Finset.range (r + 1), (Ac k).eval z * (∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * z ^ n) =
        Rpoly.eval z := by
    intro z hz
    -- First show the sum over range (m + 1) equals Rpoly.eval z
    have hODE_m : ∑ k ∈ Finset.range (m + 1),
        (Ac k).eval z * (∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * z ^ n) = Rpoly.eval z := by
      -- For each i and k, relate tail sum to full sum minus prefix
      have htail : ∀ (i : Fin (d + 1)) (k : ℕ),
          ∑' n : ℕ, ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d) =
            z ^ (d - i.val) * ((∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) -
              ∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) := by
        intro i k
        have hsum_full := summable_series_term hz₀_pos hM0 hbM k hz
        have hsplit := hsum_full.sum_add_tsum_nat_add i.val
        have hdiff : ∑' n : ℕ, ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val) =
            (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) -
              ∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N := by
          linear_combination hsplit
        rw [← hdiff, ← tsum_mul_left]
        congr 1
        funext n
        have hexp : (d - i.val) + (n + i.val) = n + d := by omega
        calc ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)
            = ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * (z ^ (d - i.val) * z ^ (n + i.val)) := by
              rw [← pow_add, hexp]
          _ = z ^ (d - i.val) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val)) := by
              ring
      -- For each i and k, the shifted series is summable
      have hsumm_ik : ∀ (i : Fin (d + 1)) (k : ℕ),
          Summable (fun n : ℕ => (((Q i).coeff k : ℤ) : ℂ) *
            (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d))) := by
        intro i k
        have hs1 : Summable (fun n : ℕ => ((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val)) :=
          (summable_series_term hz₀_pos hM0 hbM k hz).comp_injective (add_left_injective i.val)
        have hs2 : Summable (fun n : ℕ => (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
            (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val))) :=
          hs1.mul_left _
        refine hs2.congr fun n => ?_
        have hexp : (d - i.val) + (n + i.val) = n + d := by omega
        calc (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
              (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + i.val))
            = (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) *
                (z ^ (d - i.val) * z ^ (n + i.val))) := by ring
          _ = (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) := by
                rw [← pow_add, hexp]
      -- The double finite sum over i, k of the n-th term is 0 for every n
      have hterm0 : ∀ n : ℕ,
          ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
            (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) = 0 := by
        intro n
        have hrec_n : (∑ i : Fin (d + 1), (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ)) = 0 := by
          have h0 : (∑ i : Fin (d + 1), (P i).eval (n : ℤ) * (b (n + i.val) : ℤ)) = 0 := hrec n
          exact_mod_cast h0
        have hstep : ∀ i : Fin (d + 1),
            ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) =
            (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ) * z ^ (n + d) := by
          intro i
          have hdeg : (Q i).natDegree < m + 1 :=
            Nat.lt_succ_of_le (Finset.le_sup (f := fun j : Fin (d + 1) => (Q j).natDegree) (Finset.mem_univ i))
          have hqe : (Q i).eval ((n + i.val : ℕ) : ℤ) =
              ∑ k ∈ Finset.range (m + 1), (Q i).coeff k * (((n + i.val : ℕ) : ℤ) ^ k) := by
            rw [Polynomial.eval_eq_sum_range' hdeg]
          have hqeC : (((P i).eval (n : ℤ) : ℤ) : ℂ) =
              ∑ k ∈ Finset.range (m + 1), (((Q i).coeff k : ℤ) : ℂ) * ((n + i.val : ℕ) : ℂ) ^ k := by
            rw [← hQeval i n, hqe]
            push_cast
            rfl
          rw [hqeC, Finset.sum_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          ring
        calc ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d))
            = ∑ i : Fin (d + 1), (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ) * z ^ (n + d) := by
              refine Finset.sum_congr rfl fun i _ => hstep i
          _ = (∑ i : Fin (d + 1), (((P i).eval (n : ℤ) : ℤ) : ℂ) * (b (n + i.val) : ℂ)) * z ^ (n + d) := by
              rw [Finset.sum_mul]
          _ = 0 := by rw [hrec_n, zero_mul]
      -- Swap finite sums and tsum
      have hbig0 : ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
          ∑' n : ℕ, (((Q i).coeff k : ℤ) : ℂ) *
            (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) = 0 := by
        have h1 : ∀ i : Fin (d + 1),
            ∑ k ∈ Finset.range (m + 1), ∑' n : ℕ, (((Q i).coeff k : ℤ) : ℂ) *
              (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) =
            ∑' n : ℕ, ∑ k ∈ Finset.range (m + 1), (((Q i).coeff k : ℤ) : ℂ) *
              (((n + i.val : ℕ) : ℂ) ^ k * (b (n + i.val) : ℂ) * z ^ (n + d)) := fun i =>
          (Summable.tsum_finsetSum fun k _ => hsumm_ik i k).symm
        simp_rw [h1]
        rw [← Summable.tsum_finsetSum (fun i _ => summable_sum fun k _ => hsumm_ik i k)]
        simp_rw [hterm0]
        exact tsum_zero
      -- Expand hbig0 using htail
      have hbig_eq : ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
          (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
            ((∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) -
              ∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) = 0 := by
        rw [← hbig0]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
        rw [tsum_mul_left, htail i k]
        ring
      -- Separate the two parts
      have hsep :
          (∑ k ∈ Finset.range (m + 1), (Ac k).eval z * (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N)) -
          Rpoly.eval z = 0 := by
        rw [← hbig_eq]
        have hLHS : ∑ k ∈ Finset.range (m + 1), (Ac k).eval z * (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) =
            ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) * (∑' N : ℕ, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Ac, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X, Finset.sum_mul]
        have hRHS : Rpoly.eval z =
            ∑ i : Fin (d + 1), ∑ k ∈ Finset.range (m + 1),
              (((Q i).coeff k : ℤ) : ℂ) * z ^ (d - i.val) *
                (∑ N ∈ Finset.range i.val, (N : ℂ) ^ k * (b N : ℂ) * z ^ N) := by
          simp only [Rpoly, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
        rw [hLHS, hRHS, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      exact sub_eq_zero.mp hsep
    rw [← hODE_m]
    refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hr_le)) ?_
    intro k hkm hkr
    have hgt : r < k := by
      simp only [Finset.mem_range] at hkr
      omega
    have hle : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hkm)
    rw [hAc_gt k hgt hle, Polynomial.eval_zero, zero_mul]
  -- Step 4: Transfer ODE to A / B near 0, clear denominators, extend to all of D = {‖s‖ < 1}
  set D : Set ℂ := {s : ℂ | ‖s‖ < 1}
  have hglobal : ∀ s ∈ D,
      ∑ k ∈ Finset.range (r + 1), (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s =
        Rpoly.eval (phi s) * (B s) ^ (r + 1) := by
    have hLHS_an : AnalyticOnNhd ℂ
        (fun s => ∑ k ∈ Finset.range (r + 1), (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s) D := by
      intro s hs
      refine Finset.analyticAt_fun_sum (Finset.range (r + 1)) fun k _ => ?_
      have h1 : AnalyticAt ℂ (fun t => (Ac k).eval (phi t)) s :=
        (analyticOnNhd_poly_eval (Ac k) Set.univ (phi s) trivial).comp (analyticOnNhd_phi s hs)
      have h2 : AnalyticAt ℂ (fun t => (B t) ^ (r - k)) s := (hB s hs).pow (r - k)
      have h3 : AnalyticAt ℂ (hnum A B k) s := analyticOnNhd_hnum hA hB k s hs
      exact (h1.mul h2).mul h3
    have hRHS_an : AnalyticOnNhd ℂ (fun s => Rpoly.eval (phi s) * (B s) ^ (r + 1)) D := by
      intro s hs
      have h1 : AnalyticAt ℂ (fun t => Rpoly.eval (phi t)) s :=
        (analyticOnNhd_poly_eval Rpoly Set.univ (phi s) trivial).comp (analyticOnNhd_phi s hs)
      exact h1.mul ((hB s hs).pow (r + 1))
    have hD_preconn : IsPreconnected D := by
      have heq : D = Metric.ball (0 : ℂ) 1 := by
        ext s; simp [D, Metric.mem_ball, dist_zero_right]
      rw [heq]; exact (convex_ball (0 : ℂ) 1).isPreconnected
    have h0D : (0 : ℂ) ∈ D := by simp [D]
    -- Show equality holds eventually near 0
    have hev0 : (fun s => ∑ k ∈ Finset.range (r + 1), (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s) =ᶠ[𝓝 0]
        (fun s => Rpoly.eval (phi s) * (B s) ^ (r + 1)) := by
      have hAB_eq : (fun s => A s / B s) =ᶠ[𝓝 0] (fun s => ∑' n : ℕ, (b n : ℂ) * (phi s) ^ n) := by
        filter_upwards [hsum_ev] with s hs
        exact hs.tsum_eq.symm
      have htheta_AB : ∀ k ∈ Finset.range (r + 1),
          (Theta^[k] (fun t => A t / B t)) =ᶠ[𝓝 0]
            (fun s => ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi s) ^ n) := by
        intro k _
        have hstep : ∀ j : ℕ, (Theta^[j] (fun t => A t / B t)) =ᶠ[𝓝 0]
            (Theta^[j] (fun t => ∑' n : ℕ, (b n : ℂ) * (phi t) ^ n)) := by
          intro j
          induction j with
          | zero => exact hAB_eq
          | succ j ihj =>
            have hd := ihj.eventuallyEq_nhds.mono fun s hs => hs.deriv_eq
            filter_upwards [hd] with s hs
            simp only [Function.iterate_succ_apply', Theta, hs]
        exact (hstep k).trans (theta_iter_comp_phi hz₀_pos hM0 hbM k)
      have hall_k : ∀ᶠ s : ℂ in 𝓝 0, ∀ k ∈ Finset.range (r + 1),
          (Theta^[k] (fun t => A t / B t)) s = ∑' n : ℕ, (n : ℂ) ^ k * (b n : ℂ) * (phi s) ^ n :=
        (Filter.eventually_all_finset (Finset.range (r + 1))).mpr htheta_AB
      have hphi_cont : ContinuousAt phi 0 := (analyticOnNhd_phi 0 h0D).continuousAt
      have hball : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 ∧ ‖phi s‖ < z₀ ∧ B s ≠ 0 := by
        have h1 : ∀ᶠ s : ℂ in 𝓝 0, ‖s‖ < 1 := by
          refine Filter.mem_of_superset (Metric.ball_mem_nhds (0 : ℂ) one_pos) fun s hs => ?_
          simpa [Metric.mem_ball, dist_zero_right] using hs
        have h2 : ∀ᶠ s : ℂ in 𝓝 0, ‖phi s‖ < z₀ := by
          have hm : Metric.ball (0 : ℂ) z₀ ∈ 𝓝 (phi 0) := by
            have : phi 0 = 0 := by simp [phi]
            rw [this]; exact Metric.ball_mem_nhds 0 hz₀_pos
          exact Filter.mem_of_superset (hphi_cont.preimage_mem_nhds hm) fun s hs => by
            simpa [Metric.mem_ball, dist_zero_right] using hs
        have h3 : ∀ᶠ s : ℂ in 𝓝 0, B s ≠ 0 := (hB 0 h0D).continuousAt.eventually_ne hB0
        exact h1.and (h2.and h3)
      filter_upwards [hall_k, hball] with s hk ⟨hs1, hphis, hBs⟩
      have hode := hODE_z (phi s) hphis
      have hmul := congrArg (fun x => x * (B s) ^ (r + 1)) hode
      rw [← hmul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk_mem => ?_
      have hkr : k ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk_mem)
      rw [← hk k hk_mem, theta_iter_div hA hB k s hs1 hBs]
      have hexp : (r - k) + (k + 1) = r + 1 := by omega
      have hpow : (B s) ^ (r + 1) = (B s) ^ (r - k) * (B s) ^ (k + 1) := by
        rw [← pow_add, hexp]
      rw [hpow]
      field_simp [hBs]
    exact AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hLHS_an hRHS_an hD_preconn h0D hev0
  -- Step 5: Every pole s₀ ∈ D satisfies (Ac r).eval (phi s₀) = 0
  have hpole_root : ∀ s₀ : ℂ, ‖s₀‖ < 1 → B s₀ = 0 → A s₀ ≠ 0 → (Ac r).eval (phi s₀) = 0 := by
    intro s₀ hs₀ hBs₀ hAs₀
    have hs₀_ne : s₀ ≠ 0 := fun h => hB0 (h ▸ hBs₀)
    have hB_not_ev0 : ¬ ∀ᶠ s in 𝓝 s₀, B s = 0 := by
      intro hev
      have hD_preconn : IsPreconnected D := by
        have heq : D = Metric.ball (0 : ℂ) 1 := by
          ext s; simp [D, Metric.mem_ball, dist_zero_right]
        rw [heq]; exact (convex_ball (0 : ℂ) 1).isPreconnected
      have hzero := AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hB
        (fun _ _ => analyticAt_const) hD_preconn hs₀ hev
      exact hB0 (hzero (by simp [D]))
    obtain ⟨m, u, hu, hus₀, hBfac⟩ :=
      ((hB s₀ hs₀).exists_eventuallyEq_pow_smul_nonzero_iff).mpr hB_not_ev0
    have hBfac' : ∀ᶠ s in 𝓝 s₀, B s = (s - s₀) ^ m * u s := by
      filter_upwards [hBfac] with s hs; simpa [smul_eq_mul] using hs
    have hm1 : 1 ≤ m := by
      by_contra hm0
      have hm_eq : m = 0 := by omega
      have h0 : B s₀ = (s₀ - s₀) ^ m * u s₀ := hBfac'.self_of_nhds
      rw [hm_eq, pow_zero, one_mul] at h0
      exact hus₀ (h0.symm.trans hBs₀)
    have hfac_all := hnum_factor_at_pole hA hB hs₀ hs₀_ne hAs₀ hm1 hu hus₀ hBfac'
    choose v hv_an hv_ne hv_fac using hfac_all
    -- Express the global identity near s₀ divided by (s - s₀)^(r * (m - 1))
    set rem : ℂ → ℂ := fun s =>
      (∑ k ∈ Finset.range r,
          (Ac k).eval (phi s) * (s - s₀) ^ (r - k - 1) * (u s) ^ (r - k) * v k s) -
        Rpoly.eval (phi s) * (s - s₀) ^ (r + m - 1) * (u s) ^ (r + 1)
    have hrem_cont : ContinuousAt rem s₀ := by
      have h1 : ContinuousAt (fun s => ∑ k ∈ Finset.range r,
          (Ac k).eval (phi s) * (s - s₀) ^ (r - k - 1) * (u s) ^ (r - k) * v k s) s₀ := by
        refine (Finset.analyticAt_fun_sum (𝕜 := ℂ) (Finset.range r) fun k _ => ?_).continuousAt
        have ha1 : AnalyticAt ℂ (fun s => (Ac k).eval (phi s)) s₀ :=
          (analyticOnNhd_poly_eval (Ac k) Set.univ (phi s₀) trivial).comp (analyticOnNhd_phi s₀ hs₀)
        have ha2 : AnalyticAt ℂ (fun s => (s - s₀) ^ (r - k - 1)) s₀ :=
          (analyticAt_id.sub analyticAt_const).pow _
        have ha3 : AnalyticAt ℂ (fun s => (u s) ^ (r - k)) s₀ := hu.pow _
        exact ((ha1.mul ha2).mul ha3).mul (hv_an k)
      have h2 : ContinuousAt (fun s => Rpoly.eval (phi s) * (s - s₀) ^ (r + m - 1) * (u s) ^ (r + 1)) s₀ := by
        have hc1 : ContinuousAt (fun s => Rpoly.eval (phi s)) s₀ :=
          ((analyticOnNhd_poly_eval Rpoly Set.univ (phi s₀) trivial).comp (analyticOnNhd_phi s₀ hs₀)).continuousAt
        have hc2 : ContinuousAt (fun s => (s - s₀) ^ (r + m - 1)) s₀ :=
          (continuousAt_id.sub continuousAt_const).pow _
        have hc3 : ContinuousAt (fun s => (u s) ^ (r + 1)) s₀ := hu.continuousAt.pow _
        exact (hc1.mul hc2).mul hc3
      exact h1.sub h2
    have hprod_ev : ∀ᶠ s in 𝓝 s₀,
        (s - s₀) ^ (r * (m - 1)) * ((Ac r).eval (phi s) * v r s + (s - s₀) * rem s) = 0 := by
      have hD_nhds : ∀ᶠ s in 𝓝 s₀, s ∈ D := by
        have hopen : IsOpen D := by
          have heq : D = Metric.ball (0 : ℂ) 1 := by
            ext s; simp [D, Metric.mem_ball, dist_zero_right]
          rw [heq]; exact Metric.isOpen_ball
        exact hopen.mem_nhds hs₀
      have hv_all : ∀ᶠ s in 𝓝 s₀, ∀ k ∈ Finset.range (r + 1),
          hnum A B k s = (s - s₀) ^ (k * (m - 1)) * v k s :=
        (Filter.eventually_all_finset (Finset.range (r + 1))).mpr fun k _ => hv_fac k
      filter_upwards [hD_nhds, hBfac', hv_all] with s hsD hBs hvs
      have hg := hglobal s hsD
      rw [Finset.sum_range_succ] at hg
      have hsub : (∑ k ∈ Finset.range r, (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s) +
          (Ac r).eval (phi s) * (B s) ^ (r - r) * hnum A B r s -
          Rpoly.eval (phi s) * (B s) ^ (r + 1) = 0 := sub_eq_zero.mpr hg
      rw [← hsub]
      set x : ℂ := s - s₀
      have hvr : hnum A B r s = x ^ (r * (m - 1)) * v r s := hvs r (Finset.mem_range.mpr (Nat.lt_succ_self r))
      have hterm_r : (Ac r).eval (phi s) * (B s) ^ (r - r) * hnum A B r s =
          x ^ (r * (m - 1)) * ((Ac r).eval (phi s) * v r s) := by
        rw [Nat.sub_self, pow_zero, mul_one, hvr]; ring
      have hterm_k : ∀ k ∈ Finset.range r,
          (Ac k).eval (phi s) * (B s) ^ (r - k) * hnum A B k s =
            x ^ (r * (m - 1)) * (x * ((Ac k).eval (phi s) * x ^ (r - k - 1) * (u s) ^ (r - k) * v k s)) := by
        intro k hk
        have hkr : k < r := Finset.mem_range.mp hk
        have hvk : hnum A B k s = x ^ (k * (m - 1)) * v k s :=
          hvs k (Finset.mem_range.mpr (Nat.lt_succ_of_lt hkr))
        rw [hBs, hvk, mul_pow, ← pow_mul]
        have hexp : m * (r - k) + k * (m - 1) = r * (m - 1) + 1 + (r - k - 1) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            have h1 : (m' + 1) * (r - k) + k * m' = r * m' + (r - k) := by
              zify [le_of_lt hkr]; ring
            omega
        calc (Ac k).eval (phi s) * (x ^ (m * (r - k)) * (u s) ^ (r - k)) * (x ^ (k * (m - 1)) * v k s)
            = (x ^ (m * (r - k)) * x ^ (k * (m - 1))) * ((Ac k).eval (phi s) * (u s) ^ (r - k) * v k s) := by ring
          _ = x ^ (r * (m - 1) + 1 + (r - k - 1)) * ((Ac k).eval (phi s) * (u s) ^ (r - k) * v k s) := by
              rw [← pow_add, hexp]
          _ = x ^ (r * (m - 1)) * (x * ((Ac k).eval (phi s) * x ^ (r - k - 1) * (u s) ^ (r - k) * v k s)) := by
              rw [pow_add, pow_add, pow_one]; ring
      have hterm_rhs : Rpoly.eval (phi s) * (B s) ^ (r + 1) =
          x ^ (r * (m - 1)) * (x * (Rpoly.eval (phi s) * x ^ (r + m - 1) * (u s) ^ (r + 1))) := by
        rw [hBs, mul_pow, ← pow_mul]
        have hexp : m * (r + 1) = r * (m - 1) + 1 + (r + m - 1) := by
          cases m with
          | zero => omega
          | succ m' =>
            simp only [Nat.add_sub_cancel]
            have : (m' + 1) * (r + 1) = r * m' + 1 + (r + m') := by ring
            omega
        rw [hexp, pow_add, pow_add, pow_one]
        ring
      rw [Finset.sum_congr rfl hterm_k, hterm_r, hterm_rhs, ← Finset.mul_sum, ← Finset.mul_sum]
      dsimp [rem]
      ring
    -- Cancel (s - s₀)^(r * (m - 1)) on punctured neighborhood and take limit as s → s₀
    have hcancel : ∀ᶠ s in 𝓝[≠] s₀, (Ac r).eval (phi s) * v r s + (s - s₀) * rem s = 0 := by
      have h1 : ∀ᶠ s in 𝓝[≠] s₀, (s - s₀) ^ (r * (m - 1)) * ((Ac r).eval (phi s) * v r s + (s - s₀) * rem s) = 0 :=
        eventually_nhdsWithin_of_eventually_nhds hprod_ev
      have h2 : ∀ᶠ s in 𝓝[≠] s₀, s ≠ s₀ := self_mem_nhdsWithin
      filter_upwards [h1, h2] with s hs1 hs2
      have hpow_ne : (s - s₀) ^ (r * (m - 1)) ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs2)
      exact (mul_eq_zero.mp hs1).resolve_left hpow_ne
    have hcont_lhs : ContinuousAt (fun s => (Ac r).eval (phi s) * v r s + (s - s₀) * rem s) s₀ := by
      have hc1 : ContinuousAt (fun s => (Ac r).eval (phi s)) s₀ :=
        ((analyticOnNhd_poly_eval (Ac r) Set.univ (phi s₀) trivial).comp (analyticOnNhd_phi s₀ hs₀)).continuousAt
      exact (hc1.mul (hv_an r).continuousAt).add ((continuousAt_id.sub continuousAt_const).mul hrem_cont)
    have hval0 : (Ac r).eval (phi s₀) * v r s₀ + (s₀ - s₀) * rem s₀ = 0 :=
      tendsto_nhds_unique (hcont_lhs.tendsto.mono_left nhdsWithin_le_nhds)
        (tendsto_const_nhds.congr' (hcancel.mono fun s hs => hs.symm))
    simp only [sub_self, zero_mul, add_zero] at hval0
    exact (mul_eq_zero.mp hval0).resolve_right (hv_ne r)
  -- Step 6: Pole set embeds into finite union of finite phi-fibers over roots of Ac r
  have hroots_fin : Set.Finite {z : ℂ | (Ac r).eval z = 0} := by
    refine ((Ac r).roots.toFinset.finite_toSet).subset fun z hz => ?_
    simpa [Polynomial.mem_roots hAr_ne, Polynomial.IsRoot.def] using hz
  have hunion_fin : Set.Finite (⋃ z ∈ {z : ℂ | (Ac r).eval z = 0}, {s : ℂ | ‖s‖ < 1 ∧ phi s = z}) :=
    hroots_fin.biUnion fun z _ => finite_preimage_phi z
  refine hunion_fin.subset fun s hs => ?_
  exact Set.mem_biUnion (hpole_root s hs.1 hs.2.1 hs.2.2) ⟨hs.1, rfl⟩
