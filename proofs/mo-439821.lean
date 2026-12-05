import OMAStatements.S_mo_439821

/-!
# Proof for MathOverflow 439821 (reverse Sobolev inequality for holomorphic functions)

The local step follows the Taylor-expansion idea in Christian Remling's comments, made uniform.

* Local step (`local_est`). Fix `y ∈ [0,1]`. If `f` vanishes near `y`, then so does `f'`, and any
  `C` works there. Otherwise `f z = (z - y)^n g z` near `y`, with `g` analytic and `g y ≠ 0`. On a
  small ball, `c ≤ ‖g‖`, so `c |x - y|^n ≤ ‖f x‖` and `‖f' x‖ ≤ D |x - y|^(n-1)`. For `[a,b]` in the
  ball, let `d = max |a - y| |b - y|`. Then `b - a ≤ 2 d`, and `|x - y| ≥ d/2` on the quarter of
  `[a,b]` next to the endpoint farther from `y`. So `∫‖f'‖ ≤ (b - a) D d^(n-1)` and
  `∫‖f‖ ≥ (b - a)/4 c (d/2)^n`, which gives the bound with `C = 2^(n+3) D / c`.
* Global step (`OMA.solution`). Take a finite subcover of `[0,1]` by these balls, a Lebesgue number
  `δ`, and `K` the sum of the local constants. Cut `[a,b]` into `m + 1` equal pieces shorter than
  `δ`, apply the local step to each piece, and add up. This gives `C = (m + 1) K`.
-/

open MeasureTheory Filter Topology Metric Set

namespace OMA.P_mo_439821

/-- `x ↦ ‖u x‖` is integrable on `[a,b]` when `u` is continuous on a set containing `[a,b]`. -/
lemma ii_of_sub {U : Set ℂ} {u : ℂ → ℂ} (hu : ContinuousOn u U) {a b : ℝ} (hab : a ≤ b)
    (hsub : ∀ x ∈ Icc a b, (x : ℂ) ∈ U) :
    IntervalIntegrable (fun x : ℝ => ‖u x‖) volume a b := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le hab]
  exact (hu.comp Complex.continuous_ofReal.continuousOn (fun x hx => hsub x hx)).norm

/-- A nonnegative function bounded below by `κ` on `[p,q] ⊆ [a,b]` has integral at least
`(q - p) κ` over `[a,b]`. -/
lemma lower_aux {φ : ℝ → ℝ} {a b p q κ : ℝ} (hap : a ≤ p) (hpq : p ≤ q) (hqb : q ≤ b)
    (hφ : IntervalIntegrable φ volume a b) (hnn : ∀ x, 0 ≤ φ x)
    (hκ : ∀ x ∈ Icc p q, κ ≤ φ x) :
    (q - p) * κ ≤ ∫ x in a..b, φ x := by
  have h1 : ∫ _ in p..q, κ = (q - p) * κ := by simp [intervalIntegral.integral_const]
  have hφpq : IntervalIntegrable φ volume p q := hφ.mono_set (by
    rw [uIcc_of_le hpq, uIcc_of_le (hap.trans (hpq.trans hqb))]; exact Icc_subset_Icc hap hqb)
  have h2 : ∫ _ in p..q, κ ≤ ∫ x in p..q, φ x :=
    intervalIntegral.integral_mono_on hpq intervalIntegrable_const hφpq hκ
  have h3 : ∫ x in p..q, φ x ≤ ∫ x in a..b, φ x :=
    intervalIntegral.integral_mono_interval hap hpq hqb (Eventually.of_forall hnn) hφ
  linarith

/-- A real ball maps into the complex ball with the same center and radius. -/
lemma real_ball {x y ε : ℝ} (hx : x ∈ ball y ε) : (x : ℂ) ∈ ball (y : ℂ) ε := by
  rw [mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real]
  rwa [mem_ball, Real.dist_eq] at hx

/-- The distance of two real points, computed in `ℂ`. -/
lemma norm_ofReal_sub (x y : ℝ) : ‖(x : ℂ) - (y : ℂ)‖ = |x - y| := by
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]

/-- `d d^(n-1) ≤ d^n` for `d ≤ 1`, with natural subtraction (it is an equality when `n ≥ 1`). -/
lemma mul_pow_pred_le {d : ℝ} (hd1 : d ≤ 1) (n : ℕ) : d * d ^ (n - 1) ≤ d ^ n := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn; simpa using hd1
  · rw [← pow_succ', Nat.sub_add_cancel hn]

/-- The local reverse Sobolev inequality near a point `y` of `[0,1]`. -/
lemma local_est {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f U)
    {y : ℝ} (hy : (y : ℂ) ∈ U) :
    ∃ r > 0, ∃ C ≥ (0 : ℝ), ∀ a b : ℝ, a < b → Icc a b ⊆ ball y r →
      (∫ x in a..b, ‖deriv f (x : ℂ)‖) ≤ C / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ := by
  have hfa : AnalyticAt ℂ f y := hf.analyticAt (hU.mem_nhds hy)
  by_cases h0 : ∀ᶠ z in 𝓝 (y : ℂ), f z = 0
  · obtain ⟨ε, hε, hεf⟩ := Metric.eventually_nhds_iff_ball.1 h0
    refine ⟨ε, hε, 0, le_rfl, fun a b hab hsub => ?_⟩
    have hd : EqOn (fun x : ℝ => ‖deriv f (x : ℂ)‖) (fun _ => 0) (uIcc a b) := by
      intro x hx
      rw [uIcc_of_le hab.le] at hx
      have hx' := real_ball (hsub hx)
      have hloc : f =ᶠ[𝓝 (x : ℂ)] fun _ => (0 : ℂ) := by
        filter_upwards [isOpen_ball.mem_nhds hx'] with z hz using hεf z hz
      simp [hloc.deriv_eq]
    rw [intervalIntegral.integral_congr hd]
    simp
  · obtain ⟨n, g, hga, hg0, hfg⟩ := hfa.exists_eventuallyEq_pow_smul_nonzero_iff.mpr h0
    have hgpos : 0 < ‖g y‖ := norm_pos_iff.2 hg0
    set c : ℝ := ‖g y‖ / 2 with hc_def
    have hc : 0 < c := by positivity
    set B : ℝ := 2 * ‖g y‖ with hB_def
    set B' : ℝ := ‖deriv g y‖ + 1 with hB'_def
    have ev1 : ∀ᶠ z in 𝓝 (y : ℂ), c < ‖g z‖ :=
      hga.continuousAt.norm.eventually (lt_mem_nhds (by rw [hc_def]; linarith))
    have ev2 : ∀ᶠ z in 𝓝 (y : ℂ), ‖g z‖ < B :=
      hga.continuousAt.norm.eventually (gt_mem_nhds (by rw [hB_def]; linarith))
    have ev3 : ∀ᶠ z in 𝓝 (y : ℂ), ‖deriv g z‖ < B' :=
      hga.deriv.continuousAt.norm.eventually (gt_mem_nhds (by rw [hB'_def]; linarith))
    have ev4 : ∀ᶠ z in 𝓝 (y : ℂ), AnalyticAt ℂ g z := hga.eventually_analyticAt
    have ev5 : ∀ᶠ z in 𝓝 (y : ℂ), z ∈ U := hU.mem_nhds hy
    obtain ⟨ε, hε, hεP⟩ := Metric.eventually_nhds_iff_ball.1
      (hfg.and (ev1.and (ev2.and (ev3.and (ev4.and ev5)))))
    have hderiv : ∀ z ∈ ball (y : ℂ) ε,
        deriv f z = (n : ℂ) * (z - y) ^ (n - 1) * g z + (z - y) ^ n * deriv g z := by
      intro z hz
      have hloc : f =ᶠ[𝓝 z] fun w => (w - y) ^ n * g w := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        rw [(hεP w hw).1, smul_eq_mul]
      rw [hloc.deriv_eq]
      have h1 : HasDerivAt (fun w : ℂ => (w - y) ^ n) ((n : ℂ) * (z - y) ^ (n - 1)) z := by
        simpa only [mul_one] using ((hasDerivAt_id' z).sub_const (y : ℂ)).fun_pow n
      have h2 : HasDerivAt g (deriv g z) z :=
        (hεP z hz).2.2.2.2.1.differentiableAt.hasDerivAt
      exact (h1.mul h2).deriv
    set D : ℝ := (n : ℝ) * B + B' with hD_def
    have hD : 0 ≤ D := by positivity
    have hbd_d : ∀ x : ℝ, x ∈ ball y ε → |x - y| ≤ 1 →
        ‖deriv f (x : ℂ)‖ ≤ D * |x - y| ^ (n - 1) := by
      intro x hx hx1
      have hz := real_ball hx
      have hP := hεP _ hz
      rw [hderiv _ hz]
      have hpow : |x - y| ^ n ≤ |x - y| ^ (n - 1) :=
        pow_le_pow_of_le_one (abs_nonneg _) hx1 (Nat.sub_le n 1)
      calc ‖(n : ℂ) * ((x : ℂ) - y) ^ (n - 1) * g x + ((x : ℂ) - y) ^ n * deriv g x‖
          ≤ ‖(n : ℂ) * ((x : ℂ) - y) ^ (n - 1) * g x‖ + ‖((x : ℂ) - y) ^ n * deriv g x‖ :=
            norm_add_le _ _
        _ = n * |x - y| ^ (n - 1) * ‖g x‖ + |x - y| ^ n * ‖deriv g x‖ := by
            rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_ofReal_sub,
              Complex.norm_natCast]
        _ ≤ n * |x - y| ^ (n - 1) * B + |x - y| ^ (n - 1) * B' := by
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left hP.2.2.1.le (by positivity)
            · exact mul_le_mul hpow hP.2.2.2.1.le (norm_nonneg _) (by positivity)
        _ = D * |x - y| ^ (n - 1) := by rw [hD_def]; ring
    have hbd_f : ∀ x : ℝ, x ∈ ball y ε → c * |x - y| ^ n ≤ ‖f (x : ℂ)‖ := by
      intro x hx
      have hz := real_ball hx
      have hP := hεP _ hz
      rw [hP.1, smul_eq_mul, norm_mul, norm_pow, norm_ofReal_sub, mul_comm]
      exact mul_le_mul_of_nonneg_left hP.2.1.le (by positivity)
    have hfc : ContinuousOn f U := hf.continuousOn
    have hdfc : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
    refine ⟨min ε 1, lt_min hε one_pos, 2 ^ (n + 3) * D / c, by positivity,
      fun a b hab hsub => ?_⟩
    have hsubε : Icc a b ⊆ ball y ε := hsub.trans (ball_subset_ball (min_le_left _ _))
    have hsub1 : ∀ x ∈ Icc a b, |x - y| < 1 := by
      intro x hx
      have := hsub hx
      rw [mem_ball, Real.dist_eq] at this
      exact this.trans_le (min_le_right _ _)
    have hsubU : ∀ x ∈ Icc a b, (x : ℂ) ∈ U := fun x hx => (hεP _ (real_ball (hsubε hx))).2.2.2.2.2
    set d : ℝ := max |a - y| |b - y| with hd_def
    have hdnn : 0 ≤ d := le_max_of_le_left (abs_nonneg _)
    have hd1 : d ≤ 1 := by
      have h1 := hsub1 a ⟨le_rfl, hab.le⟩
      have h2 := hsub1 b ⟨hab.le, le_rfl⟩
      exact (max_lt h1 h2).le
    have hLd : b - a ≤ 2 * d := by
      have h1 : b - y ≤ |b - y| := le_abs_self _
      have h2 : -(a - y) ≤ |a - y| := neg_le_abs _
      have h3 : |a - y| ≤ d := le_max_left _ _
      have h4 : |b - y| ≤ d := le_max_right _ _
      linarith
    have hxd : ∀ x ∈ Icc a b, |x - y| ≤ d := by
      intro x hx
      rw [abs_le]
      have h1 : b - y ≤ |b - y| := le_abs_self _
      have h2 : -(a - y) ≤ |a - y| := neg_le_abs _
      have h3 : |a - y| ≤ d := le_max_left _ _
      have h4 : |b - y| ≤ d := le_max_right _ _
      constructor <;> linarith [hx.1, hx.2]
    have hupper : (∫ x in a..b, ‖deriv f (x : ℂ)‖) ≤ (b - a) * (D * d ^ (n - 1)) := by
      have := intervalIntegral.integral_mono_on hab.le (ii_of_sub hdfc hab.le hsubU)
        intervalIntegrable_const (fun x hx => (hbd_d x (hsubε hx) (hsub1 x hx).le).trans
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hxd x hx) _) hD))
      simp only [intervalIntegral.integral_const, smul_eq_mul] at this
      exact this
    have hlower : (b - a) / 4 * (c * (d / 2) ^ n) ≤ ∫ x in a..b, ‖f (x : ℂ)‖ := by
      have hfi := ii_of_sub hfc hab.le hsubU
      rcases le_total |a - y| |b - y| with h | h
      · have hdb : d = |b - y| := max_eq_right h
        have key := lower_aux (φ := fun x : ℝ => ‖f (x : ℂ)‖) (p := b - (b - a) / 4) (q := b)
          (κ := c * (d / 2) ^ n) (by linarith) (by linarith) le_rfl hfi (fun x => norm_nonneg _)
          (by
            intro x hx
            have hx' : x ∈ Icc a b := ⟨by linarith [hx.1], hx.2⟩
            refine le_trans ?_ (hbd_f x (hsubε hx'))
            apply mul_le_mul_of_nonneg_left _ hc.le
            apply pow_le_pow_left₀ (by linarith)
            have h1 : |b - y| - |x - y| ≤ |(b - y) - (x - y)| := abs_sub_abs_le_abs_sub _ _
            have h2 : |(b - y) - (x - y)| = b - x := by
              rw [show (b - y) - (x - y) = b - x by ring]
              exact abs_of_nonneg (by linarith [hx.2])
            linarith [hx.1])
        convert key using 1
        ring
      · have hda : d = |a - y| := max_eq_left h
        have key := lower_aux (φ := fun x : ℝ => ‖f (x : ℂ)‖) (p := a) (q := a + (b - a) / 4)
          (κ := c * (d / 2) ^ n) le_rfl (by linarith) (by linarith) hfi (fun x => norm_nonneg _)
          (by
            intro x hx
            have hx' : x ∈ Icc a b := ⟨hx.1, by linarith [hx.2]⟩
            refine le_trans ?_ (hbd_f x (hsubε hx'))
            apply mul_le_mul_of_nonneg_left _ hc.le
            apply pow_le_pow_left₀ (by linarith)
            have h1 : |a - y| - |x - y| ≤ |(a - y) - (x - y)| := abs_sub_abs_le_abs_sub _ _
            have h2 : |(a - y) - (x - y)| = x - a := by
              rw [show (a - y) - (x - y) = -(x - a) by ring, abs_neg]
              exact abs_of_nonneg (by linarith [hx.1])
            linarith [hx.2])
        convert key using 1
        ring
    have hba : 0 < b - a := sub_pos.2 hab
    calc (∫ x in a..b, ‖deriv f (x : ℂ)‖) ≤ (b - a) * (D * d ^ (n - 1)) := hupper
      _ ≤ (2 * d) * (D * d ^ (n - 1)) := mul_le_mul_of_nonneg_right hLd (by positivity)
      _ = 2 * D * (d * d ^ (n - 1)) := by ring
      _ ≤ 2 * D * d ^ n := mul_le_mul_of_nonneg_left (mul_pow_pred_le hd1 n) (by positivity)
      _ = (2 ^ (n + 3) * D / c) / (b - a) * ((b - a) / 4 * (c * (d / 2) ^ n)) := by
          rw [div_pow, pow_add]
          field_simp
          ring
      _ ≤ (2 ^ (n + 3) * D / c) / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ := by
          apply mul_le_mul_of_nonneg_left hlower
          positivity

end OMA.P_mo_439821

/-- The affirmative answer to MathOverflow 439821. First the local estimate at each point of `[0,1]`.
Then a finite subcover with a Lebesgue number `δ` and the sum `K` of the local constants. Finally each
`[a,b]` is cut into `m + 1` equal pieces shorter than `δ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_439821.main := by
  intro U hU h01 f hf
  have h01' : ∀ x ∈ Icc (0 : ℝ) 1, (x : ℂ) ∈ U := fun x hx => h01 (mem_image_of_mem _ hx)
  have hfc : ContinuousOn f U := hf.continuousOn
  have hdfc : ContinuousOn (deriv f) U := (hf.deriv hU).continuousOn
  have hloc : ∀ y ∈ Icc (0 : ℝ) 1, ∃ r > 0, ∃ C ≥ (0 : ℝ), ∀ a b : ℝ, a < b →
      Icc a b ⊆ ball y r →
      (∫ x in a..b, ‖deriv f (x : ℂ)‖) ≤ C / (b - a) * ∫ x in a..b, ‖f (x : ℂ)‖ :=
    fun y hy => OMA.P_mo_439821.local_est hU hf (h01' y hy)
  choose! r hr C hC hineq using hloc
  obtain ⟨t, ht⟩ := isCompact_Icc.elim_finite_subcover
    (fun i : Icc (0 : ℝ) 1 => ball i.1 (r i.1)) (fun _ => isOpen_ball)
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩)
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric
    (c := fun i : t => ball i.1.1 (r i.1.1)) isCompact_Icc (fun _ => isOpen_ball)
    (by
      intro x hx
      have hx' := ht hx
      simp only [mem_iUnion] at hx' ⊢
      obtain ⟨i, hi, hxi⟩ := hx'
      exact ⟨⟨i, hi⟩, hxi⟩)
  set K : ℝ := ∑ i ∈ t, C i.1 with hK
  have hKnn : 0 ≤ K := Finset.sum_nonneg (fun i _ => hC i.1 i.2)
  have hCK : ∀ i ∈ t, C i.1 ≤ K := fun i hi =>
    Finset.single_le_sum (f := fun j : Icc (0 : ℝ) 1 => C j.1) (fun j _ => hC j.1 j.2) hi
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨((m : ℝ) + 1) * K, fun a b ha hab hb => ?_⟩
  have hba : 0 < b - a := sub_pos.2 hab
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (b - a) / ((m : ℝ) + 1) := ⟨_, rfl⟩
  have hhpos : 0 < h := by rw [hh]; positivity
  have hhδ : h < δ := by
    calc h = (b - a) / ((m : ℝ) + 1) := hh
      _ ≤ 1 / ((m : ℝ) + 1) := by gcongr; linarith
      _ < δ := hm
  have hMh : ((m : ℝ) + 1) * h = b - a := by rw [hh]; field_simp
  obtain ⟨pt, hpt⟩ : ∃ pt : ℕ → ℝ, pt = fun k : ℕ => a + (k : ℝ) * h := ⟨_, rfl⟩
  have hpt0 : pt 0 = a := by simp [hpt]
  have hptN : pt (m + 1) = b := by
    rw [hpt]
    simp only [Nat.cast_add, Nat.cast_one]
    linarith [hMh]
  have hpt_succ : ∀ k, pt (k + 1) = pt k + h := by
    intro k
    rw [hpt]
    simp only [Nat.cast_add, Nat.cast_one]
    ring
  have hpt_mem : ∀ k ≤ m + 1, pt k ∈ Icc (0 : ℝ) 1 := by
    intro k hk
    have hk' : (k : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hk
    have h1 : 0 ≤ (k : ℝ) * h := by positivity
    have h2 : (k : ℝ) * h ≤ ((m : ℝ) + 1) * h := mul_le_mul_of_nonneg_right hk' hhpos.le
    rw [hpt]
    constructor <;> simp only <;> linarith
  have hpiece_sub : ∀ k < m + 1, Icc (pt k) (pt (k + 1)) ⊆ Icc 0 1 := fun k hk =>
    Icc_subset_Icc (hpt_mem k hk.le).1 (hpt_mem (k + 1) hk).2
  have hint_f : ∀ k < m + 1,
      IntervalIntegrable (fun x : ℝ => ‖f (x : ℂ)‖) volume (pt k) (pt (k + 1)) :=
    fun k hk => OMA.P_mo_439821.ii_of_sub hfc (by rw [hpt_succ k]; linarith)
      (fun x hx => h01' x (hpiece_sub k hk hx))
  have hint_df : ∀ k < m + 1,
      IntervalIntegrable (fun x : ℝ => ‖deriv f (x : ℂ)‖) volume (pt k) (pt (k + 1)) :=
    fun k hk => OMA.P_mo_439821.ii_of_sub hdfc (by rw [hpt_succ k]; linarith)
      (fun x hx => h01' x (hpiece_sub k hk hx))
  have hpiece : ∀ k < m + 1, (∫ x in pt k..pt (k + 1), ‖deriv f (x : ℂ)‖) ≤
      ((m : ℝ) + 1) * K / (b - a) * ∫ x in pt k..pt (k + 1), ‖f (x : ℂ)‖ := by
    intro k hk
    obtain ⟨i, hi⟩ := hleb (pt k) (hpt_mem k hk.le)
    have hsub : Icc (pt k) (pt (k + 1)) ⊆ ball i.1.1 (r i.1.1) := by
      intro x hx
      apply hi
      rw [hpt_succ k] at hx
      rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hx.1])]
      linarith [hx.2]
    have hlt : pt k < pt (k + 1) := by rw [hpt_succ k]; linarith
    have h1 := hineq i.1.1 i.1.2 (pt k) (pt (k + 1)) hlt hsub
    have hlen : pt (k + 1) - pt k = h := by rw [hpt_succ k]; ring
    rw [hlen] at h1
    refine h1.trans (mul_le_mul_of_nonneg_right ?_
      (intervalIntegral.integral_nonneg hlt.le (fun x _ => norm_nonneg _)))
    rw [div_le_div_iff₀ hhpos hba]
    have hCi := hCK i.1 i.2
    calc C i.1.1 * (b - a) = C i.1.1 * (((m : ℝ) + 1) * h) := by rw [hMh]
      _ ≤ K * (((m : ℝ) + 1) * h) := mul_le_mul_of_nonneg_right hCi (by positivity)
      _ = ((m : ℝ) + 1) * K * h := by ring
  have hsum_df := intervalIntegral.sum_integral_adjacent_intervals hint_df
  have hsum_f := intervalIntegral.sum_integral_adjacent_intervals hint_f
  rw [hpt0, hptN] at hsum_df hsum_f
  rw [← hsum_df, ← hsum_f, Finset.mul_sum]
  exact Finset.sum_le_sum (fun k hk => hpiece k (Finset.mem_range.1 hk))
