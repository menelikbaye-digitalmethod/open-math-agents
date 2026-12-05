import OMAStatements.S_arxiv_2411_15522

open MeasureTheory Set Filter OMA.S_arxiv_2411_15522
open scoped Topology ContDiff

private lemma modeGap (b n h : ℝ) (hh : 0 < h) (hs : h ≤ 1/2) (hb : 0 ≤ b) :
    ∃ l, 1-h ≤ l ∧ l+h/4 ≤ 1 ∧ ∀ r ∈ Icc l (l+h/4), b*h/4 ≤ |b*r^2-n| := by
  let m := 1-h/2
  have spread {x y : ℝ} (hx : 1/2 ≤ x) (hy : 1/2 ≤ y) (hg : h/4 ≤ y-x) :
      h/4 ≤ y^2-x^2 := by
    have hp := mul_nonneg (show 0 ≤ y-x by linarith) (show 0 ≤ y+x-1 by linarith)
    nlinarith
  by_cases hn : n ≤ b*m^2
  · refine ⟨1-h/4, by linarith, by linarith, ?_⟩
    rintro r ⟨hl,hr⟩
    have hd := spread (x := m) (y := r) (by dsimp [m]; linarith) (by linarith)
      (by dsimp [m]; linarith)
    exact (show b*h/4 ≤ b*r^2-n by nlinarith [mul_le_mul_of_nonneg_left hd hb]).trans
      (le_abs_self _)
  · refine ⟨1-h, le_rfl, by linarith, ?_⟩
    rintro r ⟨hl,hr⟩
    have hd := spread (x := r) (y := m) (by linarith) (by dsimp [m]; linarith)
      (by dsimp [m]; linarith)
    exact (show b*h/4 ≤ -(b*r^2-n) by nlinarith [mul_le_mul_of_nonneg_left hd hb]).trans
      (neg_le_abs _)

private lemma profileBound (b M h : ℝ) (hh : 0 < h) (hs : h ≤ 1/2)
    (hM : h*M ≤ 1/64) (hb : 4/h^2 ≤ b) (n : ℤ) (f : ℝ → ℝ) (hp : Profile f) :
    M ≤ radialEnergy b n f := by
  obtain ⟨hf, h1, ε, hε, hz⟩ := hp
  let q := fun r : ℝ => b*r - (n : ℝ)/max r ε
  let D := fun r : ℝ => ((deriv f r)^2 + (q r)^2 * (f r)^2) * r
  have hq : Continuous q := by
    dsimp [q]
    exact (continuous_const.mul continuous_id).sub
      (continuous_const.div (continuous_id.max continuous_const) (fun r => (hε.trans_le (le_max_right r ε)).ne'))
  have hd := hf.continuous_deriv (by simp)
  have hD : Continuous D := ((hd.pow 2).add ((hq.pow 2).mul (hf.continuous.pow 2))).mul continuous_id
  have hid : radialEnergy b n f = ∫ r in (0:ℝ)..1, D r := by
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le zero_le_one] at hr
    by_cases hrε : r ≤ ε
    · simp [D, hz r ⟨hr.1,hrε⟩]
    · simp [D, q, max_eq_left (le_of_not_ge hrε)]
  rw [hid]
  by_contra! low
  have posD {r : ℝ} (hr : 0 ≤ r) : 0 ≤ D r := by dsimp [D]; positivity
  have subint {a c : ℝ} (ha : 0 ≤ a) (hac : a ≤ c) (hc : c ≤ 1) :
      (∫ r in a..c, D r) ≤ ∫ r in (0:ℝ)..1, D r :=
    intervalIntegral.integral_mono_interval ha hac hc
      ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr => posD hr.1.le))
      (hD.intervalIntegrable _ _)
  have positiveF (r : ℝ) (hr : 1-h ≤ r) (hr' : r ≤ 1) : 1/2 ≤ f r := by
    have major (x : ℝ) (hx : x ∈ Icc r 1) : deriv f x ≤ 2*h*D x + 1/(4*h) := by
      have hpot : 0 ≤ (q x)^2 * (f x)^2 := by positivity
      have half : 1/2 ≤ x := by linarith [hx.1]
      have hbase : (deriv f x)^2 ≤ 2*D x := by
        dsimp [D]
        nlinarith only [mul_nonneg (sq_nonneg (deriv f x)) (sub_nonneg.mpr half),
          mul_nonneg hpot (show 0 ≤ x by linarith)]
      have young : deriv f x ≤ h*(deriv f x)^2 + 1/(4*h) := by
        have H := sq_nonneg (h * deriv f x - 1/2)
        apply (le_of_mul_le_mul_left (a := h) _ hh)
        field_simp <;> nlinarith only [H]
      linarith [mul_le_mul_of_nonneg_left hbase hh.le]
    have hi := intervalIntegral.integral_mono_on (μ := volume) hr' (hd.intervalIntegrable _ _)
      (((continuous_const.mul hD).add continuous_const).intervalIntegrable _ _) major
    simp only [Pi.add_apply, Pi.mul_apply] at hi
    rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => (hf.differentiable (by simp)).differentiableAt)
      (hd.intervalIntegrable _ _), intervalIntegral.integral_add (f := fun x => 2*h*D x) (g := fun _ => 1/(4*h))
      ((continuous_const.mul hD).intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, h1] at hi
    have he := (subint (show 0 ≤ r by linarith) hr' le_rfl).trans low.le
    have hc : (1-r) * (1/(4*h)) ≤ 1/4 := by
      rw [mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    simp only [smul_eq_mul] at hi
    nlinarith only [hi, hc, hM, mul_le_mul_of_nonneg_left he hh.le]
  obtain ⟨l, hl, hle, hgap⟩ := modeGap b n h hh hs ((by positivity : 0 < 4/h^2).le.trans hb)
  have mag : 1/h ≤ b*h/4 := by
    have H := (div_le_iff₀ (sq_pos_of_pos hh)).mp hb
    apply (div_le_iff₀ hh).mpr
    nlinarith only [H]
  have point (r : ℝ) (hr : r ∈ Icc l (l+h/4)) : (1/h)^2 / 8 ≤ D r := by
    have hr' : 1/2 ≤ r := by linarith [hr.1]
    have hr1 : r ≤ 1 := hr.2.trans hle
    have hf' := positiveF r (hl.trans hr.1) hr1
    have heps : ε < r := by
      by_contra! h
      rw [hz r ⟨by linarith, h⟩] at hf'
      linarith
    have hprod : q r * r = b*r^2 - n := by
      dsimp [q]
      rw [max_eq_left heps.le]
      field_simp [ne_of_gt (show 0 < r by linarith)] <;> ring
    have big := mag.trans (hgap r hr)
    rw [← hprod, abs_mul, abs_of_nonneg (show 0 ≤ r by linarith)] at big
    have hq' : 1/h ≤ |q r| := big.trans (by nlinarith [mul_nonneg (abs_nonneg (q r)) (sub_nonneg.mpr hr1)])
    have hq2 : (1/h)^2 ≤ (q r)^2 := by
      simpa using pow_le_pow_left₀ (by positivity : 0 ≤ 1/h) hq' 2
    have hf2 := pow_le_pow_left₀ (by norm_num : 0 ≤ (1/2:ℝ)) hf' 2
    have he := mul_le_mul hq2 hf2 (by positivity) (sq_nonneg (q r))
    dsimp [D]
    nlinarith only [mul_le_mul he hr' (by norm_num <;> positivity)
      (by positivity), mul_nonneg (sq_nonneg (deriv f r)) (show 0 ≤ r by linarith)]
  have hi := intervalIntegral.integral_mono_on (μ := volume) (show l ≤ l+h/4 by linarith)
    (continuous_const.intervalIntegrable _ _) (hD.intervalIntegrable _ _) point
  rw [intervalIntegral.integral_const] at hi
  simp only [smul_eq_mul] at hi
  have H := (hi.trans (subint (show 0 ≤ l by linarith) (by linarith) hle)).trans_lt low
  field_simp at H <;> nlinarith only [H, mul_le_mul_of_nonneg_left hM hh.le, hh]

theorem OMA.solution : type_of% @OMA.S_arxiv_2411_15522.main := by
  apply Filter.tendsto_atTop.2
  intro M
  let h : ℝ := 1/(64*(|M|+1))
  have hh : 0 < h := by dsimp [h]; positivity
  have hs : h ≤ 1/2 := by
    dsimp [h]
    rw [div_le_iff₀ (by positivity)]
    linarith [abs_nonneg M]
  have hM : h*M ≤ 1/64 := by
    dsimp [h]
    rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
    linarith [le_abs_self M]
  filter_upwards [Filter.eventually_ge_atTop (4/h^2)] with b hb
  apply le_csInf
  · let f := fun r : ℝ => Real.smoothTransition (2*r-1)
    refine ⟨_, 0, f, ⟨?_, ?_, 1/2, by norm_num, ?_⟩, rfl⟩
    · exact Real.smoothTransition.contDiff.comp (by fun_prop)
    · norm_num [f]
    · intro r hr
      exact Real.smoothTransition.zero_of_nonpos (by linarith [hr.2])
  · rintro _ ⟨n, f, hp, rfl⟩
    exact profileBound b M h hh hs hM hb n f hp
