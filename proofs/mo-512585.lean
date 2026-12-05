import OMAStatements.S_mo_512585

/-!
Proof that `-1` is not an asymptotic value of `f = (A / B) * exp P`.

Write `κ x = x / conj x` (the square of the direction of `x`); it is multiplicative, continuous
away from `0`, and `κ (exp w) = exp (2 i Im w)`. Suppose `f → -1` along a curve `z(t) → ∞`, and
let `d = deg P`.

* For `z ≠ 0`, `p(z) = p.reverse(1/z) * z ^ deg p`, and `p.reverse(1/z)` tends to the leading
  coefficient of `p`. Taking logarithms of `|f| → 1` gives `Re P(z) = O(log |z|)`, hence
  `Re P(z) / |P(z)| → 0`.
* Therefore `κ (P z) → -1`, so `κ (z ^ d)` converges to a nonzero limit, and so does
  `κ (A z / B z) ^ d`, which is a product of powers of `κ (z ^ d)` and convergent factors.
* Since `κ (f) → κ (-1) = 1`, the quotient `κ (exp (P z)) ^ d = exp (i * 2 d Im P z)` converges.
* But `θ(t) = 2 d Im P(z(t))` is continuous with `|θ| → ∞` (because `|P| → ∞` and
  `Re P / |P| → 0`), so by the intermediate value theorem `exp (i θ)` takes two antipodal values
  at arbitrarily large times and cannot converge (`no_limit`).
-/

open Filter Topology Polynomial ComplexConjugate

namespace OMA.P512585

/-- `κ x = x / conj x`, the square of the direction of `x`. -/
noncomputable def κ (x : ℂ) : ℂ := x / conj x

lemma κ_mul (x y : ℂ) : κ (x * y) = κ x * κ y := by simp [κ, mul_div_mul_comm]

lemma κ_div (x y : ℂ) : κ (x / y) = κ x / κ y := by simp [κ, div_div_div_comm]

lemma κ_pow (x : ℂ) (n : ℕ) : κ (x ^ n) = κ x ^ n := by simp [κ, div_pow]

lemma κ_ne_zero {x : ℂ} (hx : x ≠ 0) : κ x ≠ 0 :=
  div_ne_zero hx ((_root_.map_ne_zero _).mpr hx)

lemma κ_exp (x : ℂ) : κ (Complex.exp x) = Complex.exp (((2 * x.im : ℝ) : ℂ) * Complex.I) := by
  rw [κ, ← Complex.exp_conj, ← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp
  ring

lemma κ_tendsto {α : Type*} {l : Filter α} {g : α → ℂ} {x : ℂ} (hg : Tendsto g l (𝓝 x))
    (hx : x ≠ 0) : Tendsto (fun t => κ (g t)) l (𝓝 (κ x)) :=
  hg.div ((Complex.continuous_conj.tendsto x).comp hg) ((_root_.map_ne_zero _).mpr hx)

lemma norm_κ_add_one {x : ℂ} (hx : x ≠ 0) : ‖κ x - (-1)‖ = 2 * |x.re / ‖x‖| := by
  have hc : conj x ≠ 0 := (_root_.map_ne_zero _).mpr hx
  rw [κ, sub_neg_eq_add, div_add_one hc, Complex.add_conj, norm_div, Complex.norm_conj, abs_div,
    abs_norm]
  simp [mul_div_assoc]

/-- `exp (i θ(t))` has no limit when `θ` is continuous and `|θ| → ∞`. -/
lemma no_limit (θ : ℝ → ℝ) (hθ : Continuous θ) (h : Tendsto (fun t => |θ t|) atTop atTop)
    (η : ℂ) : ¬ Tendsto (fun t => Complex.exp ((θ t : ℂ) * Complex.I)) atTop (𝓝 η) := by
  intro hη
  obtain ⟨T, hT⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hη 1 one_pos)
  obtain ⟨t, ht, htT⟩ := ((h.eventually_ge_atTop (|θ T| + Real.pi)).and
    (eventually_ge_atTop T)).exists
  have hx : ∃ x ∈ Set.uIcc (θ T) (θ t),
      Complex.exp ((x : ℂ) * Complex.I) = -Complex.exp ((θ T : ℂ) * Complex.I) := by
    rcases le_total 0 (θ t) with h0 | h0
    · rw [abs_of_nonneg h0] at ht
      refine ⟨θ T + Real.pi, Set.mem_uIcc.mpr (Or.inl ⟨by linarith [Real.pi_pos], ?_⟩), ?_⟩
      · linarith [le_abs_self (θ T)]
      · push_cast
        rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]; ring
    · rw [abs_of_nonpos h0] at ht
      refine ⟨θ T - Real.pi, Set.mem_uIcc.mpr (Or.inr ⟨?_, by linarith [Real.pi_pos]⟩), ?_⟩
      · linarith [neg_abs_le (θ T)]
      · push_cast
        rw [sub_mul, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
  obtain ⟨x, hxm, hxe⟩ := hx
  obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc (hθ.continuousOn) hxm
  rw [Set.uIcc_of_le htT] at hs
  have h1 := hT T le_rfl
  have h2 := hT s hs.1
  rw [hxe] at h2
  rw [dist_eq_norm] at h1 h2
  have h3 : ‖Complex.exp ((θ T : ℂ) * Complex.I)‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have h4 : (2 : ℂ) * Complex.exp ((θ T : ℂ) * Complex.I) =
      (Complex.exp ((θ T : ℂ) * Complex.I) - η) - (-Complex.exp ((θ T : ℂ) * Complex.I) - η) := by
    ring
  have h5 := norm_sub_le (Complex.exp ((θ T : ℂ) * Complex.I) - η)
    (-Complex.exp ((θ T : ℂ) * Complex.I) - η)
  rw [← h4, norm_mul, h3] at h5
  norm_num at h5
  linarith

/-- `p(z) = p.reverse(z⁻¹) * z ^ deg p` for `z ≠ 0`. -/
lemma eval_eq (p : ℂ[X]) {z : ℂ} (hz : z ≠ 0) :
    p.eval z = p.reverse.eval z⁻¹ * z ^ p.natDegree := by
  let _ := invertibleOfNonzero hz
  have := eval₂_reverse_mul_pow (RingHom.id ℂ) z p
  rw [invOf_eq_inv] at this
  exact this.symm

/-- `p.reverse(z⁻¹)` tends to the leading coefficient of `p` as `z → ∞`. -/
lemma tendsto_rev (p : ℂ[X]) {z : ℝ → ℂ} (hz : Tendsto (fun t => ‖z t‖) atTop atTop) :
    Tendsto (fun t => p.reverse.eval (z t)⁻¹) atTop (𝓝 p.leadingCoeff) := by
  have h0 : Tendsto (fun t => (z t)⁻¹) atTop (𝓝 0) :=
    tendsto_inv₀_cobounded.comp (tendsto_norm_atTop_iff_cobounded.mp hz)
  have := (p.reverse.continuous.tendsto 0).comp h0
  rwa [← coeff_zero_eq_eval_zero, coeff_zero_reverse] at this

end OMA.P512585

open OMA.P512585 OMA.S_mo_512585

theorem OMA.solution : type_of% @OMA.S_mo_512585.main := by
  rintro A B P hB hAB hP ⟨γ, hγc, hγ, hγf⟩
  -- extend the curve to a continuous map on `ℝ`
  let z : ℝ → ℂ := fun t => γ (max t 0)
  have hzc : Continuous z :=
    hγc.comp_continuous (continuous_id.max continuous_const) fun t => le_max_right t 0
  have hzγ : ∀ᶠ t in atTop, z t = γ t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    simp [z, max_eq_left ht]
  have hz : Tendsto (fun t => ‖z t‖) atTop atTop :=
    hγ.congr' (hzγ.mono fun t ht => by simp only [ht])
  let f : ℝ → ℂ := fun t => A.eval (z t) / B.eval (z t) * Complex.exp (P.eval (z t))
  have hf : Tendsto f atTop (𝓝 (-1)) := hγf.congr' (hzγ.mono fun t ht => by simp only [f, ht])
  -- degrees and leading coefficients
  have hA : A ≠ 0 := fun h => hAB 0 (by simp [h])
  have hd : P.natDegree ≠ 0 := fun h => by
    obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h
    exact hP c hc.symm
  have ha := leadingCoeff_ne_zero.mpr hA
  have hb := leadingCoeff_ne_zero.mpr hB
  have hc : P.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr fun h => hd (by simp [h])
  have hα := tendsto_rev A hz
  have hβ := tendsto_rev B hz
  have hπ := tendsto_rev P hz
  have ev0 : ∀ᶠ t in atTop, z t ≠ 0 ∧ A.reverse.eval (z t)⁻¹ ≠ 0 ∧ B.reverse.eval (z t)⁻¹ ≠ 0 ∧
      P.reverse.eval (z t)⁻¹ ≠ 0 := by
    filter_upwards [hz.eventually_gt_atTop 0, hα.eventually_ne ha, hβ.eventually_ne hb,
      hπ.eventually_ne hc] with t h1 h2 h3 h4
    exact ⟨norm_pos_iff.mp h1, h2, h3, h4⟩
  -- Step 1: `Re P / |P| → 0` along the curve
  have hρ : Tendsto (fun t => (P.eval (z t)).re / ‖P.eval (z t)‖) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t => Real.log ‖f t‖) atTop (𝓝 0) := by
      simpa using hf.norm.log (by simp)
    have h2 := hα.norm.log (norm_ne_zero_iff.mpr ha)
    have h3 := hβ.norm.log (norm_ne_zero_iff.mpr hb)
    have h4 : Tendsto (fun t => (‖z t‖ ^ P.natDegree)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop hd).comp hz)
    have h5 : Tendsto (fun t => Real.log ‖z t‖ / ‖z t‖ ^ P.natDegree) atTop (𝓝 0) := by
      have := (isLittleO_log_rpow_atTop (r := P.natDegree) (by positivity)).tendsto_div_nhds_zero
      simp only [Real.rpow_natCast] at this
      exact this.comp hz
    have h6 := (((h1.add h3).sub h2).mul h4 |>.add
      (h5.const_mul ((B.natDegree : ℝ) - A.natDegree))).div hπ.norm
      (norm_ne_zero_iff.mpr hc)
    simp only [add_zero, zero_add, mul_zero, zero_div] at h6
    refine h6.congr' ?_
    filter_upwards [ev0] with t ⟨hz0, hα0, hβ0, hπ0⟩
    have hx : ‖z t‖ ≠ 0 := norm_ne_zero_iff.mpr hz0
    have hα1 := norm_ne_zero_iff.mpr hα0
    have hβ1 := norm_ne_zero_iff.mpr hβ0
    have hπ1 := norm_ne_zero_iff.mpr hπ0
    have e1 : Real.log ‖f t‖ = Real.log ‖A.reverse.eval (z t)⁻¹‖ + A.natDegree * Real.log ‖z t‖
        - (Real.log ‖B.reverse.eval (z t)⁻¹‖ + B.natDegree * Real.log ‖z t‖)
        + (P.eval (z t)).re := by
      simp only [f]
      rw [norm_mul, norm_div, Complex.norm_exp, eval_eq A hz0, eval_eq B hz0, norm_mul, norm_mul,
        norm_pow, norm_pow, Real.log_mul (div_ne_zero (mul_ne_zero hα1 (pow_ne_zero _ hx))
          (mul_ne_zero hβ1 (pow_ne_zero _ hx))) (Real.exp_pos _).ne',
        Real.log_div (mul_ne_zero hα1 (pow_ne_zero _ hx)) (mul_ne_zero hβ1 (pow_ne_zero _ hx)),
        Real.log_mul hα1 (pow_ne_zero _ hx), Real.log_mul hβ1 (pow_ne_zero _ hx), Real.log_pow,
        Real.log_pow, Real.log_exp]
    have e2 : (P.eval (z t)).re = Real.log ‖f t‖ + Real.log ‖B.reverse.eval (z t)⁻¹‖
        - Real.log ‖A.reverse.eval (z t)⁻¹‖
        + ((B.natDegree : ℝ) - A.natDegree) * Real.log ‖z t‖ := by
      rw [e1]; ring
    have e3 : ‖P.eval (z t)‖ = ‖P.reverse.eval (z t)⁻¹‖ * ‖z t‖ ^ P.natDegree := by
      rw [eval_eq P hz0, norm_mul, norm_pow]
    show ((Real.log ‖f t‖ + Real.log ‖B.reverse.eval (z t)⁻¹‖ -
      Real.log ‖A.reverse.eval (z t)⁻¹‖) * (‖z t‖ ^ P.natDegree)⁻¹ +
      ((B.natDegree : ℝ) - A.natDegree) * (Real.log ‖z t‖ / ‖z t‖ ^ P.natDegree)) /
      ‖P.reverse.eval (z t)⁻¹‖ = (P.eval (z t)).re / ‖P.eval (z t)‖
    rw [e3, e2]
    field_simp
  -- Step 2: `κ (P z) → -1`, hence `κ (z ^ deg P)` converges to a nonzero limit
  have hPinf := P.tendsto_norm_atTop (natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero hd)) hz
  have hP0 : ∀ᶠ t in atTop, P.eval (z t) ≠ 0 :=
    (hPinf.eventually_gt_atTop 0).mono fun t ht => norm_pos_iff.mp ht
  have hκP : Tendsto (fun t => κ (P.eval (z t))) atTop (𝓝 (-1)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (Tendsto.congr' ?_
      (by simpa using hρ.abs.const_mul 2 : Tendsto (fun t => 2 * |(P.eval (z t)).re /
        ‖P.eval (z t)‖|) atTop (𝓝 0)))
    filter_upwards [hP0] with t ht
    rw [norm_κ_add_one ht]
  have hκc := κ_ne_zero hc
  have hω : Tendsto (fun t => κ (z t ^ P.natDegree)) atTop (𝓝 (-1 / κ P.leadingCoeff)) := by
    refine (hκP.div (κ_tendsto hπ hc) hκc).congr' ?_
    filter_upwards [ev0] with t ⟨hz0, _, _, hπ0⟩
    simp only [Pi.div_apply]
    rw [eval_eq P hz0, κ_mul, mul_div_cancel_left₀ _ (κ_ne_zero hπ0)]
  have hω0 : -1 / κ P.leadingCoeff ≠ 0 := div_ne_zero (by norm_num) hκc
  -- Step 3: `κ (A z / B z) ^ deg P` converges to a nonzero limit
  have hR := ((κ_tendsto hα ha).div (κ_tendsto hβ hb) (κ_ne_zero hb)).pow P.natDegree |>.mul
    ((hω.pow A.natDegree).div (hω.pow B.natDegree) (pow_ne_zero B.natDegree hω0))
  have hR' : Tendsto (fun t => κ (A.eval (z t) / B.eval (z t)) ^ P.natDegree) atTop
      (𝓝 ((κ A.leadingCoeff / κ B.leadingCoeff) ^ P.natDegree *
        ((-1 / κ P.leadingCoeff) ^ A.natDegree / (-1 / κ P.leadingCoeff) ^ B.natDegree))) := by
    refine hR.congr' ?_
    filter_upwards [ev0] with t ⟨hz0, _, _, _⟩
    simp only [Pi.div_apply]
    rw [eval_eq A hz0, eval_eq B hz0, κ_div, κ_mul, κ_mul, κ_pow, κ_pow, κ_pow]
    ring
  -- Step 4: `κ (exp (P z)) ^ deg P = exp (i * 2 (deg P) Im P z)` converges, a contradiction
  have hf1 : Tendsto (fun t => κ (f t) ^ P.natDegree) atTop (𝓝 1) := by
    simpa [κ] using (κ_tendsto hf (by norm_num)).pow P.natDegree
  have hE := hf1.div hR' (mul_ne_zero
    (pow_ne_zero P.natDegree (div_ne_zero (κ_ne_zero ha) (κ_ne_zero hb)))
    (div_ne_zero (pow_ne_zero A.natDegree hω0) (pow_ne_zero B.natDegree hω0)))
  let θ : ℝ → ℝ := fun t => 2 * P.natDegree * (P.eval (z t)).im
  have hθc : Continuous θ :=
    continuous_const.mul (Complex.continuous_im.comp (P.continuous.comp hzc))
  refine no_limit θ hθc ?_ _ (hE.congr' ?_)
  · -- `|θ| → ∞`
    refine tendsto_atTop_mono' _ ?_ hPinf
    filter_upwards [hρ.abs.eventually_lt_const (by norm_num : |(0 : ℝ)| < 1 / 2), hP0] with t h1 h2
    have h3 : 0 < ‖P.eval (z t)‖ := norm_pos_iff.mpr h2
    rw [abs_div, abs_norm, div_lt_iff₀ h3] at h1
    have h4 := Complex.norm_le_abs_re_add_abs_im (P.eval (z t))
    have h5 : (1 : ℝ) ≤ P.natDegree := by exact_mod_cast Nat.pos_of_ne_zero hd
    have h6 : |θ t| = 2 * P.natDegree * |(P.eval (z t)).im| := by
      simp only [θ]
      rw [abs_mul, abs_of_nonneg (by positivity)]
    show ‖P.eval (z t)‖ ≤ |θ t|
    rw [h6]
    nlinarith [abs_nonneg (P.eval (z t)).im]
  · filter_upwards [ev0] with t ⟨hz0, hα0, hβ0, _⟩
    have hR0 : A.eval (z t) / B.eval (z t) ≠ 0 := by
      rw [eval_eq A hz0, eval_eq B hz0]
      exact div_ne_zero (mul_ne_zero hα0 (pow_ne_zero _ hz0)) (mul_ne_zero hβ0 (pow_ne_zero _ hz0))
    simp only [f, Pi.div_apply]
    rw [κ_mul, mul_pow, mul_div_cancel_left₀ _ (pow_ne_zero P.natDegree (κ_ne_zero hR0)), κ_exp,
      ← Complex.exp_nat_mul]
    congr 1
    simp only [θ]
    push_cast
    ring
