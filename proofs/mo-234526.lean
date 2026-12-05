import OMAStatements.S_mo_234526

/-!
# Asymptotic analysis of generating functions

Source: https://mathoverflow.net/questions/234526

For the fourth derivative the singular power is -3/2 and its analytic factor
has nonzero value at zero. On a grid of N points we square a finite Fourier sum.
All frequency weights are nonnegative and the diagonal frequency has weight N².
Summing the singular bound over the grid gives an upper bound for each coefficient.
If the scaled coefficients had limsup zero, a geometric majorant would force the
scaled radial derivative to tend to zero, contradicting the local expansion.
-/

open Filter Finset Topology ComplexConjugate

namespace MO234526

/- Differentiating the convergent Puiseux expansion -/

section
open Complex Set

def representation (q : ℂ) (F : ℂ → ℂ) : Prop :=
  ∃ P B, AnalyticAt ℂ P 0 ∧ AnalyticAt ℂ B 0 ∧ B 0 ≠ 0 ∧
    ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0, F z = P z + (-z) ^ q * B z

lemma representation_deriv (q : ℂ) (hq : q ≠ 0) (F : ℂ → ℂ) (h : representation q F) :
    representation (q - 1) (deriv F) := by
  obtain ⟨P, B, hP, hB, hB0, hEq⟩ := h
  let S : Set ℂ := {z | z.re < 0}
  let R : ℂ → ℂ := fun z => P z + (-z) ^ q * B z
  let D : ℂ → ℂ := fun z => (-q) * B z + (-z) * deriv B z
  refine ⟨deriv P, D, ?_, ?_, ?_, ?_⟩
  · simpa using hP.iterated_deriv 1
  · have hBd : AnalyticAt ℂ (deriv B) 0 := by simpa using hB.iterated_deriv 1
    have hneg : AnalyticAt ℂ (fun z : ℂ => -z) 0 := by fun_prop
    exact (analyticAt_const.mul hB).add (hneg.mul hBd)
  · simpa [D] using mul_ne_zero (neg_ne_zero.mpr hq) hB0
  · obtain ⟨r, hr, hrEq⟩ := (Metric.nhdsWithin_basis_ball (x := (0 : ℂ)) (s := S)).mem_iff.mp hEq
    obtain ⟨rP, hrP, hPanalytic⟩ := hP.exists_ball_analyticOnNhd
    obtain ⟨rB, hrB, hBanalytic⟩ := hB.exists_ball_analyticOnNhd
    let ρ := min r (min rP rB)
    have hρ : 0 < ρ := lt_min hr (lt_min hrP hrB)
    let V : Set ℂ := Metric.ball 0 ρ ∩ S
    have hV : IsOpen V := Metric.isOpen_ball.inter (isOpen_lt continuous_re continuous_const)
    have hEqV : V.EqOn F R := by
      intro z hz
      exact hrEq ⟨Metric.ball_subset_ball (min_le_left _ _) hz.1, hz.2⟩
    have hDerivEq : V.EqOn (deriv F) (deriv R) := hEqV.deriv hV
    refine (Metric.nhdsWithin_basis_ball (x := (0 : ℂ)) (s := S)).mem_iff.mpr ⟨ρ, hρ, ?_⟩
    intro z hz
    have hzP : AnalyticAt ℂ P z := hPanalytic z (Metric.ball_subset_ball
      ((min_le_right r (min rP rB)).trans (min_le_left rP rB)) hz.1)
    have hzB : AnalyticAt ℂ B z := hBanalytic z (Metric.ball_subset_ball
      ((min_le_right r (min rP rB)).trans (min_le_right rP rB)) hz.1)
    have hzneg : -z ∈ Complex.slitPlane := by
      have hzr : z.re < 0 := hz.2
      apply Complex.mem_slitPlane_iff.mpr
      exact Or.inl (by simpa only [Complex.neg_re] using (neg_pos.mpr hzr : 0 < -z.re))
    have hPow : HasDerivAt (fun w : ℂ => (-w) ^ q) (-q * (-z) ^ (q - 1)) z := by
      have hp := (Complex.hasStrictDerivAt_cpow_const (c := q) hzneg).hasDerivAt.comp z (hasDerivAt_neg z)
      change HasDerivAt (fun w : ℂ => (-w) ^ q) ((q * (-z) ^ (q - 1)) * -1) z at hp
      simpa only [mul_neg_one, neg_mul] using hp
    have hR : HasDerivAt R
        (deriv P z + (-q * (-z) ^ (q - 1) * B z + (-z) ^ q * deriv B z)) z := by
      exact hzP.differentiableAt.hasDerivAt.add (hPow.mul hzB.differentiableAt.hasDerivAt)
    have hx : -z ≠ 0 := Complex.slitPlane_ne_zero hzneg
    have hpowfactor : (-z) ^ q = (-z) ^ (q - 1) * (-z) := by
      calc
        (-z) ^ q = (-z) ^ ((q - 1) + 1) := by rw [sub_add_cancel]
        _ = (-z) ^ (q - 1) * (-z) ^ (1 : ℂ) := Complex.cpow_add _ _ hx
        _ = _ := by simp
    change deriv F z = deriv P z + (-z) ^ (q - 1) * D z
    rw [hDerivEq hz, hR.deriv, hpowfactor]
    dsimp [D]
    ring

lemma fourth_representation (F : ℂ → ℂ) (h : representation (5 / 2) F) :
    representation (-(3 / 2)) (iteratedDeriv 4 F) := by
  have h1 := representation_deriv _ (by norm_num) _ h
  have h2 := representation_deriv _ (by norm_num) _ h1
  have h3 := representation_deriv _ (by norm_num) _ h2
  have h4 := representation_deriv _ (by norm_num) _ h3
  convert h4 using 1
  · norm_num
  · rw [iteratedDeriv_eq_iterate]
    rfl

end

/- Termwise differentiation in the open left half-plane -/

lemma exponential_bound (k : ℕ) (c : ℝ) (hc : c < 0) :
    ∃ K : ℝ, ∀ n : ℕ, (n : ℝ) ^ k * Real.exp ((n : ℝ) * c) ≤ K := by
  have hr : ‖Real.exp c‖ < 1 := by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_lt_one_iff.mpr hc
  have h : Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp c ^ n) :=
    summable_pow_mul_geometric_of_norm_lt_one k hr
  have hs : Summable (fun n : ℕ => (n : ℝ) ^ k * Real.exp ((n : ℝ) * c)) := by
    simpa only [Real.exp_nat_mul] using h
  exact ⟨_, fun n => hs.le_tsum n (fun j _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg j) k)
    (Real.exp_nonneg _))⟩

lemma series_fourth (a : ℕ → ℝ) (ha : ∀ n, 0 ≤ a n) (F : ℂ → ℂ)
    (hF : ∀ z : ℂ, z.re < 0 → HasSum (fun n : ℕ => (a n : ℂ) * Complex.exp (n * z)) (F z))
    (z : ℂ) (hz : z.re < 0) :
    HasSum (fun n : ℕ => (((n : ℝ) ^ 4 * a n : ℝ) : ℂ) * Complex.exp (n * z)) (iteratedDeriv 4 F z) := by
  let c := z.re / 4
  have hc : c < 0 := by dsimp [c]; linarith
  let s := {w : ℂ | w.re < 2 * c}
  have hs : IsOpen s := isOpen_lt Complex.continuous_re continuous_const
  have hzs : z ∈ s := by change z.re < 2 * (z.re / 4); linarith
  have hsneg {w : ℂ} (hw : w ∈ s) : w.re < 0 := lt_trans hw (by linarith : 2 * c < 0)
  let f := fun (n : ℕ) (w : ℂ) => (a n : ℂ) * Complex.exp (n * w)
  have hbase : Summable (fun n : ℕ => a n * Real.exp ((n : ℝ) * c)) := by
    apply Complex.summable_ofReal.mp
    simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_natCast] using
      (hF (c : ℂ) (by simpa using hc)).summable
  have hterm (n k : ℕ) {w : ℂ} (hw : w ∈ s) : iteratedDerivWithin k (f n) s w =
      (a n : ℂ) * ((n : ℂ) ^ k * Complex.exp ((n : ℂ) * w)) := by
    change iteratedDerivWithin k (fun v : ℂ => (a n : ℂ) * Complex.exp ((n : ℂ) * v)) s w = _
    rw [iteratedDerivWithin_of_isOpen hs hw, iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
  have hjet (k : ℕ) : SummableLocallyUniformlyOn (fun n => iteratedDerivWithin k (f n) s) s := by
    obtain ⟨K, hK⟩ := exponential_bound k c hc
    apply SummableLocallyUniformlyOn_of_locally_bounded hs
    intro T hT _
    refine ⟨fun n : ℕ => (a n * Real.exp ((n : ℝ) * c)) * K, hbase.mul_right K, ?_⟩
    intro n w hw
    have hwr : w.re ≤ 2 * c := (hT hw : w.re < 2 * c).le
    have he : Real.exp ((n : ℝ) * (2 * c)) = Real.exp ((n : ℝ) * c) * Real.exp ((n : ℝ) * c) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hterm n k (hT hw)]
    calc
      _ = a n * ((n : ℝ) ^ k * Real.exp ((n : ℝ) * w.re)) := by
        simp [norm_pow, Complex.norm_exp, Complex.mul_re, Real.norm_of_nonneg (ha n)]
      _ ≤ a n * ((n : ℝ) ^ k * Real.exp ((n : ℝ) * (2 * c))) := by
        gcongr
        exact ha n
      _ = (a n * Real.exp ((n : ℝ) * c)) * ((n : ℝ) ^ k * Real.exp ((n : ℝ) * c)) := by rw [he]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hK n) (mul_nonneg (ha n) (Real.exp_pos _).le)
  have hsmooth (n k : ℕ) (w : ℂ) (_ : k ≤ 4) (hw : w ∈ s) :
      DifferentiableAt ℂ (iteratedDerivWithin k (f n) s) w := by
    have h : ContDiffOn ℂ ⊤ (f n) s := by dsimp [f]; fun_prop
    exact ((h.differentiableOn_iteratedDerivWithin (by simp) hs.uniqueDiffOn) w hw).differentiableAt
      (hs.mem_nhds hw)
  have hsum : HasSum (fun n => iteratedDerivWithin 4 (f n) s z)
      (iteratedDerivWithin 4 (fun w => ∑' n, f n w) s z) := by
    rw [iteratedDerivWithin_tsum 4 hs hzs (fun w hw => (hF w (hsneg hw)).summable)
      (fun k _ _ => hjet k) hsmooth]
    exact ((hjet 4).summable hzs).hasSum
  have hEq : s.EqOn (fun w => ∑' n, f n w) F := fun w hw => (hF w (hsneg hw)).tsum_eq
  rw [iteratedDerivWithin_of_isOpen hs hzs, hEq.iteratedDeriv_of_isOpen hs 4 hzs] at hsum
  convert hsum using 1
  funext n
  rw [hterm n 4 hzs]
  push_cast
  ring

/- The local bound and the nonzero radial limit -/

lemma singular_bounds (G C D : ℂ → ℂ) (hC : ContinuousAt C 0) (hD : ContinuousAt D 0)
    (he : ∀ᶠ z in 𝓝[{z : ℂ | z.re < 0}] 0,
      G z = C z + (-z) ^ (-(3 / 2) : ℂ) * D z) :
    (∃ r > 0, ∃ M ≥ 0, ∀ z : ℂ, ‖z‖ < r → z.re < 0 →
      ‖G z‖ ≤ M * ‖z‖ ^ (-(3 / 2) : ℝ)) ∧
    Tendsto (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * G (-(t : ℂ)))
      (𝓝[>] 0) (𝓝 (D 0)) := by
  have hp : ((-(3 / 2) : ℝ) : ℂ) = (-(3 / 2) : ℂ) := by push_cast; rfl
  constructor
  · let K := ‖C 0‖ + 1
    let J := ‖D 0‖ + 1
    have hc : ∀ᶠ z in 𝓝 (0 : ℂ), ‖C z‖ < K :=
      hC.norm.tendsto.eventually (Iio_mem_nhds (by dsimp [K]; linarith))
    have hd : ∀ᶠ z in 𝓝 (0 : ℂ), ‖D z‖ < J :=
      hD.norm.tendsto.eventually (Iio_mem_nhds (by dsimp [J]; linarith))
    have h : ∀ᶠ z in 𝓝 (0 : ℂ), z.re < 0 →
        ‖G z‖ ≤ (K + J) * ‖z‖ ^ (-(3 / 2) : ℝ) := by
      filter_upwards [hc, hd, eventually_nhdsWithin_iff.mp he,
        Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hcz hdz hez hz1
      intro hz
      have hnz : z ≠ 0 := by intro eq; simp [eq] at hz
      have hu : ‖z‖ ≤ 1 := (by simpa [Metric.mem_ball] using hz1 : ‖z‖ < 1).le
      have hw : 1 ≤ ‖z‖ ^ (-(3 / 2) : ℝ) := by
        simpa using Real.rpow_le_rpow_of_nonpos (norm_pos_iff.mpr hnz) hu
          (show (-(3 / 2) : ℝ) ≤ 0 by norm_num)
      rw [hez hz]
      calc
        _ ≤ ‖C z‖ + ‖(-z) ^ (-(3 / 2) : ℂ) * D z‖ := norm_add_le _ _
        _ ≤ K * ‖z‖ ^ (-(3 / 2) : ℝ) + ‖z‖ ^ (-(3 / 2) : ℝ) * J := by
          rw [norm_mul, ← hp, Complex.norm_cpow_real, norm_neg]
          exact add_le_add (hcz.le.trans (le_mul_of_one_le_right (by dsimp [K]; positivity) hw))
            (mul_le_mul_of_nonneg_left hdz.le (by positivity))
        _ = _ := by ring
    obtain ⟨r, hr, h⟩ := Metric.eventually_nhds_iff.mp h
    exact ⟨r, hr, K + J, by dsimp [K, J]; positivity, fun z hz => h (by simpa using hz)⟩
  · have ht : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[>] 0) (𝓝 (0 : ℂ)) := by
      simpa [Pi.neg_def] using (Complex.continuous_ofReal.neg.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    have ht' : Tendsto (fun t : ℝ => -(t : ℂ)) (𝓝[>] 0) (𝓝[{z : ℂ | z.re < 0}] 0) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨ht, ?_⟩
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
      simpa using ht
    have hpow : Tendsto (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 0) := by
      have ht0 : Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
        have hcont := (Real.continuous_rpow_const (show (0 : ℝ) ≤ 3 / 2 by norm_num)).tendsto (0 : ℝ)
        simpa [Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)] using hcont.mono_left nhdsWithin_le_nhds
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp ht0
    have hlim := (hpow.mul (hC.tendsto.comp ht)).add (hD.tendsto.comp ht)
    apply (show Tendsto _ _ (𝓝 (D 0)) from by simpa using hlim).congr'
    filter_upwards [ht'.eventually he, self_mem_nhdsWithin] with t hG htpos
    have htpos' : 0 < t := htpos
    simp only [hG, neg_neg]
    rw [← hp, ← Complex.ofReal_cpow htpos'.le, mul_add, ← mul_assoc, ← Complex.ofReal_mul,
      ← Real.rpow_add htpos', add_neg_cancel, Real.rpow_zero, Complex.ofReal_one, one_mul]

/- A finite Fourier sum with nonnegative weights -/

lemma window_bound (s : Finset ℕ) (q : ℕ → ℕ → ℂ) (x : ℕ → ℝ) (v : ℕ → ℕ → ℂ)
    (n : ℕ) (hx : ∀ m, 0 ≤ x m)
    (h : ∀ j ∈ s, ∀ k ∈ s, HasSum (fun m => (x m : ℂ) * q j m * conj (q k m)) (v j k)) :
    x n * ‖∑ j ∈ s, q j n‖ ^ 2 ≤ ∑ j ∈ s, ∑ k ∈ s, ‖v j k‖ := by
  classical
  have hd : HasSum (fun m => ∑ j ∈ s, ∑ k ∈ s, (x m : ℂ) * q j m * conj (q k m))
      (∑ j ∈ s, ∑ k ∈ s, v j k) := by
    exact hasSum_sum (fun j hj => hasSum_sum (h j hj))
  have hfactor (m : ℕ) : (∑ j ∈ s, ∑ k ∈ s, (x m : ℂ) * q j m * conj (q k m)) =
      ((x m * ‖∑ j ∈ s, q j m‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', map_sum, ← mul_assoc,
      Finset.mul_sum s (fun j => q j m) (x m : ℂ), Finset.sum_mul]
    simp only [Finset.mul_sum]
  have hreal : HasSum (fun m => x m * ‖∑ j ∈ s, q j m‖ ^ 2)
      (∑ j ∈ s, ∑ k ∈ s, v j k).re := by
    simpa only [hfactor, Complex.ofReal_re] using Complex.hasSum_re hd
  calc
    _ ≤ ∑' m : ℕ, x m * ‖∑ j ∈ s, q j m‖ ^ 2 :=
      hreal.summable.le_tsum n (fun m _ => mul_nonneg (hx m) (sq_nonneg _))
    _ = _ := hreal.tsum_eq
    _ ≤ ∑ j ∈ s, ∑ k ∈ s, ‖v j k‖ := by
      apply (Complex.re_le_norm _).trans
      exact (norm_sum_le _ _).trans (sum_le_sum (fun j _ => norm_sum_le _ _))

/- A summable majorant for the grid differences -/

noncomputable def gridBase (d : ℤ) : ℂ := -1 + (d : ℂ) * Complex.I

noncomputable def gridWeight (d : ℤ) : ℝ := ‖gridBase d‖ ^ (-(3 / 2) : ℝ)

lemma gridWeight_nonneg (d : ℤ) : 0 ≤ gridWeight d :=
  Real.rpow_nonneg (norm_nonneg _) _

lemma gridWeight_summable : Summable gridWeight := by
  have bound : ∀ (d : ℤ) (n : ℕ), |(d : ℝ)| = n → 0 < n →
      ‖gridWeight d‖ ≤ (n : ℝ) ^ (-(3 / 2) : ℝ) := by
    intro d n hd hn
    rw [Real.norm_of_nonneg (gridWeight_nonneg _)]
    apply Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hn) _ (by norm_num)
    simpa [gridBase, hd] using Complex.abs_im_le_norm (gridBase d)
  have hsum := (Real.summable_nat_rpow.mpr (show (-(3 / 2) : ℝ) < -1 by norm_num))
  rw [summable_int_iff_summable_nat_and_neg]
  constructor
  · apply Summable.of_norm_bounded_eventually_nat hsum
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact bound n n (by simp) hn
  · apply Summable.of_norm_bounded_eventually_nat hsum
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact bound (-(n : ℤ)) n (by simp) hn

lemma row_bound (s : Finset ℕ) (j : ℕ) :
    ∑ k ∈ s, gridWeight ((j : ℤ) - k) ≤ ∑' d : ℤ, gridWeight d := by
  classical
  let f : ℕ → ℤ := fun k => (j : ℤ) - k
  have hf : Function.Injective f := by
    intro a b h
    dsimp [f] at h
    omega
  have hh := gridWeight_summable.sum_le_tsum (s.image f) (fun i _ => gridWeight_nonneg i)
  simpa [Finset.sum_image (fun a _ b _ h => hf h), f] using hh

/- Evaluating the Fourier sum at points of the grid -/

noncomputable def wave (x : ℝ) : ℂ := Complex.exp ((x : ℂ) * Complex.I)

lemma wave_add (x y : ℝ) : wave (x + y) = wave x * wave y := by
  simp [wave, add_mul, Complex.exp_add]

lemma wave_conj (x : ℝ) : conj (wave x) = wave (-x) := by
  simp [wave, ← Complex.exp_conj]

lemma wave_norm (x : ℝ) : ‖wave x‖ = 1 := by simp [wave, Complex.norm_exp]

lemma wave_zero : wave 0 = 1 := by simp [wave]

lemma exp_at_grid (m : ℕ) (t : ℝ) (d : ℤ) :
    Complex.exp ((m : ℂ) * ((t : ℂ) * gridBase d)) =
      (Real.exp (-(m : ℝ) * t) : ℂ) * wave ((m : ℝ) * t * d) := by
  rw [wave, Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  push_cast
  unfold gridBase
  ring

lemma grid_phase_sum (b : ℕ → ℝ) (G : ℂ → ℂ)
    (hs : ∀ z : ℂ, z.re < 0 →
      HasSum (fun m : ℕ => (b m : ℂ) * Complex.exp (m * z)) (G z))
    (n j k : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ =>
      ((b m * Real.exp (-(m : ℝ) * t) : ℝ) : ℂ) *
        wave (((m : ℝ) - n) * t * j) * conj (wave (((m : ℝ) - n) * t * k)))
      (wave (-(n : ℝ) * t * (j - k)) * G ((t : ℂ) * gridBase ((j : ℤ) - k))) := by
  let d : ℤ := (j : ℤ) - k
  have h := (hs ((t : ℂ) * gridBase d) (by simpa [gridBase, Complex.mul_re] using ht)).mul_left
    (wave (-(n : ℝ) * t * (j - k)))
  apply h.congr
  intro s
  apply Finset.sum_congr rfl
  intro m _
  dsimp only
  rw [exp_at_grid, wave_conj, Complex.ofReal_mul]
  have he : wave (-(n : ℝ) * t * (j - k)) * wave ((m : ℝ) * t * d) =
      wave (((m : ℝ) - n) * t * j) * wave (-(((m : ℝ) - n) * t * k)) := by
    rw [← wave_add, ← wave_add]
    congr 1
    dsimp [d]
    push_cast
    ring
  calc
    _ = ((b m : ℂ) * (Real.exp (-(m : ℝ) * t) : ℂ)) *
        (wave (-(n : ℝ) * t * (j - k)) * wave ((m : ℝ) * t * d)) := by ring
    _ = _ := by rw [he]; ring

lemma grid_inside (n j k : ℕ) (hn : 0 < n) (hj : j < n) (hk : k < n)
    {u : ℝ} (hu : 0 < u) :
    ‖((u / (n : ℝ) : ℝ) : ℂ) * gridBase ((j : ℤ) - k)‖ ≤ 2 * u := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hu' : 0 ≤ u / (n : ℝ) := by positivity
  have hb : ‖gridBase ((j : ℤ) - k)‖ ≤ 1 + |(j : ℝ) - k| := by
    calc
      _ ≤ ‖(-1 : ℂ)‖ + ‖(((j : ℤ) - k : ℤ) : ℂ) * Complex.I‖ := norm_add_le _ _
      _ = _ := by
        rw [show (((j : ℤ) - k : ℤ) : ℂ) = (((j : ℝ) - k : ℝ) : ℂ) by push_cast; rfl,
          norm_mul, Complex.norm_real]
        simp [Real.norm_eq_abs]
  have hj' : (j : ℝ) < n := by exact_mod_cast hj
  have hk' : (k : ℝ) < n := by exact_mod_cast hk
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdiff : |(j : ℝ) - k| ≤ (n : ℝ) := abs_le.mpr ⟨by linarith [Nat.cast_nonneg (α:=ℝ) j],
    by linarith [Nat.cast_nonneg (α:=ℝ) k]⟩
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hu']
  calc
    _ ≤ (u / n) * (2 * n) := mul_le_mul_of_nonneg_left (by linarith) hu'
    _ = _ := by field_simp

/- Bounding an individual coefficient -/

lemma coefficient_bound (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n) (G : ℂ → ℂ)
    (hs : ∀ z : ℂ, z.re < 0 →
      HasSum (fun m : ℕ => (b m : ℂ) * Complex.exp (m * z)) (G z))
    (hlocal : ∃ r > 0, ∃ M ≥ 0, ∀ z : ℂ, ‖z‖ < r → z.re < 0 →
      ‖G z‖ ≤ M * ‖z‖ ^ (-(3 / 2) : ℝ)) :
    ∃ K : ℝ, ∀ n : ℕ, 0 < n → b n ≤ K * (n : ℝ) ^ (1 / 2 : ℝ) := by
  obtain ⟨r, hr, M, hM, hG⟩ := hlocal
  let u := r / 3
  have hu : 0 < u := by dsimp [u]; positivity
  let S := ∑' d : ℤ, gridWeight d
  let A := M * u ^ (-(3 / 2) : ℝ) * S
  refine ⟨A / Real.exp (-u), ?_⟩
  intro n hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  let t := u / (n : ℝ)
  have ht : 0 < t := div_pos hu hn'
  have hnt : (n : ℝ) * t = u := by dsimp [t]; field_simp
  let v := fun j k : ℕ => wave (-(n : ℝ) * t * ((j : ℝ) - k)) * G ((t : ℂ) * gridBase ((j : ℤ) - k))
  -- At frequency n all phases are one, so its weight in the squared sum is n².
  have hw := window_bound (range n) (fun j m => wave (((m : ℝ) - n) * t * j))
    (fun m => b m * Real.exp (-(m : ℝ) * t)) v n
    (fun m => mul_nonneg (hb m) (Real.exp_pos _).le)
    (fun j _ k _ => grid_phase_sum b G hs n j k ht)
  have hrow (j k : ℕ) (hj : j ∈ range n) (hk : k ∈ range n) :
      ‖v j k‖ ≤ (M * t ^ (-(3 / 2) : ℝ)) * gridWeight ((j : ℤ) - k) := by
    have hi := grid_inside n j k hn (mem_range.mp hj) (mem_range.mp hk) hu
    have hrad : ‖(t : ℂ) * gridBase ((j : ℤ) - k)‖ < r :=
      hi.trans_lt (by dsimp [u]; linarith)
    have hre : ((t : ℂ) * gridBase ((j : ℤ) - k)).re < 0 := by
      simpa [gridBase, Complex.mul_re] using ht
    calc
      ‖v j k‖ = ‖G ((t : ℂ) * gridBase ((j : ℤ) - k))‖ := by simp [v, wave_norm]
      _ ≤ _ := hG _ hrad hre
      _ = _ := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.le,
          Real.mul_rpow ht.le (norm_nonneg _)]
        unfold gridWeight
        ring
  -- Each row uses distinct integer differences, whose majorants have a finite sum.
  have hsum : ∑ j ∈ range n, ∑ k ∈ range n, ‖v j k‖ ≤
      (n : ℝ) * (M * t ^ (-(3 / 2) : ℝ) * S) := by
    calc
      _ ≤ ∑ _j ∈ range n, (M * t ^ (-(3 / 2) : ℝ) * S) := by
        apply sum_le_sum
        intro j hj
        calc
          _ ≤ ∑ k ∈ range n, (M * t ^ (-(3 / 2) : ℝ)) * gridWeight ((j : ℤ) - k) :=
            sum_le_sum (fun k hk => hrow j k hj hk)
          _ ≤ _ := by
            rw [← Finset.mul_sum]
            exact mul_le_mul_of_nonneg_left (row_bound (range n) j) (by positivity)
      _ = _ := by simp
  have hlo : (b n * Real.exp (-u)) * (n : ℝ) ^ 2 ≤ (n : ℝ) * (M * t ^ (-(3 / 2) : ℝ) * S) := by
    simpa [neg_mul, hnt, wave_zero] using hw.trans hsum
  have hpow : t ^ (-(3 / 2) : ℝ) = u ^ (-(3 / 2) : ℝ) * ((n : ℝ) ^ (1 / 2 : ℝ) * n) := by
    rw [Real.div_rpow hu.le hn'.le, Real.rpow_neg hn'.le, div_inv_eq_mul]
    rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add hn', Real.rpow_one]
  rw [hpow] at hlo
  have hcancel : (b n * Real.exp (-u)) * (n : ℝ) ^ 2 ≤ (A * (n : ℝ) ^ (1 / 2 : ℝ)) * (n : ℝ) ^ 2 := by
    convert hlo using 1
    dsimp [A]
    ring
  have hbase := (mul_le_mul_iff_left₀ (sq_pos_of_pos hn')).mp hcancel
  calc
    _ ≤ (A * (n : ℝ) ^ (1 / 2 : ℝ)) / Real.exp (-u) := (le_div_iff₀ (Real.exp_pos _)).mpr hbase
    _ = _ := by ring

/- A uniform estimate for the exponential weight -/

lemma geometric_weight_bound (t : ℝ) (ht : 0 < t) (ht1 : t ≤ 1) :
    t ^ (3 / 2 : ℝ) * ((2 / Real.sqrt t) * (1 - Real.exp (-t / 2))⁻¹) ≤ 6 := by
  have hx := Real.add_one_le_exp (t / 2)
  have hrec := one_div_le_one_div_of_le (by positivity : 0 < 1 + t / 2) (by simpa [add_comm] using hx)
  have hq : Real.exp (-t / 2) ≤ 2 / (t + 2) := by
    calc
      _ ≤ 1 / (1 + t / 2) := by rw [neg_div, Real.exp_neg]; simpa only [one_div] using hrec
      _ = _ := by field_simp; ring
  have hratio : 1 - 2 / (t + 2) = t / (t + 2) := by field_simp; ring
  have hden : t / (t + 2) ≤ 1 - Real.exp (-t / 2) := hratio.symm.trans_le (by linarith)
  have hi : (1 - Real.exp (-t / 2))⁻¹ ≤ (t + 2) / t := by
    simpa [one_div] using one_div_le_one_div_of_le (div_pos ht (by linarith : 0 < t + 2)) hden
  have hs : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add ht, Real.rpow_one, ← Real.sqrt_eq_rpow]
  calc
    _ = 2 * (t * (1 - Real.exp (-t / 2))⁻¹) := by field_simp
    _ ≤ 2 * (t * ((t + 2) / t)) := by gcongr
    _ = 2 * (t + 2) := by field_simp
    _ ≤ 6 := by linarith

/- Vanishing of the radial limit for a small coefficient tail -/

lemma weighted_term_bound (n : ℕ) (t : ℝ) (ht : 0 < t) :
    Real.sqrt (n : ℝ) * Real.exp (-((n : ℝ) * t)) ≤
      (2 / Real.sqrt t) * (Real.exp (-t / 2)) ^ n := by
  let x := (n : ℝ) * t
  have hx : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) ht.le
  have h : Real.sqrt x ≤ 2 * Real.exp (x / 2) := by
    nlinarith [Real.add_one_le_exp (x / 2), Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1)]
  have h' : Real.sqrt x * Real.exp (-x) ≤ 2 * Real.exp (-x / 2) := by
    calc
      _ ≤ (2 * Real.exp (x / 2)) * Real.exp (-x) := mul_le_mul_of_nonneg_right h (Real.exp_nonneg _)
      _ = _ := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  change Real.sqrt ((n : ℝ) * t) * Real.exp (-((n : ℝ) * t)) ≤ _ at h'
  rw [Real.sqrt_mul (Nat.cast_nonneg n)] at h'
  have hs : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have heq : Real.exp (-((n : ℝ) * t) / 2) = (Real.exp (-t / 2)) ^ n := by
    rw [← Real.exp_nat_mul]; congr 1; ring
  change _ ≤ 2 * Real.exp (-((n : ℝ) * t) / 2) at h'
  rw [heq] at h'
  calc
    _ = (Real.sqrt (n : ℝ) * Real.sqrt t * Real.exp (-((n : ℝ) * t))) / Real.sqrt t := by field_simp
    _ ≤ (2 * (Real.exp (-t / 2)) ^ n) / Real.sqrt t := div_le_div_of_nonneg_right h' hs.le
    _ = _ := by ring

lemma abel_small (b : ℕ → ℝ) (hb : ∀ n, 0 ≤ b n)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, b n ≤ ε * Real.sqrt n) :
    Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ) * ∑' n : ℕ, b n * Real.exp (-(n : ℝ) * t))
      (𝓝[>] 0) (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let c := ε / 12
  have hc : 0 < c := by dsimp [c]; positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall c hc)
  let p := fun n : ℕ => if n ∈ range N then b n else 0
  let A := ∑ n ∈ range N, p n
  have hp : HasSum p A := hasSum_sum_of_ne_finset_zero (fun n hn => if_neg hn)
  have hA : Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ) * A) (𝓝[>] 0) (𝓝 0) := by
    have hlim := ((Real.continuous_rpow_const (show (0 : ℝ) ≤ 3 / 2 by norm_num)).mul_const A).tendsto (0 : ℝ)
    simpa [Real.zero_rpow (show (3 / 2 : ℝ) ≠ 0 by norm_num)] using hlim.mono_left nhdsWithin_le_nhds
  have hfront := hA.eventually_lt_const (show 0 < ε / 2 by positivity)
  have htone : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [hfront, htone, show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin]
    with t hfrontt htone ht
  let q := Real.exp (-t / 2)
  have hq0 : 0 ≤ q := Real.exp_nonneg _
  have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : HasSum (fun n : ℕ => (c * (2 / Real.sqrt t)) * q ^ n)
      ((c * (2 / Real.sqrt t)) * (1 - q)⁻¹) :=
    (hasSum_geometric_of_lt_one hq0 hq).mul_left _
  have hdom (n : ℕ) : b n * Real.exp (-(n : ℝ) * t) ≤ p n + (c * (2 / Real.sqrt t)) * q ^ n := by
    by_cases hn : n ∈ range N
    · rw [show p n = b n from if_pos hn]
      have he : Real.exp (-(n : ℝ) * t) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg n)) ht.le)
      exact (mul_le_of_le_one_right (hb n) he).trans (le_add_of_nonneg_right (by positivity))
    · rw [show p n = 0 from if_neg hn, zero_add]
      calc
        _ ≤ (c * Real.sqrt n) * Real.exp (-(n : ℝ) * t) :=
          mul_le_mul_of_nonneg_right (hN n (by simpa using hn)) (Real.exp_nonneg _)
        _ ≤ c * ((2 / Real.sqrt t) * q ^ n) := by
          rw [mul_assoc, neg_mul]
          exact mul_le_mul_of_nonneg_left (weighted_term_bound n t ht) hc.le
        _ = _ := by ring
  have htotal := hp.add hgeom
  have hs := htotal.summable.of_nonneg_of_le (fun n : ℕ => mul_nonneg (hb n) (Real.exp_nonneg _)) hdom
  have hle := (Summable.tsum_le_tsum hdom hs htotal.summable).trans_eq htotal.tsum_eq
  have hpow : 0 ≤ t ^ (3 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have hnon : 0 ≤ t ^ (3 / 2 : ℝ) * ∑' n : ℕ, b n * Real.exp (-(n : ℝ) * t) :=
    mul_nonneg hpow (tsum_nonneg (fun n => mul_nonneg (hb n) (Real.exp_nonneg _)))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnon]
  calc
    _ ≤ t ^ (3 / 2 : ℝ) * (A + (c * (2 / Real.sqrt t)) * (1 - q)⁻¹) := mul_le_mul_of_nonneg_left hle hpow
    _ = t ^ (3 / 2 : ℝ) * A + c * (t ^ (3 / 2 : ℝ) * ((2 / Real.sqrt t) * (1 - q)⁻¹)) := by ring
    _ ≤ t ^ (3 / 2 : ℝ) * A + c * 6 := add_le_add le_rfl (mul_le_mul_of_nonneg_left (geometric_weight_bound t ht htone.le) hc.le)
    _ < ε := by dsimp [c] at *; linarith

/- From the radial limit and the coefficient bound to the limsup -/

lemma radial_series (b : ℕ → ℝ) (G : ℂ → ℂ)
    (hs : ∀ z : ℂ, z.re < 0 →
      HasSum (fun m : ℕ => (b m : ℂ) * Complex.exp (m * z)) (G z))
    {t : ℝ} (ht : 0 < t) :
    Summable (fun m : ℕ => b m * Real.exp (-(m : ℝ) * t)) ∧
    ((∑' m : ℕ, b m * Real.exp (-(m : ℝ) * t) : ℝ) : ℂ) = G (-(t : ℂ)) := by
  have h : HasSum (fun m : ℕ => ((b m * Real.exp (-(m : ℝ) * t) : ℝ) : ℂ)) (G (-(t : ℂ))) := by
    simpa only [Complex.ofReal_mul, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_natCast,
      mul_neg, neg_mul] using hs (-(t : ℂ)) (by simpa using ht)
  exact ⟨Complex.summable_ofReal.mp h.summable, (Complex.ofReal_tsum _).trans h.tsum_eq⟩

lemma scale_eq (n : ℕ) (hn : 0 < n) (v : ℝ) :
    (n : ℝ) ^ 4 * v = ((n : ℝ) ^ (7 / 2 : ℝ) * v) * (n : ℝ) ^ (1 / 2 : ℝ) := by
  have h : (n : ℝ) ^ (4 : ℝ) = (n : ℝ) ^ (7 / 2 : ℝ) * (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add (show (0 : ℝ) < n by exact_mod_cast hn)]
    norm_num
  norm_num at h
  rw [h]
  ring

lemma positive_finite (a : ℕ → ℝ) (G : ℂ → ℂ) (d : ℂ) (hd : d ≠ 0)
    (hr : Tendsto (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * G (-(t : ℂ))) (𝓝[>] 0) (𝓝 d))
    (hs : ∀ z : ℂ, z.re < 0 →
      HasSum (fun m : ℕ => (((m : ℝ) ^ 4 * a m : ℝ) : ℂ) * Complex.exp (m * z)) (G z))
    (hbound : ∃ K : ℝ, ∀ n : ℕ, 0 < n → (n : ℝ) ^ 4 * a n ≤ K * (n : ℝ) ^ (1 / 2 : ℝ))
    (habel : (∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 * a n ≤ ε * Real.sqrt n) →
      Tendsto (fun t : ℝ => t ^ (3 / 2 : ℝ) * ∑' n : ℕ, ((n : ℝ) ^ 4 * a n) * Real.exp (-(n : ℝ) * t))
        (𝓝[>] 0) (𝓝 0)) :
    let L := limsup (fun n : ℕ => ENNReal.ofReal ((n : ℝ) ^ (7 / 2 : ℝ) * a n)) atTop
    0 < L ∧ L < ⊤ := by
  let f := fun n : ℕ => (n : ℝ) ^ (7 / 2 : ℝ) * a n
  let L := limsup (fun n => ENNReal.ofReal (f n)) atTop
  change 0 < L ∧ L < ⊤
  constructor
  · by_contra hpos
    have hzero : L = 0 := le_antisymm (not_lt.mp hpos) bot_le
    have hsmall (ε : ℝ) (hε : 0 < ε) : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ 4 * a n ≤ ε * Real.sqrt n := by
      have hlt : L < ENNReal.ofReal ε := hzero ▸ ENNReal.ofReal_pos.mpr hε
      filter_upwards [eventually_lt_of_limsup_lt hlt, eventually_gt_atTop (0 : ℕ)] with n hn hn0
      rw [scale_eq n hn0, Real.sqrt_eq_rpow]
      exact mul_le_mul_of_nonneg_right ((ENNReal.ofReal_lt_ofReal_iff hε).mp hn).le (by positivity)
    have hz := (Complex.continuous_ofReal.tendsto 0).comp (habel hsmall)
    have hlim : Tendsto (fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * G (-(t : ℂ))) (𝓝[>] 0) (𝓝 0) := by
      apply (show Tendsto _ _ (𝓝 (0 : ℂ)) from by simpa using hz).congr'
      filter_upwards [show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin] with t ht
      simp only [Function.comp_apply, Complex.ofReal_mul]
      simpa only [neg_mul] using congrArg (fun w : ℂ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * w)
        (radial_series _ G hs ht).2
    exact hd (tendsto_nhds_unique hr hlim)
  · obtain ⟨K, hK⟩ := hbound
    apply lt_of_le_of_lt (b := ENNReal.ofReal K) _ ENNReal.ofReal_lt_top
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    apply ENNReal.ofReal_le_ofReal
    have h := hK n hn
    rw [scale_eq n hn] at h
    exact (mul_le_mul_iff_left₀ (Real.rpow_pos_of_pos (show (0 : ℝ) < n by exact_mod_cast hn) _)).mp h

end MO234526

open MO234526

theorem OMA.solution : type_of% @OMA.S_mo_234526.main := by
  intro a ha0 hpos _hroot F P B hF hP hB hB0 hseries
  have ha (n : ℕ) : 0 ≤ a n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ha0]
    · exact (hpos n hn).le
  let b := fun n : ℕ => (n : ℝ) ^ 4 * a n
  have hb (n : ℕ) : 0 ≤ b n := mul_nonneg (by positivity) (ha n)
  let G := iteratedDeriv 4 F
  have hs : ∀ z : ℂ, z.re < 0 →
      HasSum (fun n : ℕ => (b n : ℂ) * Complex.exp (n * z)) (G z) :=
    series_fourth a ha F hF
  obtain ⟨C, D, hC, hD, hD0, hGD⟩ :=
    fourth_representation F ⟨P, B, hP, hB, hB0, hseries⟩
  obtain ⟨hlocal, hradial⟩ := singular_bounds G C D hC.continuousAt hD.continuousAt hGD
  exact positive_finite a G (D 0) hD0 hradial hs
    (coefficient_bound b hb G hs hlocal) (abel_small b hb)
