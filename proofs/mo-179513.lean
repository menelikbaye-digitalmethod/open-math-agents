import OMAStatements.S_mo_179513

/-!
# Khintchine inequality for Rademacher sums, without hypercontractivity

Write `Y = ∑ a_i x_i` and `σ² = ∑ a_i²`. The proof is elementary:
* `𝔼 Y² = σ²` by independence and `𝔼 x_i = 0`.
* `𝔼 exp (t Y) = ∏ cosh (t a_i) ≤ exp (t² σ² / 2)` (independence and `cosh u ≤ exp (u²/2)`).
* Upper bound: `|y|^r ≤ (1 + ⌈r⌉!) (e^y + e^{-y})`, applied to `Y/σ`, gives `𝔼 |Y|^r ≤ A_r σ^r`.
* Lower bound: for `r ≥ 2` Bernoulli's inequality `|y|^r ≥ 1 + (r/2)(y² - 1)`; for `r < 2`
  the AM-GM bound `2 y² ≤ c |y|^r + c⁻¹ |y|^{4-r}` with `c = A_{4-r}`; both give
  `𝔼 |Y|^r ≥ B_r σ^r`.
Hence every `‖Y‖_r` lies between two constant multiples of `σ`, which gives the claim.
-/

namespace OMA.P179513

open MeasureTheory ProbabilityTheory Real
open OMA.S_mo_179513

variable {Ω : Type} [MeasureSpace Ω] [IsProbabilityMeasure (ℙ : Measure Ω)] {x : ℕ → Ω → ℝ}

theorem integral_comp (h : IsRademacherFamily x) (i : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ ω, f (x i ω) = (f 1 + f (-1)) / 2 := by
  rw [← integral_map (h.1 i).aemeasurable hf.aestronglyMeasurable, h.2.2 i,
    integral_smul_measure, integral_add_measure, integral_dirac, integral_dirac]
  · simp; ring
  · exact integrable_dirac (by simp)
  · exact integrable_dirac (by simp)

theorem ae_pm (h : IsRademacherFamily x) (i : ℕ) : ∀ᵐ ω, x i ω = 1 ∨ x i ω = -1 := by
  have hm : MeasurableSet {y : ℝ | y = 1 ∨ y = -1} :=
    (measurableSet_singleton 1).union (measurableSet_singleton (-1))
  have : ∀ᵐ y ∂(ℙ : Measure Ω).map (x i), y = 1 ∨ y = -1 := by
    have hc : MeasurableSet {y : ℝ | ¬(y = 1 ∨ y = -1)} := hm.compl
    rw [ae_iff, h.2.2 i, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hc,
      Measure.dirac_apply' _ hc]
    simp
  exact ae_of_ae_map (h.1 i).aemeasurable this

theorem abs_le_one (h : IsRademacherFamily x) (i : ℕ) : ∀ᵐ ω, |x i ω| ≤ 1 := by
  filter_upwards [ae_pm h i] with ω hω
  rcases hω with hω | hω <;> simp [hω]

/-- The Rademacher sum. -/
def Y (x : ℕ → Ω → ℝ) (s : Finset ℕ) (a : ℕ → ℝ) : Ω → ℝ := fun ω => ∑ i ∈ s, a i * x i ω

theorem Y_meas (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) : Measurable (Y x s a) := by
  unfold Y
  exact Finset.measurable_sum _ fun i _ => (h.1 i).const_mul _

theorem Y_bound (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) :
    ∀ᵐ ω, |Y x s a ω| ≤ ∑ i ∈ s, |a i| := by
  have : ∀ᵐ ω, ∀ i, |x i ω| ≤ 1 := ae_all_iff.2 (abs_le_one h)
  filter_upwards [this] with ω hω
  unfold Y
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (hω i)

/-- Any continuous function of the Rademacher sum is integrable. -/
theorem integrable_comp (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) {g : ℝ → ℝ}
    (hg : Continuous g) : Integrable (fun ω => g (Y x s a ω)) := by
  set M := ∑ i ∈ s, |a i|
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := -M) (b := M)).exists_bound_of_continuousOn
    hg.continuousOn
  refine Integrable.of_bound (hg.measurable.comp (Y_meas h s a)).aestronglyMeasurable K ?_
  filter_upwards [Y_bound h s a] with ω hω
  exact hK _ (abs_le.1 hω)

theorem integral_sq (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) :
    ∫ ω, (Y x s a ω) ^ 2 = ∑ i ∈ s, a i ^ 2 := by
  have hint : ∀ i j, Integrable (fun ω => a i * a j * (x i ω * x j ω)) := by
    intro i j
    refine Integrable.of_bound (((h.1 i).mul (h.1 j)).const_mul _).aestronglyMeasurable
      (|a i| * |a j|) ?_
    filter_upwards [abs_le_one h i, abs_le_one h j] with ω hi hj
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    have := mul_le_one₀ hi (abs_nonneg _) hj
    nlinarith [abs_nonneg (a i), abs_nonneg (a j), mul_nonneg (abs_nonneg (a i)) (abs_nonneg (a j)),
      abs_nonneg (x i ω), abs_nonneg (x j ω)]
  have hx : ∀ i j, ∫ ω, x i ω * x j ω = if i = j then 1 else 0 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [integral_comp h i (f := fun y => y * y) (by fun_prop)]
      norm_num
    · have hind : IndepFun (x i) (x j) ℙ := h.2.1.indepFun hij
      have := hind.integral_mul_eq_mul_integral (h.1 i).aestronglyMeasurable
        (h.1 j).aestronglyMeasurable
      simp only [Pi.mul_apply] at this
      have h0 : ∫ ω, x i ω = 0 := by
        have := integral_comp h i (f := id) measurable_id
        simpa using this
      rw [this, h0, zero_mul]
  have : ∀ ω, (Y x s a ω) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, a i * a j * (x i ω * x j ω) := by
    intro ω
    unfold Y
    rw [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  simp_rw [this]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [integral_finsetSum _ fun j _ => hint i j]
  simp_rw [integral_const_mul, hx, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq s i]
  simp [hi, sq]

theorem mgf_le (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) (t : ℝ) :
    ∫ ω, exp (t * Y x s a ω) ≤ exp (t ^ 2 * (∑ i ∈ s, a i ^ 2) / 2) := by
  set X : ℕ → Ω → ℝ := fun i ω => a i * x i ω
  have hX : iIndepFun X ℙ := h.2.1.comp (fun i y => a i * y) (fun i => measurable_const_mul _)
  have hXm : ∀ i, Measurable (X i) := fun i => (h.1 i).const_mul _
  have key := hX.mgf_sum hXm s (t := t)
  have hYX : Y x s a = ∑ i ∈ s, X i := by
    ext ω; simp [Y, X, Finset.sum_apply]
  have : ∫ ω, exp (t * Y x s a ω) = mgf (Y x s a) ℙ t := rfl
  rw [this, hYX, key, Finset.mul_sum, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_le_prod (fun i _ => mgf_nonneg) fun i _ => ?_
  have : mgf (X i) ℙ t = cosh (t * a i) := by
    simp only [mgf, X]
    rw [integral_comp h i (f := fun y => exp (t * (a i * y))) (by fun_prop), Real.cosh_eq]
    congr 2 <;> ring_nf
  rw [this]
  calc cosh (t * a i) ≤ exp ((t * a i) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
    _ = exp (t ^ 2 * a i ^ 2 / 2) := by ring_nf

/-- The constant in the upper moment bound. -/
noncomputable def A (r : ℝ) : ℝ := 2 * (1 + ((⌈r⌉₊).factorial : ℝ)) * exp (1 / 2)

theorem one_le_A (r : ℝ) : 1 ≤ A r := by
  unfold A
  have h1 : (1 : ℝ) ≤ exp (1 / 2) := one_le_exp (by norm_num)
  have h2 : (0 : ℝ) ≤ ((⌈r⌉₊).factorial : ℝ) := by positivity
  nlinarith

theorem pointwise_upper {r : ℝ} (hr : 0 < r) (y : ℝ) :
    |y| ^ r ≤ (1 + ((⌈r⌉₊).factorial : ℝ)) * (exp (1 * y) + exp ((-1) * y)) := by
  set n := ⌈r⌉₊
  have h1 : |y| ^ r ≤ 1 + |y| ^ n := by
    rcases le_total |y| 1 with hy | hy
    · have := Real.rpow_le_one (abs_nonneg y) hy hr.le
      have : 0 ≤ |y| ^ n := by positivity
      linarith
    · have : |y| ^ r ≤ |y| ^ (n : ℝ) := Real.rpow_le_rpow_of_exponent_le hy (Nat.le_ceil r)
      rw [Real.rpow_natCast] at this
      linarith
  have h2 : |y| ^ n ≤ n.factorial * exp |y| := by
    have := Real.pow_div_factorial_le_exp (x := |y|) (abs_nonneg y) n
    rw [div_le_iff₀ (by positivity)] at this
    linarith
  have h3 : exp |y| ≤ exp (1 * y) + exp ((-1) * y) := by
    rw [one_mul, neg_one_mul]
    rcases abs_cases y with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith [exp_pos y, exp_pos (-y)]
  have h4 : 1 ≤ exp |y| := one_le_exp (abs_nonneg y)
  have hf : (0 : ℝ) ≤ n.factorial := by positivity
  nlinarith

theorem cont_rpow {r : ℝ} (hr : 0 ≤ r) : Continuous fun y : ℝ => |y| ^ r :=
  continuous_abs.rpow_const fun _ => Or.inr hr

theorem upper (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∑ i ∈ s, a i ^ 2 = 1) {r : ℝ} (hr : 0 < r) : ∫ ω, |Y x s a ω| ^ r ≤ A r := by
  have hi1 := integrable_comp h s a (g := fun y => exp (1 * y)) (by fun_prop)
  have hi2 := integrable_comp h s a (g := fun y => exp ((-1) * y)) (by fun_prop)
  have e1 : ∫ ω, exp (1 * Y x s a ω) ≤ exp (1 / 2) := by
    calc _ ≤ _ := mgf_le h s a 1
      _ = exp (1 / 2) := by rw [ha]; norm_num
  have e2 : ∫ ω, exp ((-1) * Y x s a ω) ≤ exp (1 / 2) := by
    calc _ ≤ _ := mgf_le h s a (-1)
      _ = exp (1 / 2) := by rw [ha]; norm_num
  have hf : (0 : ℝ) ≤ 1 + ((⌈r⌉₊).factorial : ℝ) := by positivity
  calc ∫ ω, |Y x s a ω| ^ r ≤ ∫ ω, (1 + ((⌈r⌉₊).factorial : ℝ)) *
        (exp (1 * Y x s a ω) + exp ((-1) * Y x s a ω)) :=
        integral_mono (integrable_comp h s a (cont_rpow hr.le)) ((hi1.add hi2).const_mul _)
          fun ω => pointwise_upper hr (Y x s a ω)
    _ = (1 + ((⌈r⌉₊).factorial : ℝ)) *
        ((∫ ω, exp (1 * Y x s a ω)) + ∫ ω, exp ((-1) * Y x s a ω)) := by
        rw [integral_const_mul, integral_add hi1 hi2]
    _ ≤ (1 + ((⌈r⌉₊).factorial : ℝ)) * (exp (1 / 2) + exp (1 / 2)) :=
        mul_le_mul_of_nonneg_left (add_le_add e1 e2) hf
    _ = A r := by unfold A; ring

/-- The constant in the lower moment bound. -/
noncomputable def B (p : ℝ) : ℝ := (A (4 - p))⁻¹

theorem B_pos (p : ℝ) : 0 < B p := inv_pos.2 (by linarith [one_le_A (4 - p)])

theorem lower (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ)
    (ha : ∑ i ∈ s, a i ^ 2 = 1) {p : ℝ} (hp : 0 < p) : B p ≤ ∫ ω, |Y x s a ω| ^ p := by
  have hsq := integral_sq h s a
  rw [ha] at hsq
  have hYsq := integrable_comp h s a (g := fun y => y ^ 2) (by fun_prop)
  have hIp := integrable_comp h s a (cont_rpow hp.le)
  rcases lt_or_ge p 2 with hp2 | hp2
  · set c := A (4 - p)
    have hc : 1 ≤ c := one_le_A _
    have hU := upper h s a ha (r := 4 - p) (by linarith)
    have hIq := integrable_comp h s a (cont_rpow (r := 4 - p) (by linarith))
    have hpt : ∀ y : ℝ, 2 * y ^ 2 ≤ c * |y| ^ p + c⁻¹ * |y| ^ (4 - p) := by
      intro y
      set u := |y| ^ (p / 2)
      set v := |y| ^ (2 - p / 2)
      have huv : u * v = y ^ 2 := by
        rw [← Real.rpow_add' (abs_nonneg y) (by norm_num)]
        have : p / 2 + (2 - p / 2) = ((2 : ℕ) : ℝ) := by norm_num
        rw [this, Real.rpow_natCast, sq_abs]
      have huu : u * u = |y| ^ p := by
        rw [← Real.rpow_add' (abs_nonneg y) (by positivity)]
        congr 1; ring
      have hvv : v * v = |y| ^ (4 - p) := by
        rw [← Real.rpow_add' (abs_nonneg y) (by linarith)]
        congr 1; ring
      have key : c * (u * u) + c⁻¹ * (v * v) - 2 * (u * v) = c⁻¹ * (c * u - v) ^ 2 := by
        field_simp
        ring
      have : 0 ≤ c⁻¹ * (c * u - v) ^ 2 := by
        have : 0 < c := by linarith
        positivity
      rw [← huv, ← huu, ← hvv]
      linarith
    have hiR : Integrable (fun ω => c * |Y x s a ω| ^ p + c⁻¹ * |Y x s a ω| ^ (4 - p)) :=
      (hIp.const_mul c).add (hIq.const_mul c⁻¹)
    have hint := integral_mono (hYsq.const_mul 2) hiR fun ω => hpt (Y x s a ω)
    rw [integral_const_mul, integral_add (hIp.const_mul c) (hIq.const_mul c⁻¹),
      integral_const_mul, integral_const_mul, hsq] at hint
    have hc0 : 0 < c := by linarith
    have h3 : c⁻¹ * ∫ ω, |Y x s a ω| ^ (4 - p) ≤ 1 := by
      calc c⁻¹ * ∫ ω, |Y x s a ω| ^ (4 - p) ≤ c⁻¹ * c :=
            mul_le_mul_of_nonneg_left hU (inv_nonneg.2 hc0.le)
        _ = 1 := inv_mul_cancel₀ hc0.ne'
    have h4 : 1 ≤ c * ∫ ω, |Y x s a ω| ^ p := by linarith
    calc B p = c⁻¹ * 1 := by simp [B, c]
      _ ≤ c⁻¹ * (c * ∫ ω, |Y x s a ω| ^ p) := mul_le_mul_of_nonneg_left h4 (inv_nonneg.2 hc0.le)
      _ = ∫ ω, |Y x s a ω| ^ p := by rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul]
  · have hpt : ∀ y : ℝ, 1 + p / 2 * (y ^ 2 - 1) ≤ |y| ^ p := by
      intro y
      have := one_add_mul_self_le_rpow_one_add (s := y ^ 2 - 1) (by nlinarith [sq_nonneg y])
        (p := p / 2) (by linarith)
      have e : 1 + (y ^ 2 - 1) = |y| ^ (2 : ℝ) := by
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, sq_abs]; ring
      rw [e, ← Real.rpow_mul (abs_nonneg y)] at this
      convert this using 2; ring
    have hi2 : Integrable (fun ω => p / 2 * (Y x s a ω ^ 2 - 1)) :=
      (hYsq.sub (integrable_const 1)).const_mul (p / 2)
    have hi : Integrable (fun ω => 1 + p / 2 * (Y x s a ω ^ 2 - 1)) :=
      (integrable_const 1).add hi2
    have hI : ∫ ω, (1 + p / 2 * (Y x s a ω ^ 2 - 1)) = 1 := by
      rw [integral_add (integrable_const 1) hi2, integral_const_mul,
        integral_sub hYsq (integrable_const 1), hsq]
      simp
    have hint := integral_mono hi hIp fun ω => hpt (Y x s a ω)
    rw [hI] at hint
    have : B p ≤ 1 := inv_le_one_of_one_le₀ (one_le_A _)
    linarith

theorem bounds (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 < r) :
    B r * (√(∑ i ∈ s, a i ^ 2)) ^ r ≤ ∫ ω, |Y x s a ω| ^ r ∧
      ∫ ω, |Y x s a ω| ^ r ≤ A r * (√(∑ i ∈ s, a i ^ 2)) ^ r := by
  set S := ∑ i ∈ s, a i ^ 2
  by_cases hS : S = 0
  · have hz : ∀ i ∈ s, a i = 0 := by
      intro i hi
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (a j))).1 hS i hi
      exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this
    have hY : ∀ ω, Y x s a ω = 0 := by
      intro ω
      unfold Y
      exact Finset.sum_eq_zero fun i hi => by rw [hz i hi, zero_mul]
    simp only [hY, hS, abs_zero, Real.zero_rpow hr.ne', Real.sqrt_zero, mul_zero,
      integral_zero, le_refl, and_self]
  · have hS0 : 0 < S := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => sq_nonneg (a i)) (Ne.symm hS)
    set σ := √S
    have hσ : 0 < σ := Real.sqrt_pos.2 hS0
    set a' : ℕ → ℝ := fun i => a i / σ
    have ha' : ∑ i ∈ s, a' i ^ 2 = 1 := by
      simp only [a', div_pow, ← Finset.sum_div, Real.sq_sqrt hS0.le, σ]
      exact div_self hS
    have hY : ∀ ω, |Y x s a ω| ^ r = σ ^ r * |Y x s a' ω| ^ r := by
      intro ω
      have : Y x s a ω = σ * Y x s a' ω := by
        simp only [Y, a', Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp
      rw [this, abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _), abs_of_pos hσ]
    simp_rw [hY]
    rw [integral_const_mul]
    have hσr : 0 ≤ σ ^ r := by positivity
    have l := lower h s a' ha' hr
    have u := upper h s a' ha' hr
    constructor
    · rw [mul_comm]; exact mul_le_mul_of_nonneg_left l hσr
    · rw [mul_comm (A r)]; exact mul_le_mul_of_nonneg_left u hσr

theorem norm_bounds (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 < r) :
    B r ^ r⁻¹ * √(∑ i ∈ s, a i ^ 2) ≤ (∫ ω, |Y x s a ω| ^ r) ^ r⁻¹ ∧
      (∫ ω, |Y x s a ω| ^ r) ^ r⁻¹ ≤ A r ^ r⁻¹ * √(∑ i ∈ s, a i ^ 2) := by
  obtain ⟨l, u⟩ := bounds h s a hr
  set σ := √(∑ i ∈ s, a i ^ 2)
  have hσ : 0 ≤ σ := Real.sqrt_nonneg _
  have hB := (B_pos r).le
  have hA : 0 ≤ A r := by linarith [one_le_A r]
  have e : ∀ c : ℝ, 0 ≤ c → (c * σ ^ r) ^ r⁻¹ = c ^ r⁻¹ * σ := by
    intro c hc
    rw [Real.mul_rpow hc (by positivity), Real.rpow_rpow_inv hσ hr.ne']
  have hr' : 0 ≤ r⁻¹ := inv_nonneg.2 hr.le
  constructor
  · rw [← e _ hB]
    exact Real.rpow_le_rpow (by positivity) l hr'
  · rw [← e _ hA]
    exact Real.rpow_le_rpow (integral_nonneg fun ω => by positivity) u hr'

theorem eLpNorm_eq (h : IsRademacherFamily x) (s : Finset ℕ) (a : ℕ → ℝ) {r : ℝ} (hr : 0 < r) :
    eLpNorm (fun ω => ∑ i ∈ s, a i * x i ω) (ENNReal.ofReal r) ℙ =
      ENNReal.ofReal ((∫ ω, |Y x s a ω| ^ r) ^ r⁻¹) := by
  have hm : MemLp (Y x s a) (ENNReal.ofReal r) ℙ :=
    MemLp.of_bound (Y_meas h s a).aestronglyMeasurable (∑ i ∈ s, |a i|) (by
      filter_upwards [Y_bound h s a] with ω hω
      rwa [Real.norm_eq_abs])
  rw [show (fun ω => ∑ i ∈ s, a i * x i ω) = Y x s a from rfl,
    hm.eLpNorm_eq_integral_rpow_norm (by simp [hr]) (by simp), ENNReal.toReal_ofReal hr.le]
  simp only [Real.norm_eq_abs]

/-- The final constant. -/
noncomputable def K (p q : ℝ) : ℝ :=
  (A p ^ p⁻¹ + A q ^ q⁻¹) * ((B p ^ p⁻¹)⁻¹ + (B q ^ q⁻¹)⁻¹)

theorem K_ge (p q : ℝ) : A q ^ q⁻¹ ≤ K p q * B p ^ p⁻¹ ∧ A p ^ p⁻¹ ≤ K p q * B q ^ q⁻¹ := by
  have hbp : 0 < B p ^ p⁻¹ := Real.rpow_pos_of_pos (B_pos p) _
  have hbq : 0 < B q ^ q⁻¹ := Real.rpow_pos_of_pos (B_pos q) _
  have hap : 0 ≤ A p ^ p⁻¹ := Real.rpow_nonneg (by linarith [one_le_A p]) _
  have haq : 0 ≤ A q ^ q⁻¹ := Real.rpow_nonneg (by linarith [one_le_A q]) _
  have hK : K p q = (A p ^ p⁻¹ + A q ^ q⁻¹) * ((B p ^ p⁻¹)⁻¹ + (B q ^ q⁻¹)⁻¹) := rfl
  rw [hK]
  generalize B p ^ p⁻¹ = u at *
  generalize B q ^ q⁻¹ = v at *
  generalize A p ^ p⁻¹ = α at *
  generalize A q ^ q⁻¹ = β at *
  have e1 : (α + β) * (u⁻¹ + v⁻¹) * u = (α + β) * (1 + v⁻¹ * u) := by
    field_simp
  have e2 : (α + β) * (u⁻¹ + v⁻¹) * v = (α + β) * (u⁻¹ * v + 1) := by
    field_simp
  have t1 : 0 ≤ v⁻¹ * u := by positivity
  have t2 : 0 ≤ u⁻¹ * v := by positivity
  rw [e1, e2]
  constructor <;> nlinarith

theorem K_pos (p q : ℝ) : 0 < K p q := by
  have hbp : 0 < B p ^ p⁻¹ := Real.rpow_pos_of_pos (B_pos p) _
  have hbq : 0 < B q ^ q⁻¹ := Real.rpow_pos_of_pos (B_pos q) _
  have hap : 0 < A p ^ p⁻¹ := Real.rpow_pos_of_pos (by linarith [one_le_A p]) _
  have haq : 0 < A q ^ q⁻¹ := Real.rpow_pos_of_pos (by linarith [one_le_A q]) _
  unfold K
  positivity

end OMA.P179513

open OMA.P179513 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_179513.main := by
  intro p q hp hq
  refine ⟨K p q, K_pos p q, ?_⟩
  intro Ω _ _ x h s a
  obtain ⟨lp, up⟩ := norm_bounds h s a (r := p) (by linarith)
  obtain ⟨lq, uq⟩ := norm_bounds h s a (r := q) (by linarith)
  obtain ⟨k1, k2⟩ := K_ge p q
  have hK := K_pos p q
  have hσ : 0 ≤ √(∑ i ∈ s, a i ^ 2) := Real.sqrt_nonneg _
  rw [eLpNorm_eq h s a (by linarith : 0 < p), eLpNorm_eq h s a (by linarith : 0 < q),
    ← ENNReal.ofReal_mul (inv_nonneg.2 hK.le), ← ENNReal.ofReal_mul hK.le]
  constructor <;> apply ENNReal.ofReal_le_ofReal
  · rw [inv_mul_le_iff₀ hK]
    calc _ ≤ _ := uq
      _ ≤ K p q * B p ^ p⁻¹ * √(∑ i ∈ s, a i ^ 2) := mul_le_mul_of_nonneg_right k1 hσ
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left lp hK.le
  · calc _ ≤ _ := up
      _ ≤ K p q * B q ^ q⁻¹ * √(∑ i ∈ s, a i ^ 2) := mul_le_mul_of_nonneg_right k2 hσ
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left lq hK.le
