import OMAStatements.S_mo_489396
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

open MeasureTheory Set Filter Topology
open scoped BigOperators Real

namespace OMA.P_mo_489396

/-! ### Section 1: 1D Gaussian derivatives `ψ_k(v) = d^k/dv^k (exp (-v²))` -/

/-- The `k`-th derivative of `v ↦ exp (-v²)`. -/
private noncomputable def psi (k : ℕ) (v : ℝ) : ℝ :=
  iteratedDeriv k (fun u : ℝ => Real.exp (-u ^ 2)) v

private lemma contDiff_exp_neg_sq : ContDiff ℝ (⊤ : ℕ∞) (fun u : ℝ => Real.exp (-u ^ 2)) :=
  Real.contDiff_exp.comp (contDiff_id.pow 2).neg

private lemma psi_succ (k : ℕ) : psi (k + 1) = deriv (psi k) := by
  ext v; rw [psi, iteratedDeriv_succ]; rfl

private lemma psi_contDiff (k : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (psi k) := by
  induction k with
  | zero => exact contDiff_exp_neg_sq
  | succ k ih =>
    rw [psi_succ]
    exact (contDiff_infty_iff_deriv.mp ih).2

private lemma psi_eq_poly_mul_exp (k : ℕ) :
    ∃ p : Polynomial ℝ, ∀ v : ℝ, psi k v = p.eval v * Real.exp (-v ^ 2) := by
  induction k with
  | zero =>
    exact ⟨1, fun v => by simp [psi]⟩
  | succ k ih =>
    obtain ⟨p, hp⟩ := ih
    refine ⟨p.derivative - 2 * Polynomial.X * p, fun v => ?_⟩
    rw [psi_succ]
    have hfun : psi k = fun u => p.eval u * Real.exp (-u ^ 2) := funext hp
    rw [hfun]
    have hd1 : HasDerivAt (fun u => p.eval u) (p.derivative.eval v) v := p.hasDerivAt v
    have hd2 : HasDerivAt (fun u => Real.exp (-u ^ 2)) (Real.exp (-v ^ 2) * (-2 * v)) v := by
      have hsq : HasDerivAt (fun u : ℝ => -u ^ 2) (-2 * v) v := by
        have h0 : HasDerivAt (fun u : ℝ => -u ^ 2) (-(2 * v ^ (2 - 1))) v :=
          (hasDerivAt_pow 2 v).neg
        have heq : -(2 * v ^ (2 - 1)) = -2 * v := by simp
        rwa [heq] at h0
      exact hsq.exp
    have hprod : HasDerivAt (fun u => p.eval u * Real.exp (-u ^ 2))
        (p.derivative.eval v * Real.exp (-v ^ 2) + p.eval v * (Real.exp (-v ^ 2) * (-2 * v))) v :=
      hd1.mul hd2
    rw [hprod.deriv]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    ring

private lemma real_pow_le_factorial_mul_exp {u : ℝ} (hu : 0 ≤ u) (m : ℕ) :
    u ^ m ≤ (m.factorial : ℝ) * Real.exp u := by
  have h := Real.pow_div_factorial_le_exp u hu m
  have hpos : (0 : ℝ) < m.factorial := Nat.cast_pos.mpr (Nat.factorial_pos m)
  exact (div_le_iff₀ hpos).mp h |>.trans_eq (mul_comm _ _)

private lemma poly_mul_pow_le_exp (p : Polynomial ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, |p.eval v| * (1 + |v|) ^ m ≤ C * Real.exp (v ^ 2 / 4) := by
  -- Bound |p.eval v| ≤ A * (1 + |v|)^d, then (1 + |v|)^D ≤ 2^D * (1 + |v|^D) ≤ C * exp(v^2 / 4).
  let d := p.natDegree
  let A : ℝ := ∑ i ∈ Finset.range (d + 1), |p.coeff i|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hp_bound : ∀ v : ℝ, |p.eval v| ≤ A * (1 + |v|) ^ d := by
    intro v
    rw [Polynomial.eval_eq_sum_range]
    calc |∑ i ∈ Finset.range (d + 1), p.coeff i * v ^ i|
        ≤ ∑ i ∈ Finset.range (d + 1), |p.coeff i * v ^ i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.range (d + 1), |p.coeff i| * (1 + |v|) ^ d := by
          refine Finset.sum_le_sum fun i hi => ?_
          rw [abs_mul, abs_pow]
          have hi' : i ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : |v| ^ i ≤ (1 + |v|) ^ i := pow_le_pow_left₀ (abs_nonneg v) (by linarith) i
          have h2 : (1 + |v|) ^ i ≤ (1 + |v|) ^ d :=
            pow_le_pow_right₀ (by linarith [abs_nonneg v]) hi'
          exact mul_le_mul_of_nonneg_left (h1.trans h2) (abs_nonneg _)
      _ = A * (1 + |v|) ^ d := by rw [← Finset.sum_mul]
  let D := d + m
  let M : ℝ := (2 : ℝ) ^ D * (1 + (4 : ℝ) ^ D * ((D.factorial : ℝ)))
  refine ⟨(A + 1) * M, by positivity, fun v => ?_⟩
  have h1 : |p.eval v| * (1 + |v|) ^ m ≤ (A + 1) * (1 + |v|) ^ D := by
    calc |p.eval v| * (1 + |v|) ^ m
        ≤ (A * (1 + |v|) ^ d) * (1 + |v|) ^ m :=
          mul_le_mul_of_nonneg_right (hp_bound v) (by positivity)
      _ = A * (1 + |v|) ^ D := by rw [mul_assoc, ← pow_add]
      _ ≤ (A + 1) * (1 + |v|) ^ D := by gcongr; linarith
  have h2 : (1 + |v|) ^ D ≤ M * Real.exp (v ^ 2 / 4) := by
    have hpow : (1 + |v|) ^ D ≤ (2 : ℝ) ^ D * (1 + |v| ^ D) := by
      rcases le_total 1 |v| with hge | hle
      · have : 1 + |v| ≤ 2 * |v| := by linarith
        calc (1 + |v|) ^ D ≤ (2 * |v|) ^ D := pow_le_pow_left₀ (by positivity) this D
          _ = (2 : ℝ) ^ D * |v| ^ D := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ D * (1 + |v| ^ D) := by gcongr; linarith
      · have : 1 + |v| ≤ 2 := by linarith
        calc (1 + |v|) ^ D ≤ (2 : ℝ) ^ D := pow_le_pow_left₀ (by positivity) this D
          _ = (2 : ℝ) ^ D * 1 := (mul_one _).symm
          _ ≤ (2 : ℝ) ^ D * (1 + |v| ^ D) := by gcongr; linarith [pow_nonneg (abs_nonneg v) D]
    have hexp_ge1 : 1 ≤ Real.exp (v ^ 2 / 4) := Real.one_le_exp (by positivity)
    have hv_bound : |v| ^ D ≤ (4 : ℝ) ^ D * (D.factorial : ℝ) * Real.exp (v ^ 2 / 4) := by
      rcases le_total |v| 1 with hle | hge
      · calc |v| ^ D ≤ 1 ^ D := pow_le_pow_left₀ (abs_nonneg v) hle D
          _ = 1 := one_pow D
          _ ≤ (4 : ℝ) ^ D * (D.factorial : ℝ) * Real.exp (v ^ 2 / 4) := by
              have hfac : (1 : ℝ) ≤ D.factorial := by exact_mod_cast Nat.factorial_pos D
              have h4 : (1 : ℝ) ≤ (4 : ℝ) ^ D := one_le_pow₀ (by norm_num)
              have h4f : (1 : ℝ) ≤ (4 : ℝ) ^ D * (D.factorial : ℝ) := by nlinarith
              nlinarith
      · have hsq : |v| ≤ v ^ 2 := by nlinarith [sq_abs v]
        have h3 : (v ^ 2 / 4) ^ D ≤ (D.factorial : ℝ) * Real.exp (v ^ 2 / 4) :=
          real_pow_le_factorial_mul_exp (by positivity) D
        have h4 : |v| ^ D ≤ (v ^ 2) ^ D := pow_le_pow_left₀ (abs_nonneg v) hsq D
        have h5 : (v ^ 2) ^ D = (4 : ℝ) ^ D * (v ^ 2 / 4) ^ D := by
          rw [← mul_pow]; congr 1; ring
        calc |v| ^ D ≤ (4 : ℝ) ^ D * (v ^ 2 / 4) ^ D := h4.trans_eq h5
          _ ≤ (4 : ℝ) ^ D * ((D.factorial : ℝ) * Real.exp (v ^ 2 / 4)) := by gcongr
          _ = (4 : ℝ) ^ D * (D.factorial : ℝ) * Real.exp (v ^ 2 / 4) := by ring
    calc (1 + |v|) ^ D ≤ (2 : ℝ) ^ D * (1 + |v| ^ D) := hpow
      _ ≤ (2 : ℝ) ^ D * (1 * Real.exp (v ^ 2 / 4) +
            (4 : ℝ) ^ D * (D.factorial : ℝ) * Real.exp (v ^ 2 / 4)) := by
          gcongr; linarith
      _ = M * Real.exp (v ^ 2 / 4) := by dsimp only [M]; ring
  calc |p.eval v| * (1 + |v|) ^ m ≤ (A + 1) * (1 + |v|) ^ D := h1
    _ ≤ (A + 1) * (M * Real.exp (v ^ 2 / 4)) := by gcongr
    _ = (A + 1) * M * Real.exp (v ^ 2 / 4) := by ring

private lemma psi_decay (k m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, |psi k v| * (1 + |v|) ^ m ≤ C * Real.exp (-v ^ 2 / 2) := by
  obtain ⟨p, hp⟩ := psi_eq_poly_mul_exp k
  obtain ⟨C, hC, hbound⟩ := poly_mul_pow_le_exp p m
  refine ⟨C, hC, fun v => ?_⟩
  rw [hp v, abs_mul, abs_of_pos (Real.exp_pos _)]
  have hexp_split : Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2) ≤ Real.exp (-v ^ 2 / 2) := by
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg v])
  calc |p.eval v| * Real.exp (-v ^ 2) * (1 + |v|) ^ m
      = (|p.eval v| * (1 + |v|) ^ m) * Real.exp (-v ^ 2) := by ring
    _ ≤ (C * Real.exp (v ^ 2 / 4)) * Real.exp (-v ^ 2) :=
        mul_le_mul_of_nonneg_right (hbound v) (Real.exp_pos _).le
    _ = C * (Real.exp (v ^ 2 / 4) * Real.exp (-v ^ 2)) := by ring
    _ ≤ C * Real.exp (-v ^ 2 / 2) := by gcongr

private lemma psi_inv_pow_bound (k m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : ℝ, v ≠ 0 → |psi k v| ≤ C / |v| ^ (2 * m) := by
  obtain ⟨C₀, hC₀, hdec⟩ := psi_decay k 0
  refine ⟨C₀ * (2 : ℝ) ^ m * (m.factorial : ℝ), by positivity, fun v hv => ?_⟩
  have h1 : |psi k v| ≤ C₀ * Real.exp (-v ^ 2 / 2) := by simpa using hdec v
  have h2 : (v ^ 2 / 2) ^ m ≤ (m.factorial : ℝ) * Real.exp (v ^ 2 / 2) :=
    real_pow_le_factorial_mul_exp (by positivity) m
  have hvpos : 0 < |v| ^ (2 * m) := pow_pos (abs_pos.mpr hv) _
  rw [le_div_iff₀ hvpos]
  have hpow : |v| ^ (2 * m) = (2 : ℝ) ^ m * (v ^ 2 / 2) ^ m := by
    rw [pow_mul, sq_abs, ← mul_pow]; congr 1; ring
  have hexp_inv : Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show -v ^ 2 / 2 + v ^ 2 / 2 = 0 by ring, Real.exp_zero]
  calc |psi k v| * |v| ^ (2 * m)
      = |psi k v| * ((2 : ℝ) ^ m * (v ^ 2 / 2) ^ m) := by rw [hpow]
    _ ≤ (C₀ * Real.exp (-v ^ 2 / 2)) * ((2 : ℝ) ^ m * (v ^ 2 / 2) ^ m) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ ≤ (C₀ * Real.exp (-v ^ 2 / 2)) * ((2 : ℝ) ^ m * ((m.factorial : ℝ) * Real.exp (v ^ 2 / 2))) := by
        gcongr
    _ = C₀ * (2 : ℝ) ^ m * (m.factorial : ℝ) * (Real.exp (-v ^ 2 / 2) * Real.exp (v ^ 2 / 2)) := by
        ring
    _ = C₀ * (2 : ℝ) ^ m * (m.factorial : ℝ) := by rw [hexp_inv, mul_one]

private lemma integrable_psi_mul_pow (k m : ℕ) :
    Integrable (fun v : ℝ => |psi k v| * (1 + |v|) ^ m) volume := by
  obtain ⟨C, _, hbound⟩ := psi_decay k m
  have hgauss : Integrable (fun v : ℝ => C * Real.exp (-(1 / 2 : ℝ) * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul C
  refine hgauss.mono' ?_ (Eventually.of_forall fun v => ?_)
  · exact (((psi_contDiff k).continuous.abs).mul
      ((continuous_const.add continuous_abs).pow m)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    convert hbound v using 2; ring

private lemma tendsto_psi_atTop (k : ℕ) : Tendsto (psi k) atTop (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := psi_inv_pow_bound k 1
  refine squeeze_zero_norm' (a := fun v => C / v ^ 2) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with v hv
    rw [Real.norm_eq_abs]
    simpa [pow_two, sq_abs] using hbound v hv.ne'
  · have hinv : Tendsto (fun v : ℝ => (v ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_pow_atTop (by norm_num : 2 ≠ 0))
    simpa [div_eq_mul_inv] using hinv.const_mul C

private lemma tendsto_psi_atBot (k : ℕ) : Tendsto (psi k) atBot (𝓝 0) := by
  obtain ⟨C, _, hbound⟩ := psi_inv_pow_bound k 1
  refine squeeze_zero_norm' (a := fun v => C / v ^ 2) ?_ ?_
  · filter_upwards [eventually_lt_atBot (0 : ℝ)] with v hv
    rw [Real.norm_eq_abs]
    simpa [pow_two, sq_abs] using hbound v hv.ne
  · have hsq : Tendsto (fun v : ℝ => v ^ 2) atBot atTop := by
      have : (fun v : ℝ => v ^ 2) = (fun u : ℝ => u ^ 2) ∘ (fun v => -v) := by ext v; simp
      rw [this]
      exact (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp tendsto_neg_atBot_atTop
    simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hsq).const_mul C

private lemma integral_psi_succ (k : ℕ) : ∫ v : ℝ, psi (k + 1) v = 0 := by
  have hderiv : ∀ v : ℝ, HasDerivAt (psi k) (psi (k + 1) v) v := fun v => by
    rw [psi_succ]
    exact ((psi_contDiff k).differentiable (by simp) v).hasDerivAt
  have hint : Integrable (psi (k + 1)) volume := by
    have h0 := integrable_psi_mul_pow (k + 1) 0
    refine h0.mono' (psi_contDiff (k + 1)).continuous.aestronglyMeasurable
      (Eventually.of_forall fun v => by simp [Real.norm_eq_abs])
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv hint (tendsto_psi_atBot k) (tendsto_psi_atTop k)
  simpa using hftc

/-! ### Section 2: 1D heat semigroup, Gaussian moments, and differentiation under the integral -/

private noncomputable def heat1D (t : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) * f y

private lemma coeff_heat1D_eq {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) = (Real.sqrt (4 * Real.pi * t))⁻¹ := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)]
  congr 1; ring

private lemma integral_gaussian_one {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * t)) = 1 := by
  have hg : ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * t)) = Real.sqrt (4 * Real.pi * t) := by
    have heq : (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t))) =
        fun z => Real.exp (-(1 / (4 * t)) * z ^ 2) := by
      ext z; congr 1; ring
    rw [heq, integral_gaussian]
    congr 1; field_simp [ht.ne']
  rw [hg, coeff_heat1D_eq ht, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

private lemma integral_gaussian_lin {t : ℝ} :
    ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * t)) * z = 0 := by
  have hodd : ∀ z : ℝ, Real.exp (-(-z) ^ 2 / (4 * t)) * (-z) = -(Real.exp (-z ^ 2 / (4 * t)) * z) := by
    intro z; simp
  have heq : (∫ z : ℝ, Real.exp (-z ^ 2 / (4 * t)) * z) =
      ∫ z : ℝ, Real.exp (-(-z) ^ 2 / (4 * t)) * (-z) := (integral_neg_eq_self _ _).symm
  simp_rw [hodd, integral_neg] at heq
  linarith

private lemma integrable_exp_mul_sq {t : ℝ} (ht : 0 < t) :
    Integrable (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t)) * z ^ 2) volume := by
  have hdom : Integrable (fun z : ℝ => (8 * t) * Real.exp (-(1 / (8 * t)) * z ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * t))).const_mul (8 * t)
  refine hdom.mono' ?_ (Eventually.of_forall fun z => ?_)
  · exact ((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)).mul
      (continuous_id.pow 2)).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    have hle : z ^ 2 / (8 * t) ≤ Real.exp (z ^ 2 / (8 * t)) := by
      linarith [Real.add_one_le_exp (z ^ 2 / (8 * t))]
    have hmul : Real.exp (-z ^ 2 / (4 * t)) * Real.exp (z ^ 2 / (8 * t)) =
        Real.exp (-(1 / (8 * t)) * z ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have hz2 : Real.exp (-z ^ 2 / (4 * t)) * z ^ 2 =
        (8 * t) * (Real.exp (-z ^ 2 / (4 * t)) * (z ^ 2 / (8 * t))) := by
      field_simp [ht.ne']
    calc Real.exp (-z ^ 2 / (4 * t)) * z ^ 2
        = (8 * t) * (Real.exp (-z ^ 2 / (4 * t)) * (z ^ 2 / (8 * t))) := hz2
      _ ≤ (8 * t) * (Real.exp (-z ^ 2 / (4 * t)) * Real.exp (z ^ 2 / (8 * t))) := by gcongr
      _ = (8 * t) * Real.exp (-(1 / (8 * t)) * z ^ 2) := by rw [hmul]

private lemma integral_gaussian_sq {t : ℝ} (ht : 0 < t) :
    (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * t)) * z ^ 2 = 2 * t := by
  -- Use F(z) = -2*t * z * exp(-z^2 / (4t)), whose derivative is (z^2 - 2*t) * exp(-z^2 / (4t)).
  let F : ℝ → ℝ := fun z => -2 * t * z * Real.exp (-z ^ 2 / (4 * t))
  have hderiv : ∀ z : ℝ, HasDerivAt F
      (Real.exp (-z ^ 2 / (4 * t)) * z ^ 2 - 2 * t * Real.exp (-z ^ 2 / (4 * t))) z := by
    intro z
    have h1 : HasDerivAt (fun u : ℝ => -2 * t * u) (-2 * t) z := by
      simpa using (hasDerivAt_id z).const_mul (-2 * t)
    have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / (4 * t)))
        (Real.exp (-z ^ 2 / (4 * t)) * (-z / (2 * t))) z := by
      have ha : HasDerivAt (fun u : ℝ => -u ^ 2 / (4 * t)) (-z / (2 * t)) z := by
        have hsq : HasDerivAt (fun u : ℝ => -u ^ 2 / (4 * t)) (-(2 * z ^ (2 - 1)) / (4 * t)) z :=
          ((hasDerivAt_pow 2 z).neg).div_const (4 * t)
        have hval : -(2 * z ^ (2 - 1)) / (4 * t) = -z / (2 * t) := by
          norm_num; ring
        rwa [hval] at hsq
      exact ha.exp
    have hprod : HasDerivAt F
        ((-2 * t) * Real.exp (-z ^ 2 / (4 * t)) +
          (-2 * t * z) * (Real.exp (-z ^ 2 / (4 * t)) * (-z / (2 * t)))) z :=
      h1.mul h2
    have hval : (-2 * t) * Real.exp (-z ^ 2 / (4 * t)) +
        (-2 * t * z) * (Real.exp (-z ^ 2 / (4 * t)) * (-z / (2 * t))) =
        Real.exp (-z ^ 2 / (4 * t)) * z ^ 2 - 2 * t * Real.exp (-z ^ 2 / (4 * t)) := by
      field_simp [ht.ne']; ring
    rwa [hval] at hprod
  have hint_exp : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t))) volume := by
    have : (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t))) =
        fun z => Real.exp (-(1 / (4 * t)) * z ^ 2) := by ext z; congr 1; ring
    rw [this]
    exact integrable_exp_neg_mul_sq (by positivity)
  have hint_sq : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t)) * z ^ 2) volume :=
    integrable_exp_mul_sq ht
  have hF_lim : ∀ (l : Filter ℝ), Tendsto (fun z : ℝ => |z|) l atTop → Tendsto F l (𝓝 0) := by
    intro l hl
    refine squeeze_zero_norm' (a := fun z => (8 * t ^ 2) / |z|) ?_ ?_
    · filter_upwards [hl.eventually (eventually_gt_atTop (0 : ℝ))] with z hz
      rw [Real.norm_eq_abs]
      have h1 : z ^ 2 / (4 * t) ≤ Real.exp (z ^ 2 / (4 * t)) := by
        linarith [Real.add_one_le_exp (z ^ 2 / (4 * t))]
      have hexp_inv : Real.exp (-z ^ 2 / (4 * t)) * Real.exp (z ^ 2 / (4 * t)) = 1 := by
        rw [← Real.exp_add]; have : -z ^ 2 / (4 * t) + z ^ 2 / (4 * t) = 0 := by ring
        rw [this, Real.exp_zero]
      rw [le_div_iff₀ hz]
      have hFabs : |F z| = 2 * t * |z| * Real.exp (-z ^ 2 / (4 * t)) := by
        simp only [F, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos ht,
          abs_of_pos (Real.exp_pos _)]
      rw [hFabs]
      have hsq : |z| * |z| = (4 * t) * (z ^ 2 / (4 * t)) := by
        rw [← sq, sq_abs]; field_simp [ht.ne']
      calc 2 * t * |z| * Real.exp (-z ^ 2 / (4 * t)) * |z|
          = 2 * t * (|z| * |z|) * Real.exp (-z ^ 2 / (4 * t)) := by ring
        _ = 8 * t ^ 2 * (z ^ 2 / (4 * t) * Real.exp (-z ^ 2 / (4 * t))) := by rw [hsq]; ring
        _ ≤ 8 * t ^ 2 * (Real.exp (z ^ 2 / (4 * t)) * Real.exp (-z ^ 2 / (4 * t))) := by gcongr
        _ = 8 * t ^ 2 := by rw [mul_comm (Real.exp _), hexp_inv, mul_one]
    · simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hl).const_mul (8 * t ^ 2)
  have htop : Tendsto F atTop (𝓝 0) :=
    hF_lim atTop (tendsto_atTop_mono (fun z => le_abs_self z) tendsto_id)
  have hbot : Tendsto F atBot (𝓝 0) :=
    hF_lim atBot (tendsto_atTop_mono (fun z => neg_le_abs z) tendsto_neg_atBot_atTop)
  have hftc := integral_of_hasDerivAt_of_tendsto hderiv (hint_sq.sub (hint_exp.const_mul (2 * t)))
    hbot htop
  rw [sub_self, integral_sub hint_sq (hint_exp.const_mul (2 * t)), integral_const_mul,
    sub_eq_zero] at hftc
  rw [hftc]
  have h1 := integral_gaussian_one ht
  calc (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (2 * t * ∫ z, Real.exp (-z ^ 2 / (4 * t)))
      = 2 * t * ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ∫ z, Real.exp (-z ^ 2 / (4 * t))) := by ring
    _ = 2 * t * 1 := by rw [h1]
    _ = 2 * t := mul_one _

private lemma heat1D_quad {t : ℝ} (ht : 0 < t) (x : ℝ) :
    heat1D t (fun y => y ^ 2 - 2 * t) x = x ^ 2 := by
  unfold heat1D
  -- Substitute z = x - y (i.e. y = x - z).
  have hsub : (∫ y : ℝ, Real.exp (-(x - y) ^ 2 / (4 * t)) * (y ^ 2 - 2 * t)) =
      ∫ z : ℝ, Real.exp (-z ^ 2 / (4 * t)) * ((x - z) ^ 2 - 2 * t) := by
    simpa [sub_sub_cancel] using
      integral_sub_left_eq_self (fun z => Real.exp (-z ^ 2 / (4 * t)) * ((x - z) ^ 2 - 2 * t))
        volume x
  rw [hsub]
  have hint0 : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t))) volume := by
    have : (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t))) =
        fun z => Real.exp (-(1 / (4 * t)) * z ^ 2) := by ext z; congr 1; ring
    rw [this]; exact integrable_exp_neg_mul_sq (by positivity)
  have hint2 : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t)) * z ^ 2) volume :=
    integrable_exp_mul_sq ht
  have hint1 : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t)) * z) volume := by
    have hdom : Integrable (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t)) * (1 + z ^ 2)) volume := by
      refine (hint0.add hint2).congr (Eventually.of_forall fun z => ?_)
      simp only [Pi.add_apply]; ring
    refine hdom.mono' ((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)).mul
        continuous_id).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    have : |z| ≤ 1 + z ^ 2 := by nlinarith [sq_abs z, sq_nonneg (|z| - 1)]
    gcongr
  have hexp : (fun z : ℝ => Real.exp (-z ^ 2 / (4 * t)) * ((x - z) ^ 2 - 2 * t)) =
      fun z => ((x ^ 2 - 2 * t) * Real.exp (-z ^ 2 / (4 * t)) -
        (2 * x) * (Real.exp (-z ^ 2 / (4 * t)) * z)) +
        Real.exp (-z ^ 2 / (4 * t)) * z ^ 2 := by
    ext z; ring
  have hint01 : Integrable (fun z : ℝ => (x ^ 2 - 2 * t) * Real.exp (-z ^ 2 / (4 * t)) -
      (2 * x) * (Real.exp (-z ^ 2 / (4 * t)) * z)) volume :=
    (hint0.const_mul _).sub (hint1.const_mul _)
  rw [hexp, integral_add hint01 hint2,
    integral_sub (hint0.const_mul _) (hint1.const_mul _),
    integral_const_mul, integral_const_mul, integral_gaussian_lin, mul_zero, sub_zero]
  have h1 := integral_gaussian_one ht
  have h2 := integral_gaussian_sq ht
  calc (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
        ((x ^ 2 - 2 * t) * (∫ z, Real.exp (-z ^ 2 / (4 * t))) +
          ∫ z, Real.exp (-z ^ 2 / (4 * t)) * z ^ 2)
      = (x ^ 2 - 2 * t) * ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ∫ z, Real.exp (-z ^ 2 / (4 * t))) +
          ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ∫ z, Real.exp (-z ^ 2 / (4 * t)) * z ^ 2) := by ring
    _ = (x ^ 2 - 2 * t) * 1 + 2 * t := by rw [h1, h2]
    _ = x ^ 2 := by ring

/-- Integrability of `y ↦ psi k ((x - y) / √(4t)) * f y` for any continuous `f` with
degree-8 polynomial growth. -/
private lemma integrable_psi_heat (k : ℕ) {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {A : ℝ} (hA : 0 ≤ A)
    (hf_bound : ∀ y : ℝ, |f y| ≤ A * (1 + |y|) ^ 8) (x : ℝ) :
    Integrable (fun y : ℝ => psi k ((x - y) / Real.sqrt (4 * t)) * f y) volume := by
  let s := Real.sqrt (4 * t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨C, hC, hdec⟩ := psi_decay k 0
  have hdom : Integrable (fun y : ℝ => C * A * Real.exp (-((x - y) / s) ^ 2 / 2) * (1 + |y|) ^ 8)
      volume := by
    -- Substitute z = x - y; on z, (1 + |x - z|)^8 ≤ (1 + |x|)^8 * (1 + |z|)^8.
    have h1 : Integrable (fun z : ℝ =>
        (C * A * (1 + |x|) ^ 8) * (Real.exp (-(z / s) ^ 2 / 2) * (1 + |z|) ^ 8)) volume := by
      -- Bound (1 + |z|)^8 ≤ M * exp((z/s)^2 / 4).
      have h8 : ∃ M : ℝ, 0 < M ∧ ∀ z : ℝ, (1 + |z|) ^ 8 ≤ M * Real.exp ((z / s) ^ 2 / 4) := by
        obtain ⟨M₀, hM₀, hM₀b⟩ := poly_mul_pow_le_exp 1 8
        refine ⟨M₀ * (1 + s) ^ 8, by positivity, fun z => ?_⟩
        have hzs : 1 + |z| ≤ (1 + s) * (1 + |z / s|) := by
          rw [abs_div, abs_of_pos hs_pos]
          have : |z| = s * (|z| / s) := by field_simp [hs_pos.ne']
          nlinarith [div_nonneg (abs_nonneg z) hs_pos.le]
        have h1' : (1 + |z|) ^ 8 ≤ (1 + s) ^ 8 * (1 + |z / s|) ^ 8 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hzs 8
        have h2' : (1 + |z / s|) ^ 8 ≤ M₀ * Real.exp ((z / s) ^ 2 / 4) := by
          simpa using hM₀b (z / s)
        calc (1 + |z|) ^ 8 ≤ (1 + s) ^ 8 * (1 + |z / s|) ^ 8 := h1'
          _ ≤ (1 + s) ^ 8 * (M₀ * Real.exp ((z / s) ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_left h2' (by positivity)
          _ = M₀ * (1 + s) ^ 8 * Real.exp ((z / s) ^ 2 / 4) := by ring
      obtain ⟨M, hM, hMb⟩ := h8
      have hg : Integrable (fun z : ℝ =>
          (C * A * (1 + |x|) ^ 8 * M) * Real.exp (-(1 / (4 * s ^ 2)) * z ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (4 * s ^ 2))).const_mul _
      refine hg.mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact (continuous_const.mul ((Real.continuous_exp.comp
            (((continuous_id.div_const s).pow 2).neg.div_const 2)).mul
            ((continuous_const.add continuous_abs).pow 8))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hexp : Real.exp (-(z / s) ^ 2 / 2) * Real.exp ((z / s) ^ 2 / 4) =
            Real.exp (-(1 / (4 * s ^ 2)) * z ^ 2) := by
          rw [← Real.exp_add]; congr 1; field_simp [hs_pos.ne']; ring
        calc C * A * (1 + |x|) ^ 8 * (Real.exp (-(z / s) ^ 2 / 2) * (1 + |z|) ^ 8)
            ≤ C * A * (1 + |x|) ^ 8 *
                (Real.exp (-(z / s) ^ 2 / 2) * (M * Real.exp ((z / s) ^ 2 / 4))) := by
              gcongr; exact hMb z
          _ = C * A * (1 + |x|) ^ 8 * M *
                (Real.exp (-(z / s) ^ 2 / 2) * Real.exp ((z / s) ^ 2 / 4)) := by ring
          _ = C * A * (1 + |x|) ^ 8 * M * Real.exp (-(1 / (4 * s ^ 2)) * z ^ 2) := by rw [hexp]
    have hshift : Integrable (fun y : ℝ =>
        (C * A * (1 + |x|) ^ 8) * (Real.exp (-((x - y) / s) ^ 2 / 2) * (1 + |x - y|) ^ 8)) volume :=
      h1.comp_sub_left x
    refine hshift.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        ((((continuous_const.sub continuous_id).div_const s).pow 2).neg.div_const 2))).mul
        ((continuous_const.add continuous_abs).pow 8)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have htri : 1 + |y| ≤ (1 + |x|) * (1 + |x - y|) := by
        have : |y| ≤ |x| + |x - y| := by
          calc |y| = |x - (x - y)| := by congr 1; ring
            _ ≤ |x| + |x - y| := abs_sub _ _
        nlinarith [abs_nonneg x, abs_nonneg (x - y)]
      have hpow : (1 + |y|) ^ 8 ≤ (1 + |x|) ^ 8 * (1 + |x - y|) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri 8
      calc C * A * Real.exp (-((x - y) / s) ^ 2 / 2) * (1 + |y|) ^ 8
          ≤ C * A * Real.exp (-((x - y) / s) ^ 2 / 2) * ((1 + |x|) ^ 8 * (1 + |x - y|) ^ 8) := by
            gcongr
        _ = C * A * (1 + |x|) ^ 8 * (Real.exp (-((x - y) / s) ^ 2 / 2) * (1 + |x - y|) ^ 8) := by
            ring
  refine hdom.mono' ?_ (Eventually.of_forall fun y => ?_)
  · exact (((psi_contDiff k).continuous.comp
      ((continuous_const.sub continuous_id).div_const s)).mul hf_cont).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul]
    have h1 : |psi k ((x - y) / s)| ≤ C * Real.exp (-((x - y) / s) ^ 2 / 2) := by
      simpa using hdec ((x - y) / s)
    calc |psi k ((x - y) / s)| * |f y|
        ≤ (C * Real.exp (-((x - y) / s) ^ 2 / 2)) * (A * (1 + |y|) ^ 8) :=
          mul_le_mul h1 (hf_bound y) (abs_nonneg _) (by positivity)
      _ = C * A * Real.exp (-((x - y) / s) ^ 2 / 2) * (1 + |y|) ^ 8 := by ring

/-- Exact derivative formula for `heat1D t f`: differentiating under the integral sign `k` times. -/
private lemma hasDerivAt_integral_psi_heat (k : ℕ) {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {A : ℝ} (hA : 0 ≤ A)
    (hf_bound : ∀ y : ℝ, |f y| ≤ A * (1 + |y|) ^ 8) (x₀ : ℝ) :
    HasDerivAt (fun x : ℝ => ∫ y : ℝ, psi k ((x - y) / Real.sqrt (4 * t)) * f y)
      ((Real.sqrt (4 * t))⁻¹ * ∫ y : ℝ, psi (k + 1) ((x₀ - y) / Real.sqrt (4 * t)) * f y) x₀ := by
  let s := Real.sqrt (4 * t)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  obtain ⟨C, hC, hdec⟩ := psi_decay (k + 1) 0
  -- Uniform integrable bound on x ∈ ball x₀ 1.
  -- For |x - x₀| < 1: (x₀ - y)^2 ≤ 2*(x - y)^2 + 2, so -(x-y)^2/(2 s^2) ≤ -(x₀-y)^2/(4 s^2) + 1/(2 s^2).
  let B₀ : ℝ := s⁻¹ * C * A * Real.exp (1 / (2 * s ^ 2))
  let bound : ℝ → ℝ := fun y => B₀ * Real.exp (-((x₀ - y) ^ 2) / (4 * s ^ 2)) * (1 + |y|) ^ 8
  have hbound_int : Integrable bound volume := by
    have hshift : Integrable (fun z : ℝ =>
        (B₀ * (1 + |x₀|) ^ 8) * (Real.exp (-z ^ 2 / (4 * s ^ 2)) * (1 + |z|) ^ 8)) volume := by
      obtain ⟨M₀, hM₀, hM₀b⟩ := poly_mul_pow_le_exp 1 8
      have h8 : ∀ z : ℝ, (1 + |z|) ^ 8 ≤ M₀ * (1 + 2 * s) ^ 8 * Real.exp (z ^ 2 / (8 * s ^ 2)) := by
        intro z
        have hzs : 1 + |z| ≤ (1 + 2 * s) * (1 + |z / (2 * s)|) := by
          rw [abs_div, abs_of_pos (by positivity : 0 < 2 * s)]
          have : |z| = (2 * s) * (|z| / (2 * s)) := by field_simp [hs_pos.ne']
          nlinarith [div_nonneg (abs_nonneg z) (by positivity : 0 ≤ 2 * s)]
        have h1' : (1 + |z|) ^ 8 ≤ (1 + 2 * s) ^ 8 * (1 + |z / (2 * s)|) ^ 8 := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hzs 8
        have h2' : (1 + |z / (2 * s)|) ^ 8 ≤ M₀ * Real.exp ((z / (2 * s)) ^ 2 / 4) := by
          simpa using hM₀b (z / (2 * s))
        have hexp_le : Real.exp ((z / (2 * s)) ^ 2 / 4) ≤ Real.exp (z ^ 2 / (8 * s ^ 2)) := by
          apply Real.exp_le_exp.mpr
          have : (z / (2 * s)) ^ 2 / 4 = z ^ 2 / (16 * s ^ 2) := by field_simp [hs_pos.ne']; ring
          rw [this]
          have hnn : 0 ≤ z ^ 2 / (16 * s ^ 2) := by positivity
          linarith [show z ^ 2 / (8 * s ^ 2) = 2 * (z ^ 2 / (16 * s ^ 2)) by ring]
        calc (1 + |z|) ^ 8 ≤ (1 + 2 * s) ^ 8 * (1 + |z / (2 * s)|) ^ 8 := h1'
          _ ≤ (1 + 2 * s) ^ 8 * (M₀ * Real.exp ((z / (2 * s)) ^ 2 / 4)) :=
              mul_le_mul_of_nonneg_left h2' (by positivity)
          _ ≤ (1 + 2 * s) ^ 8 * (M₀ * Real.exp (z ^ 2 / (8 * s ^ 2))) := by gcongr
          _ = M₀ * (1 + 2 * s) ^ 8 * Real.exp (z ^ 2 / (8 * s ^ 2)) := by ring
      have hg : Integrable (fun z : ℝ =>
          (B₀ * (1 + |x₀|) ^ 8 * (M₀ * (1 + 2 * s) ^ 8)) *
            Real.exp (-(1 / (8 * s ^ 2)) * z ^ 2)) volume :=
        (integrable_exp_neg_mul_sq (by positivity : 0 < 1 / (8 * s ^ 2))).const_mul _
      refine hg.mono' ?_ (Eventually.of_forall fun z => ?_)
      · exact (continuous_const.mul ((Real.continuous_exp.comp
            ((continuous_id.pow 2).neg.div_const _)).mul
            ((continuous_const.add continuous_abs).pow 8))).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        have hexp : Real.exp (-z ^ 2 / (4 * s ^ 2)) * Real.exp (z ^ 2 / (8 * s ^ 2)) =
            Real.exp (-(1 / (8 * s ^ 2)) * z ^ 2) := by
          rw [← Real.exp_add]; congr 1; field_simp [hs_pos.ne']; ring
        calc B₀ * (1 + |x₀|) ^ 8 * (Real.exp (-z ^ 2 / (4 * s ^ 2)) * (1 + |z|) ^ 8)
            ≤ B₀ * (1 + |x₀|) ^ 8 * (Real.exp (-z ^ 2 / (4 * s ^ 2)) *
                (M₀ * (1 + 2 * s) ^ 8 * Real.exp (z ^ 2 / (8 * s ^ 2)))) := by gcongr; exact h8 z
          _ = B₀ * (1 + |x₀|) ^ 8 * (M₀ * (1 + 2 * s) ^ 8) *
                (Real.exp (-z ^ 2 / (4 * s ^ 2)) * Real.exp (z ^ 2 / (8 * s ^ 2))) := by ring
          _ = _ := by rw [hexp]
    have hcomp := hshift.comp_sub_left x₀
    refine hcomp.mono' ?_ (Eventually.of_forall fun y => ?_)
    · exact ((continuous_const.mul (Real.continuous_exp.comp
        (((continuous_const.sub continuous_id).pow 2).neg.div_const _))).mul
        ((continuous_const.add continuous_abs).pow 8)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (by positivity)]
      have htri : 1 + |y| ≤ (1 + |x₀|) * (1 + |x₀ - y|) := by
        have : |y| ≤ |x₀| + |x₀ - y| := by
          calc |y| = |x₀ - (x₀ - y)| := by congr 1; ring
            _ ≤ |x₀| + |x₀ - y| := abs_sub _ _
        nlinarith [abs_nonneg x₀, abs_nonneg (x₀ - y)]
      have hpow : (1 + |y|) ^ 8 ≤ (1 + |x₀|) ^ 8 * (1 + |x₀ - y|) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri 8
      dsimp only [bound]
      calc B₀ * Real.exp (-(x₀ - y) ^ 2 / (4 * s ^ 2)) * (1 + |y|) ^ 8
          ≤ B₀ * Real.exp (-(x₀ - y) ^ 2 / (4 * s ^ 2)) * ((1 + |x₀|) ^ 8 * (1 + |x₀ - y|) ^ 8) := by
            gcongr
        _ = B₀ * (1 + |x₀|) ^ 8 * (Real.exp (-(x₀ - y) ^ 2 / (4 * s ^ 2)) * (1 + |x₀ - y|) ^ 8) := by
            ring
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x y => psi k ((x - y) / s) * f y)
    (F' := fun x y => s⁻¹ * (psi (k + 1) ((x - y) / s) * f y))
    (bound := bound)
    (Metric.ball_mem_nhds x₀ zero_lt_one)
    (Eventually.of_forall fun x =>
      (((psi_contDiff k).continuous.comp ((continuous_const.sub continuous_id).div_const s)).mul
        hf_cont).aestronglyMeasurable)
    (integrable_psi_heat k ht hf_cont hA hf_bound x₀)
    ((continuous_const.mul (((psi_contDiff (k + 1)).continuous.comp
      ((continuous_const.sub continuous_id).div_const s)).mul hf_cont)).aestronglyMeasurable)
    (Eventually.of_forall fun y x hx => by
      have hdx : |x - x₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hx
      have hsq : (x₀ - y) ^ 2 ≤ 2 * (x - y) ^ 2 + 2 := by
        have h1 : (x₀ - y) ^ 2 = ((x - y) - (x - x₀)) ^ 2 := by ring
        have h2 : (x - x₀) ^ 2 ≤ 1 := by nlinarith [sq_abs (x - x₀), abs_nonneg (x - x₀)]
        nlinarith [sq_nonneg ((x - y) + (x - x₀))]
      have hexp_le : Real.exp (-((x - y) / s) ^ 2 / 2) ≤
          Real.exp (1 / (2 * s ^ 2)) * Real.exp (-(x₀ - y) ^ 2 / (4 * s ^ 2)) := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have h4s : 0 < 4 * s ^ 2 := by positivity
        rw [show -((x - y) / s) ^ 2 / 2 = -(2 * (x - y) ^ 2) / (4 * s ^ 2) by
          field_simp [hs_pos.ne']; ring]
        rw [show 1 / (2 * s ^ 2) + -(x₀ - y) ^ 2 / (4 * s ^ 2) = (2 - (x₀ - y) ^ 2) / (4 * s ^ 2) by
          field_simp [hs_pos.ne']; ring]
        exact div_le_div_of_nonneg_right (by linarith) h4s.le
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs_pos)]
      have hpsi : |psi (k + 1) ((x - y) / s)| ≤ C * Real.exp (-((x - y) / s) ^ 2 / 2) := by
        simpa using hdec ((x - y) / s)
      dsimp only [bound, B₀]
      calc s⁻¹ * (|psi (k + 1) ((x - y) / s)| * |f y|)
          ≤ s⁻¹ * ((C * Real.exp (-((x - y) / s) ^ 2 / 2)) * (A * (1 + |y|) ^ 8)) := by
            gcongr; exact hf_bound y
        _ ≤ s⁻¹ * ((C * (Real.exp (1 / (2 * s ^ 2)) * Real.exp (-(x₀ - y) ^ 2 / (4 * s ^ 2)))) *
              (A * (1 + |y|) ^ 8)) := by gcongr
        _ = s⁻¹ * C * A * Real.exp (1 / (2 * s ^ 2)) *
              Real.exp (-(x₀ - y) ^ 2 / (4 * s ^ 2)) * (1 + |y|) ^ 8 := by ring)
    hbound_int
    (Eventually.of_forall fun y x _ => by
      have hlin : HasDerivAt (fun u : ℝ => (u - y) / s) s⁻¹ x := by
        simpa [div_eq_mul_inv] using ((hasDerivAt_id x).sub_const y).div_const s
      have hdpsi : HasDerivAt (psi k) (psi (k + 1) ((x - y) / s)) ((x - y) / s) := by
        rw [psi_succ]; exact ((psi_contDiff k).differentiable (by simp) _).hasDerivAt
      have hcomp : HasDerivAt (fun x : ℝ => psi k ((x - y) / s) * f y)
          (psi (k + 1) ((x - y) / s) * s⁻¹ * f y) x :=
        (hdpsi.comp x hlin).mul_const (f y)
      have hval : psi (k + 1) ((x - y) / s) * s⁻¹ * f y =
          s⁻¹ * (psi (k + 1) ((x - y) / s) * f y) := by ring
      rwa [hval] at hcomp)
  simpa only [integral_const_mul] using hres.2

private lemma contDiff_and_iteratedDeriv_heat1D (k : ℕ) {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {A : ℝ} (hA : 0 ≤ A)
    (hf_bound : ∀ y : ℝ, |f y| ≤ A * (1 + |y|) ^ 8) :
    ∀ x : ℝ, iteratedDeriv k (heat1D t f) x =
      (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (Real.sqrt (4 * t))⁻¹ ^ k *
        ∫ y : ℝ, psi k ((x - y) / Real.sqrt (4 * t)) * f y := by
  induction k with
  | zero =>
    intro x
    simp only [iteratedDeriv_zero, pow_zero, mul_one, psi, heat1D]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun y => ?_)
    dsimp only
    congr 2
    rw [div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * t)]
    ring
  | succ k ih =>
    intro x
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (heat1D t f) = fun u =>
        (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (Real.sqrt (4 * t))⁻¹ ^ k *
          ∫ y : ℝ, psi k ((u - y) / Real.sqrt (4 * t)) * f y := funext ih
    rw [hfun]
    have hd := (hasDerivAt_integral_psi_heat k ht hf_cont hA hf_bound x).const_mul
      ((4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * (Real.sqrt (4 * t))⁻¹ ^ k)
    rw [hd.deriv, pow_succ]
    ring

private lemma contDiff_integral_psi_heat {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {A : ℝ} (hA : 0 ≤ A)
    (hf_bound : ∀ y : ℝ, |f y| ≤ A * (1 + |y|) ^ 8) (n : ℕ) :
    ∀ k : ℕ, ContDiff ℝ n (fun x : ℝ => ∫ y : ℝ, psi k ((x - y) / Real.sqrt (4 * t)) * f y) := by
  induction n with
  | zero =>
    intro k
    rw [Nat.cast_zero, contDiff_zero]
    exact continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_integral_psi_heat k ht hf_cont hA hf_bound x).continuousAt
  | succ n ih =>
    intro k
    rw [Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (hasDerivAt_integral_psi_heat k ht hf_cont hA hf_bound x).differentiableAt,
      by simp, ?_⟩
    have hderiv_eq : deriv (fun x : ℝ => ∫ y : ℝ, psi k ((x - y) / Real.sqrt (4 * t)) * f y) =
        fun x => (Real.sqrt (4 * t))⁻¹ *
          ∫ y : ℝ, psi (k + 1) ((x - y) / Real.sqrt (4 * t)) * f y := by
      ext x; exact (hasDerivAt_integral_psi_heat k ht hf_cont hA hf_bound x).deriv
    rw [hderiv_eq]
    exact contDiff_const.mul (ih (k + 1))

private lemma contDiff_heat1D {t : ℝ} (ht : 0 < t) {f : ℝ → ℝ}
    (hf_cont : Continuous f) {A : ℝ} (hA : 0 ≤ A)
    (hf_bound : ∀ y : ℝ, |f y| ≤ A * (1 + |y|) ^ 8) :
    ContDiff ℝ (⊤ : ℕ∞) (heat1D t f) := by
  have hEq : heat1D t f = fun x => (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) *
      ∫ y : ℝ, psi 0 ((x - y) / Real.sqrt (4 * t)) * f y := by
    ext x; simpa using contDiff_and_iteratedDeriv_heat1D 0 ht hf_cont hA hf_bound x
  rw [hEq]
  exact contDiff_infty.mpr fun n =>
    contDiff_const.mul (contDiff_integral_psi_heat ht hf_cont hA hf_bound n 0)

/-! ### Section 3: Scales `L n = 2^(32^(n+1))`, smooth cutoffs `chi n`, and counterexample `fEx` -/

private noncomputable def L (n : ℕ) : ℝ := (2 : ℝ) ^ (32 ^ (n + 1))
private noncomputable def tSeq (n : ℕ) : ℝ := (L n) ^ 24
private noncomputable def aSeq (n : ℕ) : ℝ := (L n) ^ 3
private noncomputable def bSeq (n : ℕ) : ℝ := (L n) ^ 16

private lemma L_ge (n : ℕ) : (2 : ℝ) ^ 32 ≤ L n := by
  dsimp only [L]
  exact pow_le_pow_right₀ (by norm_num) (Nat.le_self_pow (Nat.succ_ne_zero n) 32)

private lemma L_pos (n : ℕ) : 0 < L n :=
  lt_of_lt_of_le (by positivity) (L_ge n)

private lemma L_ge_four (n : ℕ) : (4 : ℝ) ≤ L n := by
  have h1 := L_ge n
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
  linarith

private lemma L_succ (n : ℕ) : L (n + 1) = (L n) ^ 32 := by
  dsimp only [L]
  rw [← pow_mul, pow_succ]

private lemma L_strictMono : StrictMono L := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  rw [L_succ]
  have hL : (2 : ℝ) ≤ L n := by linarith [L_ge_four n]
  calc L n = (L n) ^ 1 := (pow_one _).symm
    _ < (L n) ^ 32 := pow_lt_pow_right₀ (by linarith) (by norm_num)

private lemma tSeq_pos (n : ℕ) : 0 < tSeq n := pow_pos (L_pos n) 24
private lemma aSeq_pos (n : ℕ) : 0 < aSeq n := pow_pos (L_pos n) 3
private lemma bSeq_pos (n : ℕ) : 0 < bSeq n := pow_pos (L_pos n) 16

private lemma sqrt_tSeq (n : ℕ) : Real.sqrt (tSeq n) = (L n) ^ 12 := by
  dsimp only [tSeq]
  rw [show (L n) ^ 24 = ((L n) ^ 12) ^ 2 by ring, Real.sqrt_sq (pow_nonneg (L_pos n).le 12)]

private lemma sqrt_four_tSeq (n : ℕ) : Real.sqrt (4 * tSeq n) = 2 * (L n) ^ 12 := by
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)], sqrt_tSeq]

private lemma tSeq_strictMono : StrictMono tSeq := fun m n hmn =>
  pow_lt_pow_left₀ (L_strictMono hmn) (L_pos m).le (by norm_num)

private lemma tendsto_L_atTop : Tendsto L atTop atTop := by
  refine tendsto_atTop_mono (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  dsimp only [L]
  exact pow_le_pow_right₀ (by norm_num) (le_trans (Nat.le_succ n) (Nat.lt_pow_self (by norm_num : 1 < 32)).le)

private lemma tendsto_tSeq_atTop : Tendsto tSeq atTop atTop :=
  (tendsto_pow_atTop (by norm_num : 24 ≠ 0)).comp tendsto_L_atTop

/-- Strict separation of consecutive shells: `2 * bSeq n + 4 < aSeq (n + 1) / 2`. -/
private lemma shell_sep (n : ℕ) : 2 * bSeq n + 4 < aSeq (n + 1) / 2 := by
  dsimp only [bSeq, aSeq]
  rw [L_succ, ← pow_mul]
  have hL : (16 : ℝ) ≤ L n := by
    have h1 := L_ge n
    have h2 : (16 : ℝ) ≤ (2 : ℝ) ^ 32 := by norm_num
    linarith
  have h1 : (L n) ^ 16 ≤ (L n) ^ 95 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have h2 : (4 : ℝ) ≤ (L n) ^ 16 := le_trans (by linarith) (le_self_pow₀ (by linarith) (by norm_num))
  have h3 : (L n) ^ (32 * 3) = (L n) ^ 95 * L n := by ring
  rw [h3]
  nlinarith

private lemma aSeq_lt_bSeq (n : ℕ) : aSeq n < bSeq n := by
  dsimp only [aSeq, bSeq]
  exact pow_lt_pow_right₀ (by linarith [L_ge_four n]) (by norm_num)

private lemma aSeq_ge_four (n : ℕ) : (4 : ℝ) ≤ aSeq n := by
  dsimp only [aSeq]
  have hL := L_ge_four n
  exact le_trans hL (le_self_pow₀ (by linarith) (by norm_num))

/-- Every `k`-th derivative of `Real.smoothTransition` is globally bounded. -/
private lemma smoothTransition_deriv_bound (k : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ u : ℝ, |iteratedDeriv k Real.smoothTransition u| ≤ B := by
  have hcont : Continuous (iteratedDeriv k Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous_iteratedDeriv k
      (WithTop.coe_le_coe.mpr le_top)
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max M 1 + 1, by positivity, fun u => ?_⟩
  by_cases hu : u ∈ Icc (0 : ℝ) 1
  · have h1 : |iteratedDeriv k Real.smoothTransition u| ≤ M := by
      simpa [Real.norm_eq_abs] using hM u hu
    linarith [le_max_left M 1]
  · cases k with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      rw [abs_of_nonneg h0]
      linarith [le_max_right M 1]
    | succ k =>
      have hzero : iteratedDeriv (k + 1) Real.smoothTransition u = 0 := by
        rcases not_and_or.mp hu with hlt | hgt
        · have hlt' : u < 0 := not_le.mp hlt
          have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (0 : ℝ) :=
            Filter.mem_of_superset (Iio_mem_nhds hlt') fun x hx =>
              Real.smoothTransition.zero_of_nonpos hx.le
          rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
          simp
        · have hgt' : 1 < u := not_le.mp hgt
          have hev : Real.smoothTransition =ᶠ[𝓝 u] fun _ => (1 : ℝ) :=
            Filter.mem_of_superset (Ioi_mem_nhds hgt') fun x hx =>
              Real.smoothTransition.one_of_one_le hx.le
          rw [hev.iteratedDeriv_eq, iteratedDeriv_const]
          simp
      rw [hzero, abs_zero]
      positivity

/-- Smooth even shell cutoff `chi n`: equals `1` on `aSeq n ≤ |y| ≤ bSeq n` and `0` for
`|y| ≤ aSeq n / 2` or `|y| ≥ 2 * bSeq n`. -/
private noncomputable def chi (n : ℕ) (y : ℝ) : ℝ :=
  Real.smoothTransition (2 * y / aSeq n - 1) * (1 - Real.smoothTransition (y / bSeq n - 1)) +
  Real.smoothTransition (2 * (-y) / aSeq n - 1) * (1 - Real.smoothTransition ((-y) / bSeq n - 1))

private lemma chi_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (chi n) := by
  have hst := Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.smoothTransition (2 * y / aSeq n - 1)) :=
    hst.comp (((contDiff_const.mul contDiff_id).div_const _).sub contDiff_const)
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => 1 - Real.smoothTransition (y / bSeq n - 1)) :=
    contDiff_const.sub (hst.comp ((contDiff_id.div_const _).sub contDiff_const))
  have h3 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => Real.smoothTransition (2 * (-y) / aSeq n - 1)) :=
    hst.comp (((contDiff_const.mul contDiff_id.neg).div_const _).sub contDiff_const)
  have h4 : ContDiff ℝ (⊤ : ℕ∞) (fun y : ℝ => 1 - Real.smoothTransition ((-y) / bSeq n - 1)) :=
    contDiff_const.sub (hst.comp ((contDiff_id.neg.div_const _).sub contDiff_const))
  exact (h1.mul h2).add (h3.mul h4)

private lemma chi_nonneg (n : ℕ) (y : ℝ) : 0 ≤ chi n y := by
  dsimp only [chi]
  have h1 := Real.smoothTransition.nonneg (2 * y / aSeq n - 1)
  have h2 : 0 ≤ 1 - Real.smoothTransition (y / bSeq n - 1) := by
    linarith [Real.smoothTransition.le_one (y / bSeq n - 1)]
  have h3 := Real.smoothTransition.nonneg (2 * (-y) / aSeq n - 1)
  have h4 : 0 ≤ 1 - Real.smoothTransition ((-y) / bSeq n - 1) := by
    linarith [Real.smoothTransition.le_one ((-y) / bSeq n - 1)]
  positivity

private lemma chi_le_one (n : ℕ) (y : ℝ) : chi n y ≤ 1 := by
  dsimp only [chi]
  have ha := aSeq_pos n
  rcases le_total 0 y with hy | hy
  · have hneg : 2 * (-y) / aSeq n - 1 ≤ 0 := by
      have : 2 * (-y) / aSeq n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hneg, zero_mul, add_zero]
    have h1 := Real.smoothTransition.le_one (2 * y / aSeq n - 1)
    have h1' := Real.smoothTransition.nonneg (2 * y / aSeq n - 1)
    have h2 : 1 - Real.smoothTransition (y / bSeq n - 1) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg (y / bSeq n - 1)]
    have h2' : 0 ≤ 1 - Real.smoothTransition (y / bSeq n - 1) := by
      linarith [Real.smoothTransition.le_one (y / bSeq n - 1)]
    nlinarith
  · have hpos : 2 * y / aSeq n - 1 ≤ 0 := by
      have : 2 * y / aSeq n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      linarith
    rw [Real.smoothTransition.zero_of_nonpos hpos, zero_mul, zero_add]
    have h1 := Real.smoothTransition.le_one (2 * (-y) / aSeq n - 1)
    have h1' := Real.smoothTransition.nonneg (2 * (-y) / aSeq n - 1)
    have h2 : 1 - Real.smoothTransition ((-y) / bSeq n - 1) ≤ 1 := by
      linarith [Real.smoothTransition.nonneg ((-y) / bSeq n - 1)]
    have h2' : 0 ≤ 1 - Real.smoothTransition ((-y) / bSeq n - 1) := by
      linarith [Real.smoothTransition.le_one ((-y) / bSeq n - 1)]
    nlinarith

private lemma chi_eq_one (n : ℕ) {y : ℝ} (hlo : aSeq n ≤ |y|) (hhi : |y| ≤ bSeq n) :
    chi n y = 1 := by
  dsimp only [chi]
  have ha := aSeq_pos n
  have hb := bSeq_pos n
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy] at hlo hhi
    have h1 : 1 ≤ 2 * y / aSeq n - 1 := by
      rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ ha]; linarith
    have h2 : y / bSeq n - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hb]; exact hhi
    have h3 : 2 * (-y) / aSeq n - 1 ≤ 0 := by
      have : 2 * (-y) / aSeq n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2,
      Real.smoothTransition.zero_of_nonpos h3]
    ring
  · rw [abs_of_nonpos hy] at hlo hhi
    have h1 : 1 ≤ 2 * (-y) / aSeq n - 1 := by
      rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ ha]; linarith
    have h2 : (-y) / bSeq n - 1 ≤ 0 := by
      rw [sub_nonpos, div_le_one hb]; exact hhi
    have h3 : 2 * y / aSeq n - 1 ≤ 0 := by
      have : 2 * y / aSeq n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2,
      Real.smoothTransition.zero_of_nonpos h3]
    ring

private lemma chi_eq_zero_of_small (n : ℕ) {y : ℝ} (hy : |y| ≤ aSeq n / 2) :
    chi n y = 0 := by
  dsimp only [chi]
  have ha := aSeq_pos n
  have h1 : 2 * y / aSeq n - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one ha]; linarith [(abs_le.mp hy).2]
  have h2 : 2 * (-y) / aSeq n - 1 ≤ 0 := by
    rw [sub_nonpos, div_le_one ha]; linarith [(abs_le.mp hy).1]
  rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h2]
  ring

private lemma chi_eq_zero_of_large (n : ℕ) {y : ℝ} (hy : 2 * bSeq n ≤ |y|) :
    chi n y = 0 := by
  dsimp only [chi]
  have ha := aSeq_pos n
  have hb := bSeq_pos n
  rcases le_total 0 y with h0 | h0
  · rw [abs_of_nonneg h0] at hy
    have h1 : 1 ≤ y / bSeq n - 1 := by
      rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hb]; linarith
    have h2 : 2 * (-y) / aSeq n - 1 ≤ 0 := by
      have : 2 * (-y) / aSeq n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]
    ring
  · rw [abs_of_nonpos h0] at hy
    have h1 : 1 ≤ (-y) / bSeq n - 1 := by
      rw [le_sub_iff_add_le, show (1 : ℝ) + 1 = 2 by norm_num, le_div_iff₀ hb]; linarith
    have h2 : 2 * y / aSeq n - 1 ≤ 0 := by
      have : 2 * y / aSeq n ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) ha.le
      linarith
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.zero_of_nonpos h2]
    ring

/-- Uniform bound on `|iteratedDeriv k (chi n) y|` independent of both `n` and `y`. -/
private lemma chi_iteratedDeriv_bound (k : ℕ) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ, ∀ y : ℝ, |iteratedDeriv k (chi n) y| ≤ D := by
  -- Helper: bound for `fun y => smoothTransition (c * y - 1)` when `|c| ≤ 1`.
  have hcomp_bound : ∀ j : ℕ, ∃ B : ℝ, 0 < B ∧
      ∀ (c : ℝ), |c| ≤ 1 → ∀ y : ℝ,
        |iteratedDeriv j (fun u => Real.smoothTransition (c * u - 1)) y| ≤ B := by
    intro j
    obtain ⟨B, hB, hBb⟩ := smoothTransition_deriv_bound j
    refine ⟨B, hB, fun c hc y => ?_⟩
    have hst : ContDiff ℝ j Real.smoothTransition := Real.smoothTransition.contDiff
    have hsub : (fun u : ℝ => Real.smoothTransition (c * u - 1)) =
        fun u => (fun z => Real.smoothTransition (z - 1)) (c * u) := rfl
    have hshift : ContDiff ℝ j (fun z : ℝ => Real.smoothTransition (z - 1)) :=
      hst.comp (contDiff_id.sub contDiff_const)
    rw [hsub, iteratedDeriv_comp_const_mul hshift c]
    dsimp only
    have hshift_deriv : iteratedDeriv j (fun z : ℝ => Real.smoothTransition (z - 1)) (c * y) =
        iteratedDeriv j Real.smoothTransition (c * y - 1) := by
      simpa using congrFun (iteratedDeriv_comp_sub_const j Real.smoothTransition (1 : ℝ)) (c * y)
    rw [hshift_deriv, abs_mul, abs_pow]
    calc |c| ^ j * |iteratedDeriv j Real.smoothTransition (c * y - 1)|
        ≤ 1 ^ j * B := mul_le_mul (pow_le_pow_left₀ (abs_nonneg c) hc j) (hBb _) (abs_nonneg _)
          (by positivity)
      _ = B := by simp
  choose B hB hBb using hcomp_bound
  -- Also `1 - smoothTransition (c * u - 1)` has `j`-th derivative bounded by `B j + 1`.
  have hone_sub : ∀ j : ℕ, ∀ (c : ℝ), |c| ≤ 1 → ∀ y : ℝ,
      |iteratedDeriv j (fun u => 1 - Real.smoothTransition (c * u - 1)) y| ≤ B j + 1 := by
    intro j c hc y
    cases j with
    | zero =>
      simp only [iteratedDeriv_zero]
      have h0 := Real.smoothTransition.nonneg (c * y - 1)
      have h1 := Real.smoothTransition.le_one (c * y - 1)
      rw [abs_of_nonneg (by linarith)]
      linarith [hB 0]
    | succ j =>
      have hst : ContDiff ℝ (j + 1 : ℕ) (fun u : ℝ => Real.smoothTransition (c * u - 1)) :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      have heq : iteratedDeriv (j + 1) (fun u => 1 - Real.smoothTransition (c * u - 1)) y =
          -iteratedDeriv (j + 1) (fun u => Real.smoothTransition (c * u - 1)) y := by
        have hsub' : (fun u => 1 - Real.smoothTransition (c * u - 1)) =
            (fun _ => (1 : ℝ)) - (fun u => Real.smoothTransition (c * u - 1)) := rfl
        rw [hsub', iteratedDeriv_sub contDiffAt_const hst.contDiffAt, iteratedDeriv_const]
        simp
      rw [heq, abs_neg]
      linarith [hBb (j + 1) c hc y]
  -- Bound via Leibniz rule `iteratedDeriv_mul`.
  let D : ℝ := 2 * ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * (B (k - j) + 1) + 1
  have hD_pos : 0 < D := by
    have hsum : 0 ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * (B (k - j) + 1) :=
      Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB j).le) (by linarith [hB (k - j)])
    dsimp only [D]; linarith
  refine ⟨D, hD_pos, fun n y => ?_⟩
  have h1a : |(2 / aSeq n : ℝ)| ≤ 1 := by
    rw [abs_of_pos (div_pos (by norm_num) (aSeq_pos n)), div_le_one (aSeq_pos n)]
    linarith [aSeq_ge_four n]
  have h1b : |(1 / bSeq n : ℝ)| ≤ 1 := by
    rw [abs_of_pos (div_pos zero_lt_one (bSeq_pos n)), div_le_one (bSeq_pos n)]
    linarith [aSeq_ge_four n, aSeq_lt_bSeq n]
  have h1an : |(-(2 / aSeq n) : ℝ)| ≤ 1 := by rwa [abs_neg]
  have h1bn : |(-(1 / bSeq n) : ℝ)| ≤ 1 := by rwa [abs_neg]
  have hterm : ∀ c₁ c₂ : ℝ, |c₁| ≤ 1 → |c₂| ≤ 1 →
      |iteratedDeriv k (fun u => Real.smoothTransition (c₁ * u - 1) *
        (1 - Real.smoothTransition (c₂ * u - 1))) y| ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * (B (k - j) + 1) := by
    intro c₁ c₂ hc₁ hc₂
    have hf1 : ContDiffAt ℝ k (fun u => Real.smoothTransition (c₁ * u - 1)) y :=
      (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).contDiffAt
    have hf2 : ContDiffAt ℝ k (fun u => 1 - Real.smoothTransition (c₂ * u - 1)) y :=
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const))).contDiffAt
    have hmul_fn : (fun u => Real.smoothTransition (c₁ * u - 1) *
        (1 - Real.smoothTransition (c₂ * u - 1))) =
        (fun u => Real.smoothTransition (c₁ * u - 1)) *
        (fun u => 1 - Real.smoothTransition (c₂ * u - 1)) := rfl
    rw [hmul_fn, iteratedDeriv_mul hf1 hf2]
    calc |∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
            iteratedDeriv j (fun u => Real.smoothTransition (c₁ * u - 1)) y *
            iteratedDeriv (k - j) (fun u => 1 - Real.smoothTransition (c₂ * u - 1)) y|
        ≤ ∑ j ∈ Finset.range (k + 1), |(k.choose j : ℝ) *
            iteratedDeriv j (fun u => Real.smoothTransition (c₁ * u - 1)) y *
            iteratedDeriv (k - j) (fun u => 1 - Real.smoothTransition (c₂ * u - 1)) y| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * B j * (B (k - j) + 1) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          have h1 := hBb j c₁ hc₁ y
          have h2 := hone_sub (k - j) c₂ hc₂ y
          have hch : (0 : ℝ) ≤ k.choose j := Nat.cast_nonneg _
          have hBpos : 0 ≤ B j := (hB j).le
          have h12 : |iteratedDeriv j (fun u => Real.smoothTransition (c₁ * u - 1)) y| *
              |iteratedDeriv (k - j) (fun u => 1 - Real.smoothTransition (c₂ * u - 1)) y| ≤
              B j * (B (k - j) + 1) :=
            mul_le_mul h1 h2 (abs_nonneg _) hBpos
          calc (k.choose j : ℝ) *
                |iteratedDeriv j (fun u => Real.smoothTransition (c₁ * u - 1)) y| *
                |iteratedDeriv (k - j) (fun u => 1 - Real.smoothTransition (c₂ * u - 1)) y|
              = (k.choose j : ℝ) *
                (|iteratedDeriv j (fun u => Real.smoothTransition (c₁ * u - 1)) y| *
                  |iteratedDeriv (k - j) (fun u => 1 - Real.smoothTransition (c₂ * u - 1)) y|) := by
                ring
            _ ≤ (k.choose j : ℝ) * (B j * (B (k - j) + 1)) :=
                mul_le_mul_of_nonneg_left h12 hch
            _ = (k.choose j : ℝ) * B j * (B (k - j) + 1) := by ring
  have hchi_eq : chi n =
      (fun u => Real.smoothTransition ((2 / aSeq n) * u - 1) *
        (1 - Real.smoothTransition ((1 / bSeq n) * u - 1))) +
      (fun u => Real.smoothTransition ((-(2 / aSeq n)) * u - 1) *
        (1 - Real.smoothTransition ((-(1 / bSeq n)) * u - 1))) := by
    ext u; simp only [chi, Pi.add_apply]; congr 3 <;> ring
  have hcd1 : ContDiffAt ℝ k (fun u => Real.smoothTransition ((2 / aSeq n) * u - 1) *
      (1 - Real.smoothTransition ((1 / bSeq n) * u - 1))) y :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))).contDiffAt
  have hcd2 : ContDiffAt ℝ k (fun u => Real.smoothTransition ((-(2 / aSeq n)) * u - 1) *
      (1 - Real.smoothTransition ((-(1 / bSeq n)) * u - 1))) y :=
    ((Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)).mul
      (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        ((contDiff_const.mul contDiff_id).sub contDiff_const)))).contDiffAt
  rw [hchi_eq, iteratedDeriv_add hcd1 hcd2]
  have ht1 := hterm (2 / aSeq n) (1 / bSeq n) h1a h1b
  have ht2 := hterm (-(2 / aSeq n)) (-(1 / bSeq n)) h1an h1bn
  have habs := abs_add_le
    (iteratedDeriv k (fun u => Real.smoothTransition ((2 / aSeq n) * u - 1) *
      (1 - Real.smoothTransition ((1 / bSeq n) * u - 1))) y)
    (iteratedDeriv k (fun u => Real.smoothTransition (-(2 / aSeq n) * u - 1) *
      (1 - Real.smoothTransition (-(1 / bSeq n) * u - 1))) y)
  dsimp only [D]
  linarith

/-- Constant `cSeq n` chosen so that `heat1D (tSeq n) (fun y => chi n y * (y² - cSeq n)) 0 = 0`. -/
private noncomputable def cSeq (n : ℕ) : ℝ :=
  (∫ y : ℝ, Real.exp (-y ^ 2 / (4 * tSeq n)) * (chi n y * y ^ 2)) /
  (∫ y : ℝ, Real.exp (-y ^ 2 / (4 * tSeq n)) * chi n y)

private lemma denom_cSeq_ge (n : ℕ) :
    (1 / 2 : ℝ) * Real.sqrt (4 * Real.pi * tSeq n) ≤
      ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * tSeq n)) * chi n y := by
  let t := tSeq n
  have ht : 0 < t := tSeq_pos n
  have h_one := integral_gaussian_one ht
  have h_sq := integral_gaussian_sq ht
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have h_tot : ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) = Real.sqrt (4 * Real.pi * t) := by
    rw [coeff_heat1D_eq ht] at h_one
    have := congrArg (Real.sqrt (4 * Real.pi * t) * ·) h_one
    rwa [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul, mul_one] at this
  have h_tot2 : ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * y ^ 2 = 2 * t * Real.sqrt (4 * Real.pi * t) := by
    rw [coeff_heat1D_eq ht] at h_sq
    have := congrArg (Real.sqrt (4 * Real.pi * t) * ·) h_sq
    rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at this
    linarith
  have hint_exp : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t))) volume := by
    have : (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t))) = fun y => Real.exp (-(1 / (4 * t)) * y ^ 2) := by
      ext y; congr 1; ring
    rw [this]; exact integrable_exp_neg_mul_sq (by positivity)
  have hint_chi : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t)) * chi n y) volume := by
    refine hint_exp.mono' ((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)).mul
      (chi_contDiff n).continuous).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (chi_nonneg n y))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (chi_le_one n y)
  have hint_diff : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y)) volume := by
    have : (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y)) =
        fun y => Real.exp (-y ^ 2 / (4 * t)) - Real.exp (-y ^ 2 / (4 * t)) * chi n y := by
      ext y; ring
    rw [this]; exact hint_exp.sub hint_chi
  -- Bound `exp(-y^2/(4t)) * (1 - chi n y)` by `1_{[-a, a]}(y) + (y^2 / b^2) * exp(-y^2/(4t))`.
  have hint_ind : Integrable ((Icc (-aSeq n) (aSeq n)).indicator (fun _ : ℝ => (1 : ℝ))) volume :=
    integrable_indicator_iff measurableSet_Icc |>.mpr (integrableOn_const (hs := measure_Icc_lt_top.ne))
  have hint_markov : Integrable (fun y : ℝ => (bSeq n ^ 2)⁻¹ * (Real.exp (-y ^ 2 / (4 * t)) * y ^ 2))
      volume :=
    (integrable_exp_mul_sq ht).const_mul _
  have hpt : ∀ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y) ≤
      (Icc (-aSeq n) (aSeq n)).indicator (fun _ => (1 : ℝ)) y +
      (bSeq n ^ 2)⁻¹ * (Real.exp (-y ^ 2 / (4 * t)) * y ^ 2) := by
    intro y
    have hexp_le1 : Real.exp (-y ^ 2 / (4 * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by nlinarith) (by positivity))
    have h1mc_le1 : 1 - chi n y ≤ 1 := by linarith [chi_nonneg n y]
    have h1mc_nn : 0 ≤ 1 - chi n y := by linarith [chi_le_one n y]
    by_cases h1 : |y| ≤ aSeq n
    · have hmem : y ∈ Icc (-aSeq n) (aSeq n) := abs_le.mp h1
      rw [Set.indicator_of_mem hmem]
      have : Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y) ≤ 1 := by
        calc Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y) ≤ 1 * 1 :=
              mul_le_mul hexp_le1 h1mc_le1 h1mc_nn zero_le_one
          _ = 1 := one_mul 1
      have hnn : 0 ≤ (bSeq n ^ 2)⁻¹ * (Real.exp (-y ^ 2 / (4 * t)) * y ^ 2) := by positivity
      linarith
    · by_cases h2 : |y| ≤ bSeq n
      · have hchi1 : chi n y = 1 := chi_eq_one n (le_of_not_ge h1) h2
        rw [hchi1, sub_self, mul_zero]
        have hnn1 : 0 ≤ (Icc (-aSeq n) (aSeq n)).indicator (fun _ => (1 : ℝ)) y :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) y
        have hnn2 : 0 ≤ (bSeq n ^ 2)⁻¹ * (Real.exp (-y ^ 2 / (4 * t)) * y ^ 2) := by positivity
        linarith
      · have hygt : bSeq n < |y| := not_le.mp h2
        have hsq_ge : 1 ≤ (bSeq n ^ 2)⁻¹ * y ^ 2 := by
          rw [inv_mul_eq_div, one_le_div (pow_pos (bSeq_pos n) 2)]
          have : bSeq n ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (bSeq_pos n).le hygt.le 2
          rwa [sq_abs] at this
        have hnn1 : 0 ≤ (Icc (-aSeq n) (aSeq n)).indicator (fun _ => (1 : ℝ)) y :=
          Set.indicator_nonneg (fun _ _ => zero_le_one) y
        have hle : Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y) ≤
            (bSeq n ^ 2)⁻¹ * (Real.exp (-y ^ 2 / (4 * t)) * y ^ 2) := by
          calc Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y)
              ≤ Real.exp (-y ^ 2 / (4 * t)) * 1 := by gcongr
            _ ≤ Real.exp (-y ^ 2 / (4 * t)) * ((bSeq n ^ 2)⁻¹ * y ^ 2) := by gcongr
            _ = (bSeq n ^ 2)⁻¹ * (Real.exp (-y ^ 2 / (4 * t)) * y ^ 2) := by ring
        linarith
  have hint_le := integral_mono hint_diff (hint_ind.add hint_markov) hpt
  simp only [Pi.add_apply] at hint_le
  rw [integral_add hint_ind hint_markov, integral_indicator measurableSet_Icc,
    setIntegral_const, smul_eq_mul, mul_one, Real.volume_real_Icc_of_le (by linarith [aSeq_pos n]),
    integral_const_mul, h_tot2] at hint_le
  have hdiff_eq : (∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y)) =
      Real.sqrt (4 * Real.pi * t) - ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * chi n y := by
    have : (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t)) * (1 - chi n y)) =
        fun y => Real.exp (-y ^ 2 / (4 * t)) - Real.exp (-y ^ 2 / (4 * t)) * chi n y := by
      ext y; ring
    rw [this, integral_sub hint_exp hint_chi, h_tot]
  rw [hdiff_eq] at hint_le
  -- Check both error terms are ≤ (1/4) * √(4πt).
  have herr1 : aSeq n - (-aSeq n) ≤ (1 / 4 : ℝ) * Real.sqrt (4 * Real.pi * t) := by
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hsqrt_ge : 2 * (L n) ^ 12 ≤ Real.sqrt (4 * Real.pi * t) := by
      rw [← sqrt_four_tSeq n]
      exact Real.sqrt_le_sqrt (by dsimp only [t]; nlinarith [tSeq_pos n])
    have hL : (4 : ℝ) ≤ L n := L_ge_four n
    have hpow : 4 * (L n) ^ 3 ≤ (L n) ^ 12 := by
      have h9 : (4 : ℝ) ≤ (L n) ^ 9 := le_trans hL (le_self_pow₀ (by linarith) (by norm_num))
      have : (L n) ^ 12 = (L n) ^ 9 * (L n) ^ 3 := by ring
      rw [this]; nlinarith [pow_pos (L_pos n) 3]
    dsimp only [aSeq]; linarith
  have herr2 : (bSeq n ^ 2)⁻¹ * (2 * t * Real.sqrt (4 * Real.pi * t)) ≤
      (1 / 4 : ℝ) * Real.sqrt (4 * Real.pi * t) := by
    have hratio : (bSeq n ^ 2)⁻¹ * (2 * t) ≤ 1 / 4 := by
      rw [inv_mul_eq_div, div_le_div_iff₀ (pow_pos (bSeq_pos n) 2) (by norm_num)]
      dsimp only [t, tSeq, bSeq]
      have hL : (4 : ℝ) ≤ L n := L_ge_four n
      have h8 : (8 : ℝ) ≤ (L n) ^ 8 := by
        have h2 : (16 : ℝ) ≤ (L n) ^ 2 := by nlinarith
        have hle : (L n) ^ 2 ≤ (L n) ^ 8 := pow_le_pow_right₀ (by linarith) (by norm_num)
        linarith
      have h32 : ((L n) ^ 16) ^ 2 = (L n) ^ 8 * (L n) ^ 24 := by ring
      rw [h32]; nlinarith [pow_pos (L_pos n) 24]
    calc (bSeq n ^ 2)⁻¹ * (2 * t * Real.sqrt (4 * Real.pi * t))
        = ((bSeq n ^ 2)⁻¹ * (2 * t)) * Real.sqrt (4 * Real.pi * t) := by ring
      _ ≤ (1 / 4 : ℝ) * Real.sqrt (4 * Real.pi * t) :=
          mul_le_mul_of_nonneg_right hratio hsqrt_pos.le
  linarith

private lemma cSeq_nonneg (n : ℕ) : 0 ≤ cSeq n := by
  dsimp only [cSeq]
  exact div_nonneg (integral_nonneg fun y => by positivity [chi_nonneg n y])
    (integral_nonneg fun y => mul_nonneg (Real.exp_pos _).le (chi_nonneg n y))

private lemma cSeq_le (n : ℕ) : cSeq n ≤ 4 * tSeq n := by
  dsimp only [cSeq]
  let t := tSeq n
  have ht : 0 < t := tSeq_pos n
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * t) := Real.sqrt_pos.mpr (by positivity)
  have hden_ge := denom_cSeq_ge n
  have hden_pos : 0 < ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * chi n y :=
    lt_of_lt_of_le (by positivity) hden_ge
  rw [div_le_iff₀ hden_pos]
  have hnum_le : (∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * (chi n y * y ^ 2)) ≤
      2 * t * Real.sqrt (4 * Real.pi * t) := by
    have hsq_int : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t)) * y ^ 2) volume :=
      integrable_exp_mul_sq ht
    have hchi_sq_int : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * t)) * (chi n y * y ^ 2)) volume := by
      refine hsq_int.mono' ((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)).mul
        ((chi_contDiff n).continuous.mul (continuous_id.pow 2))).aestronglyMeasurable
        (Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (chi_nonneg n y) (sq_nonneg y)))]
      have : chi n y * y ^ 2 ≤ y ^ 2 := mul_le_of_le_one_left (sq_nonneg y) (chi_le_one n y)
      exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
    have h_sq := integral_gaussian_sq ht
    rw [coeff_heat1D_eq ht] at h_sq
    have h_tot2 : ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * t)) * y ^ 2 = 2 * t * Real.sqrt (4 * Real.pi * t) := by
      have := congrArg (Real.sqrt (4 * Real.pi * t) * ·) h_sq
      rw [← mul_assoc, mul_inv_cancel₀ hsqrt_pos.ne', one_mul] at this
      linarith
    rw [← h_tot2]
    refine integral_mono hchi_sq_int hsq_int fun y => ?_
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg y) (chi_le_one n y))
      (Real.exp_pos _).le
  nlinarith

/-- The `n`-th shell function `gShell n y = chi n y * (y² - cSeq n)`. -/
private noncomputable def gShell (n : ℕ) (y : ℝ) : ℝ :=
  chi n y * (y ^ 2 - cSeq n)

private lemma gShell_contDiff (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (gShell n) :=
  (chi_contDiff n).mul ((contDiff_id.pow 2).sub contDiff_const)

private lemma gShell_eq_zero_of_outside (n : ℕ) {y : ℝ}
    (hy : |y| ≤ aSeq n / 2 ∨ 2 * bSeq n ≤ |y|) : gShell n y = 0 := by
  dsimp only [gShell]
  rcases hy with h | h
  · rw [chi_eq_zero_of_small n h, zero_mul]
  · rw [chi_eq_zero_of_large n h, zero_mul]

private lemma heat1D_gShell_zero (n : ℕ) : heat1D (tSeq n) (gShell n) 0 = 0 := by
  unfold heat1D gShell
  have ht : 0 < tSeq n := tSeq_pos n
  have hden_pos : 0 < ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * tSeq n)) * chi n y :=
    lt_of_lt_of_le (by positivity) (denom_cSeq_ge n)
  have hint_exp : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * tSeq n))) volume := by
    have : (fun y : ℝ => Real.exp (-y ^ 2 / (4 * tSeq n))) =
        fun y => Real.exp (-(1 / (4 * tSeq n)) * y ^ 2) := by ext y; congr 1; ring
    rw [this]; exact integrable_exp_neg_mul_sq (by positivity)
  have hint_chi : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * tSeq n)) * chi n y) volume := by
    refine hint_exp.mono' ((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)).mul
      (chi_contDiff n).continuous).aestronglyMeasurable (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (chi_nonneg n y))]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (chi_le_one n y)
  have hint_sq : Integrable (fun y : ℝ => Real.exp (-y ^ 2 / (4 * tSeq n)) * (chi n y * y ^ 2)) volume := by
    refine (integrable_exp_mul_sq ht).mono' ((Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const _)).mul
      ((chi_contDiff n).continuous.mul (continuous_id.pow 2))).aestronglyMeasurable
      (Eventually.of_forall fun y => ?_)
    rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le (mul_nonneg (chi_nonneg n y) (sq_nonneg y)))]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (sq_nonneg y) (chi_le_one n y))
      (Real.exp_pos _).le
  have heq : (fun y : ℝ => Real.exp (-(0 - y) ^ 2 / (4 * tSeq n)) * (chi n y * (y ^ 2 - cSeq n))) =
      fun y => Real.exp (-y ^ 2 / (4 * tSeq n)) * (chi n y * y ^ 2) -
        cSeq n * (Real.exp (-y ^ 2 / (4 * tSeq n)) * chi n y) := by
    ext y; simp; ring
  rw [heq, integral_sub hint_sq (hint_chi.const_mul (cSeq n)), integral_const_mul]
  have hcancel : cSeq n * (∫ y : ℝ, Real.exp (-y ^ 2 / (4 * tSeq n)) * chi n y) =
      ∫ y : ℝ, Real.exp (-y ^ 2 / (4 * tSeq n)) * (chi n y * y ^ 2) := by
    dsimp only [cSeq]; exact div_mul_cancel₀ _ hden_pos.ne'
  rw [hcancel, sub_self, mul_zero]

/-- The 1D counterexample function `fEx y = ∑' n, gShell n y`. -/
private noncomputable def fEx (y : ℝ) : ℝ := ∑' n : ℕ, gShell n y

private lemma bSeq_lt_aSeq_of_lt {m n : ℕ} (hmn : m < n) : 2 * bSeq m + 4 < aSeq n / 2 := by
  have hstep : 2 * bSeq m + 4 < aSeq (m + 1) / 2 := shell_sep m
  have hmono : aSeq (m + 1) ≤ aSeq n := by
    dsimp only [aSeq]
    exact pow_le_pow_left₀ (L_pos _).le (L_strictMono.monotone hmn) 3
  linarith

/-- On any unit interval `(y₀ - 1, y₀ + 1)`, at most one shell `gShell n` can be nonzero. -/
private lemma fEx_eventuallyEq_loc (y₀ : ℝ) :
    (∃ n : ℕ, fEx =ᶠ[𝓝 y₀] gShell n) ∨ (fEx =ᶠ[𝓝 y₀] fun _ => (0 : ℝ)) := by
  by_cases hex : ∃ n : ℕ, aSeq n / 2 - 1 ≤ |y₀| ∧ |y₀| ≤ 2 * bSeq n + 1
  · obtain ⟨n, hlo, hhi⟩ := hex
    refine Or.inl ⟨n, Filter.mem_of_superset (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy => ?_⟩
    have hdy : |y - y₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hy_lo : aSeq n / 2 - 2 < |y| := by
      have := abs_sub_abs_le_abs_sub y₀ y
      linarith [abs_sub_comm y y₀]
    have hy_hi : |y| < 2 * bSeq n + 2 := by
      have := abs_sub_abs_le_abs_sub y y₀; linarith
    show fEx y = gShell n y
    dsimp only [fEx]
    rw [tsum_eq_single n]
    intro m hmn
    apply gShell_eq_zero_of_outside m
    rcases lt_or_gt_of_ne hmn with hlt | hgt
    · right; linarith [bSeq_lt_aSeq_of_lt hlt]
    · left; linarith [bSeq_lt_aSeq_of_lt hgt]
  · refine Or.inr (Filter.mem_of_superset (Metric.ball_mem_nhds y₀ zero_lt_one) fun y hy => ?_)
    have hdy : |y - y₀| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    show fEx y = 0
    dsimp only [fEx]
    have hzero : ∀ m : ℕ, gShell m y = 0 := fun m => gShell_eq_zero_of_outside m <| by
      have hnot : ¬ (aSeq m / 2 - 1 ≤ |y₀| ∧ |y₀| ≤ 2 * bSeq m + 1) := fun h => hex ⟨m, h⟩
      rcases not_and_or.mp hnot with h1 | h2
      · left
        have := abs_sub_abs_le_abs_sub y y₀
        linarith [not_le.mp h1]
      · right
        have := abs_sub_abs_le_abs_sub y₀ y
        linarith [not_le.mp h2, abs_sub_comm y y₀]
    simp only [hzero, tsum_zero]

private lemma fEx_contDiff : ContDiff ℝ (⊤ : ℕ∞) fEx := by
  rw [contDiff_iff_contDiffAt]
  intro y₀
  rcases fEx_eventuallyEq_loc y₀ with ⟨n, hev⟩ | hev
  · exact (gShell_contDiff n).contDiffAt.congr_of_eventuallyEq hev
  · exact contDiffAt_const.congr_of_eventuallyEq hev

private lemma fEx_eq_gShell_on_shell (n : ℕ) {y : ℝ} (hlo : aSeq n / 2 ≤ |y|) (hhi : |y| ≤ 2 * bSeq n) :
    fEx y = gShell n y := by
  dsimp only [fEx]
  rw [tsum_eq_single n]
  intro m hmn
  apply gShell_eq_zero_of_outside m
  rcases lt_or_gt_of_ne hmn with hlt | hgt
  · right; linarith [bSeq_lt_aSeq_of_lt hlt]
  · left; linarith [bSeq_lt_aSeq_of_lt hgt]

private lemma fEx_eq_quad_on_annulus (n : ℕ) {y : ℝ} (hlo : aSeq n ≤ |y|) (hhi : |y| ≤ bSeq n) :
    fEx y = y ^ 2 - cSeq n := by
  have h1 : aSeq n / 2 ≤ |y| := by linarith [aSeq_pos n]
  have h2 : |y| ≤ 2 * bSeq n := by linarith [bSeq_pos n]
  rw [fEx_eq_gShell_on_shell n h1 h2, gShell, chi_eq_one n hlo hhi, one_mul]

/-- Explicit pointwise degree-8 growth bound `|fEx y| ≤ 1025 * (1 + |y|)^8`. -/
private lemma fEx_abs_bound (y : ℝ) : |fEx y| ≤ 1025 * (1 + |y|) ^ 8 := by
  by_cases hex : ∃ n : ℕ, aSeq n / 2 ≤ |y| ∧ |y| ≤ 2 * bSeq n
  · obtain ⟨n, hlo, hhi⟩ := hex
    rw [fEx_eq_gShell_on_shell n hlo hhi, gShell, abs_mul, abs_of_nonneg (chi_nonneg n y)]
    have ht_le : tSeq n ≤ 256 * |y| ^ 8 := by
      have h2y : aSeq n ≤ 2 * |y| := by linarith
      have hpow : (aSeq n) ^ 8 ≤ (2 * |y|) ^ 8 := pow_le_pow_left₀ (aSeq_pos n).le h2y 8
      have ht_eq : tSeq n = (aSeq n) ^ 8 := by dsimp only [tSeq, aSeq]; ring
      rw [ht_eq]
      calc (aSeq n) ^ 8 ≤ (2 * |y|) ^ 8 := hpow
        _ = 256 * |y| ^ 8 := by ring
    have hc_le : |cSeq n| ≤ 1024 * |y| ^ 8 := by
      rw [abs_of_nonneg (cSeq_nonneg n)]; linarith [cSeq_le n]
    have hy2_le : y ^ 2 ≤ (1 + |y|) ^ 8 := by
      rw [← sq_abs y]
      have h1 : |y| ^ 2 ≤ (1 + |y|) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) (by linarith) 2
      have h2 : (1 + |y|) ^ 2 ≤ (1 + |y|) ^ 8 := pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by norm_num)
      exact h1.trans h2
    have hy8_le : |y| ^ 8 ≤ (1 + |y|) ^ 8 := pow_le_pow_left₀ (abs_nonneg y) (by linarith) 8
    calc chi n y * |y ^ 2 - cSeq n|
        ≤ 1 * (|y ^ 2| + |cSeq n|) :=
          mul_le_mul (chi_le_one n y) (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ = y ^ 2 + |cSeq n| := by rw [one_mul, abs_of_nonneg (sq_nonneg y)]
      _ ≤ (1 + |y|) ^ 8 + 1024 * (1 + |y|) ^ 8 := by linarith
      _ = 1025 * (1 + |y|) ^ 8 := by ring
  · have hf0 : fEx y = 0 := by
      dsimp only [fEx]
      have hzero : ∀ m : ℕ, gShell m y = 0 := fun m => gShell_eq_zero_of_outside m <| by
        have hnot : ¬ (aSeq m / 2 ≤ |y| ∧ |y| ≤ 2 * bSeq m) := fun h => hex ⟨m, h⟩
        rcases not_and_or.mp hnot with h1 | h2
        · exact Or.inl (le_of_not_ge h1)
        · exact Or.inr (le_of_not_ge h2)
      simp only [hzero, tsum_zero]
    rw [hf0, abs_zero]; positivity

/-- Polynomial growth of every `k`-th derivative of `fEx`: `|iteratedDeriv k fEx y| ≤ M_k * (1 + |y|)^8`. -/
private lemma fEx_iteratedDeriv_bound (k : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ y : ℝ, |iteratedDeriv k fEx y| ≤ M * (1 + |y|) ^ 8 := by
  choose D hD hDb using chi_iteratedDeriv_bound
  -- On support of gShell n, |iteratedDeriv j (y^2 - cSeq n) y| ≤ 1025 * (1 + |y|)^8 for all j!
  let M : ℝ := ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * D j * 1025
  refine ⟨M, Finset.sum_nonneg fun j _ => by positivity [hD j], fun y => ?_⟩
  rcases fEx_eventuallyEq_loc y with ⟨n, hev⟩ | hev
  · rw [hev.iteratedDeriv_eq]
    by_cases hsupp : aSeq n / 2 ≤ |y| ∧ |y| ≤ 2 * bSeq n
    · obtain ⟨hlo, hhi⟩ := hsupp
      have ht_le : tSeq n ≤ 256 * |y| ^ 8 := by
        have h2y : aSeq n ≤ 2 * |y| := by linarith
        have hpow : (aSeq n) ^ 8 ≤ (2 * |y|) ^ 8 := pow_le_pow_left₀ (aSeq_pos n).le h2y 8
        have ht_eq : tSeq n = (aSeq n) ^ 8 := by dsimp only [tSeq, aSeq]; ring
        rw [ht_eq]; calc (aSeq n) ^ 8 ≤ (2 * |y|) ^ 8 := hpow
          _ = 256 * |y| ^ 8 := by ring
      have hq_bound : ∀ j : ℕ, |iteratedDeriv j (fun u : ℝ => u ^ 2 - cSeq n) y| ≤
          1025 * (1 + |y|) ^ 8 := by
        intro j
        have h1ge : (1 : ℝ) ≤ (1 + |y|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg y])
        have hy_le : |y| ≤ (1 + |y|) ^ 8 :=
          (by linarith : |y| ≤ 1 + |y|).trans (le_self_pow₀ (by linarith [abs_nonneg y]) (by norm_num))
        have hy2_le : y ^ 2 ≤ (1 + |y|) ^ 8 := by
          rw [← sq_abs y]
          exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) 2).trans
            (pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by norm_num))
        have hy8_le : |y| ^ 8 ≤ (1 + |y|) ^ 8 := pow_le_pow_left₀ (abs_nonneg y) (by linarith) 8
        match j with
        | 0 =>
          simp only [iteratedDeriv_zero]
          have hc : |cSeq n| ≤ 1024 * |y| ^ 8 := by
            rw [abs_of_nonneg (cSeq_nonneg n)]; linarith [cSeq_le n]
          calc |y ^ 2 - cSeq n| ≤ |y ^ 2| + |cSeq n| := abs_sub _ _
            _ = y ^ 2 + |cSeq n| := by rw [abs_of_nonneg (sq_nonneg y)]
            _ ≤ 1025 * (1 + |y|) ^ 8 := by linarith
        | 1 =>
          rw [iteratedDeriv_one]
          have hd : deriv (fun u : ℝ => u ^ 2 - cSeq n) y = 2 * y := by simp
          rw [hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        | 2 =>
          rw [iteratedDeriv_succ, iteratedDeriv_one]
          have hfun : deriv (fun u : ℝ => u ^ 2 - cSeq n) = fun u => 2 * u := by ext u; simp
          rw [hfun]
          have hd2 : deriv (fun u : ℝ => 2 * u) y = 2 := by simp
          rw [hd2, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        | m + 3 =>
          rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
          have hfun1 : deriv (fun u : ℝ => u ^ 2 - cSeq n) = fun u => 2 * u := by ext u; simp
          have hfun2 : deriv (fun u : ℝ => 2 * u) = fun _ => (2 : ℝ) := by ext u; simp
          have hfun3 : deriv (fun _ : ℝ => (2 : ℝ)) = fun _ => (0 : ℝ) := by
            ext u; exact deriv_const u (2 : ℝ)
          rw [hfun1, hfun2, hfun3, iteratedDeriv_const]
          simp
          positivity
      have hcd1 : ContDiffAt ℝ k (chi n) y :=
        ((chi_contDiff n).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt
      have hcd2 : ContDiffAt ℝ k (fun u : ℝ => u ^ 2 - cSeq n) y :=
        ((contDiff_id.pow 2).sub contDiff_const).contDiffAt
      have hg_mul : gShell n = (chi n) * (fun u : ℝ => u ^ 2 - cSeq n) := rfl
      rw [hg_mul, iteratedDeriv_mul hcd1 hcd2]
      calc |∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) *
              iteratedDeriv j (chi n) y *
              iteratedDeriv (k - j) (fun u : ℝ => u ^ 2 - cSeq n) y|
          ≤ ∑ j ∈ Finset.range (k + 1), |(k.choose j : ℝ) *
              iteratedDeriv j (chi n) y *
              iteratedDeriv (k - j) (fun u : ℝ => u ^ 2 - cSeq n) y| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * D j * (1025 * (1 + |y|) ^ 8) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have h1 := hDb j n y
            have h2 := hq_bound (k - j)
            have h12 : |iteratedDeriv j (chi n) y| *
                |iteratedDeriv (k - j) (fun u : ℝ => u ^ 2 - cSeq n) y| ≤
                D j * (1025 * (1 + |y|) ^ 8) :=
              mul_le_mul h1 h2 (abs_nonneg _) (hD j).le
            calc (k.choose j : ℝ) * |iteratedDeriv j (chi n) y| *
                  |iteratedDeriv (k - j) (fun u : ℝ => u ^ 2 - cSeq n) y|
                = (k.choose j : ℝ) * (|iteratedDeriv j (chi n) y| *
                    |iteratedDeriv (k - j) (fun u : ℝ => u ^ 2 - cSeq n) y|) := by ring
              _ ≤ (k.choose j : ℝ) * (D j * (1025 * (1 + |y|) ^ 8)) :=
                  mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg _)
              _ = (k.choose j : ℝ) * D j * (1025 * (1 + |y|) ^ 8) := by ring
        _ = M * (1 + |y|) ^ 8 := by
            dsimp only [M]; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
    · -- Outside `[aSeq n / 2, 2 * bSeq n]`, `gShell n` vanishes on a neighborhood of `y`!
      have hzero : iteratedDeriv k (gShell n) y = 0 := by
        rcases not_and_or.mp hsupp with hlt | hgt
        · have hlt' : |y| < aSeq n / 2 := not_le.mp hlt
          have hev0 : gShell n =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            refine Filter.mem_of_superset (Metric.ball_mem_nhds y (sub_pos.mpr hlt')) fun z hz => ?_
            have hdz : |z - y| < aSeq n / 2 - |y| := by simpa [Metric.mem_ball, Real.dist_eq] using hz
            exact gShell_eq_zero_of_outside n (Or.inl (by linarith [abs_sub_abs_le_abs_sub z y]))
          rw [hev0.iteratedDeriv_eq, iteratedDeriv_const]
          simp
        · have hgt' : 2 * bSeq n < |y| := not_le.mp hgt
          have hev0 : gShell n =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
            refine Filter.mem_of_superset (Metric.ball_mem_nhds y (sub_pos.mpr hgt')) fun z hz => ?_
            have hdz : |z - y| < |y| - 2 * bSeq n := by simpa [Metric.mem_ball, Real.dist_eq] using hz
            exact gShell_eq_zero_of_outside n
              (Or.inr (by linarith [abs_sub_abs_le_abs_sub y z, abs_sub_comm z y]))
          rw [hev0.iteratedDeriv_eq, iteratedDeriv_const]
          simp
      rw [hzero, abs_zero]
      exact mul_nonneg (Finset.sum_nonneg fun j _ => by positivity [hD j]) (by positivity)
  · rw [hev.iteratedDeriv_eq]
    have h0 : iteratedDeriv k (fun _ : ℝ => (0 : ℝ)) y = 0 := by
      rw [iteratedDeriv_const]; simp
    rw [h0, abs_zero]
    exact mul_nonneg (Finset.sum_nonneg fun j _ => by positivity [hD j]) (by positivity)

/-! ### Section 4: Uniform `C_p^∞` convergence `heat1D (tSeq n) fEx → (· ^ 2)` -/

/-- Tail integral `∫_{|y| ≥ R} |y|^{-40} dy = (2/39) * R^{-39}` for `R > 0`. -/
private lemma integral_tail_inv_pow40 {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun y : ℝ => (|y| ^ 40)⁻¹) {y : ℝ | R ≤ |y|} volume ∧
    (∫ y in {y : ℝ | R ≤ |y|}, (|y| ^ 40)⁻¹) ≤ R⁻¹ ^ 39 := by
  have hIoi : IntegrableOn (fun y : ℝ => y ^ (-40 : ℝ)) (Ioi R) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hR
  have hIoi_val : ∫ y in Ioi R, y ^ (-40 : ℝ) = -R ^ (-39 : ℝ) / (-39 : ℝ) := by
    have := integral_Ioi_rpow_of_lt (a := (-40 : ℝ)) (by norm_num) hR
    convert this using 2 <;> norm_num
  have hpos_int : IntegrableOn (fun y : ℝ => (|y| ^ 40)⁻¹) (Ici R) volume := by
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine hIoi.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only
    have hypos : 0 < y := lt_trans hR hy
    rw [abs_of_pos hypos, Real.rpow_neg hypos.le, show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
  have hneg_int : IntegrableOn (fun y : ℝ => (|y| ^ 40)⁻¹) (Iic (-R)) volume := by
    have hcomp := hpos_int.comp_neg
    have hpre : -Ici R = Iic (-R) := by
      ext y; simp [mem_Iic]
    rw [hpre] at hcomp
    refine hcomp.congr_fun (fun y _ => by simp [abs_neg]) measurableSet_Iic
  have hset : {y : ℝ | R ≤ |y|} = Ici R ∪ Iic (-R) := by
    ext y; simp only [mem_ofPred_eq, mem_union, mem_Ici, mem_Iic, le_abs]
    constructor
    · rintro (h | h); exact Or.inl h; exact Or.inr (by linarith)
    · rintro (h | h); exact Or.inl h; exact Or.inr (by linarith)
  rw [hset]
  refine ⟨hpos_int.union hneg_int, ?_⟩
  have hpos_eq : ∫ y in Ici R, (|y| ^ 40)⁻¹ = R⁻¹ ^ 39 / 39 := by
    rw [integral_Ici_eq_integral_Ioi]
    have hcongr : ∫ y in Ioi R, (|y| ^ 40)⁻¹ = ∫ y in Ioi R, y ^ (-40 : ℝ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      have hypos : 0 < y := lt_trans hR hy
      rw [abs_of_pos hypos, Real.rpow_neg hypos.le, show (40 : ℝ) = ((40 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]
    rw [hcongr, hIoi_val, Real.rpow_neg hR.le, show (39 : ℝ) = ((39 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, inv_pow]
    ring
  have hneg_eq : ∫ y in Iic (-R), (|y| ^ 40)⁻¹ = R⁻¹ ^ 39 / 39 := by
    have h1 : ∫ y in Iic (-R), (|y| ^ 40)⁻¹ = ∫ y in Ioi R, (|y| ^ 40)⁻¹ := by
      have := integral_comp_neg_Iic (f := fun y : ℝ => (|y| ^ 40)⁻¹) (c := -R)
      simpa [neg_neg, abs_neg] using this
    rw [h1, ← integral_Ici_eq_integral_Ioi, hpos_eq]
  have hdisj : Disjoint (Ici R) (Iic (-R)) := Set.disjoint_left.mpr fun y h1 h2 => by
    simp only [mem_Ici, mem_Iic] at h1 h2; linarith
  rw [setIntegral_union hdisj measurableSet_Iic hpos_int hneg_int, hpos_eq, hneg_eq]
  have hnn : 0 ≤ R⁻¹ ^ 39 := by positivity
  linarith

/-- For large `|x| ≥ bSeq n / 2`, `|iteratedDeriv k (heat1D (tSeq n) fEx - (·^2)) x|`
is bounded by `C_k * (1 + |x|)^8`, hence `O(L_n^{-32}) * (1 + |x|)^{10}`. -/
private lemma large_x_decay (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, bSeq n / 2 ≤ |x| →
      |iteratedDeriv k (fun u => heat1D (tSeq n) fEx u - u ^ 2) x| ≤
        (C / (L n) ^ 32) * (1 + |x|) ^ 10 := by
  let I8 : ℝ := ∫ v : ℝ, |psi k v| * (1 + |v|) ^ 8
  have hI8_int : Integrable (fun v : ℝ => |psi k v| * (1 + |v|) ^ 8) volume :=
    integrable_psi_mul_pow k 8
  have hI8_nn : 0 ≤ I8 := integral_nonneg fun v => by positivity
  refine ⟨4 * (1025 * 256 * 256 * (I8 + 1) + 2), by positivity, fun n x hx => ?_⟩
  have ht := tSeq_pos n
  have hs_pos : 0 < Real.sqrt (4 * tSeq n) := Real.sqrt_pos.mpr (by positivity)
  have hcd1 : ContDiffAt ℝ k (heat1D (tSeq n) fEx) x :=
    ((contDiff_heat1D ht fEx_contDiff.continuous (by norm_num) fEx_abs_bound).of_le
      (WithTop.coe_le_coe.mpr le_top)).contDiffAt
  have hcd2 : ContDiffAt ℝ k (fun u : ℝ => u ^ 2) x := (contDiff_id.pow 2).contDiffAt
  have hsub_d : iteratedDeriv k (fun u => heat1D (tSeq n) fEx u - u ^ 2) x =
      iteratedDeriv k (heat1D (tSeq n) fEx) x - iteratedDeriv k (fun u : ℝ => u ^ 2) x :=
    iteratedDeriv_sub hcd1 hcd2
  rw [hsub_d]
  -- Bound |iteratedDeriv k (u^2) x| ≤ 2 * (1 + |x|)^8.
  have hq_le : |iteratedDeriv k (fun u : ℝ => u ^ 2) x| ≤ 2 * (1 + |x|) ^ 8 := by
    have h1 : (1 : ℝ) ≤ (1 + |x|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg x])
    have hx1 : |x| ≤ (1 + |x|) ^ 8 :=
      (by linarith : |x| ≤ 1 + |x|).trans (le_self_pow₀ (by linarith [abs_nonneg x]) (by norm_num))
    have hx2 : x ^ 2 ≤ (1 + |x|) ^ 8 := by
      rw [← sq_abs x]
      exact (pow_le_pow_left₀ (abs_nonneg x) (by linarith) 2).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num))
    match k with
    | 0 => simp; linarith
    | 1 =>
      rw [iteratedDeriv_one]
      have : deriv (fun u : ℝ => u ^ 2) x = 2 * x := by simp
      rw [this, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    | 2 =>
      rw [iteratedDeriv_succ, iteratedDeriv_one]
      have h1' : deriv (fun u : ℝ => u ^ 2) = fun u => 2 * u := by ext u; simp
      have h2' : deriv (fun u : ℝ => 2 * u) x = 2 := by simp
      rw [h1', h2', abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
    | m + 3 =>
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ']
      have h1' : deriv (fun u : ℝ => u ^ 2) = fun u => 2 * u := by ext u; simp
      have h2' : deriv (fun u : ℝ => 2 * u) = fun _ => (2 : ℝ) := by ext u; simp
      have h3' : deriv (fun _ : ℝ => (2 : ℝ)) = fun _ => (0 : ℝ) := by
        ext u; exact deriv_const u (2 : ℝ)
      rw [h1', h2', h3', iteratedDeriv_const]; simp; positivity
  -- Bound |iteratedDeriv k (heat1D (tSeq n) fEx) x| by changing variables y = x - √(4 tSeq n) * v.
  have hheat_le : |iteratedDeriv k (heat1D (tSeq n) fEx) x| ≤
      1025 * 256 * 256 * (I8 + 1) * (1 + |x|) ^ 8 := by
    rw [contDiff_and_iteratedDeriv_heat1D k ht fEx_contDiff.continuous (by norm_num) fEx_abs_bound x]
    let s := Real.sqrt (4 * tSeq n)
    have hs_ge1 : 1 ≤ s := by
      dsimp only [s]; rw [sqrt_four_tSeq n]
      have : (1 : ℝ) ≤ (L n) ^ 12 := one_le_pow₀ (by linarith [L_ge_four n])
      linarith
    have hcoeff_le : |(4 * Real.pi * tSeq n) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ k| ≤ s⁻¹ := by
      rw [abs_of_pos (by positivity), coeff_heat1D_eq ht]
      have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
      have hsq : s ≤ Real.sqrt (4 * Real.pi * tSeq n) :=
        Real.sqrt_le_sqrt (by nlinarith [tSeq_pos n])
      have hinv1 : (Real.sqrt (4 * Real.pi * tSeq n))⁻¹ ≤ s⁻¹ :=
        inv_anti₀ hs_pos hsq
      have hinv2 : s⁻¹ ^ k ≤ 1 := pow_le_one₀ (inv_nonneg.mpr hs_pos.le) (inv_le_one_of_one_le₀ hs_ge1)
      calc (Real.sqrt (4 * Real.pi * tSeq n))⁻¹ * s⁻¹ ^ k ≤ s⁻¹ * 1 :=
            mul_le_mul hinv1 hinv2 (by positivity) (inv_nonneg.mpr hs_pos.le)
        _ = s⁻¹ := mul_one _
    -- Change variable y = x - s * v: ∫ y, psi k ((x - y) / s) * fEx y = s * ∫ v, psi k v * fEx (x - s * v).
    have hchg : ∫ y : ℝ, psi k ((x - y) / s) * fEx y =
        s * ∫ v : ℝ, psi k v * fEx (x - s * v) := by
      have h1 : ∫ y : ℝ, psi k ((x - y) / s) * fEx y =
          ∫ z : ℝ, psi k (z / s) * fEx (x - z) := by
        simpa [sub_sub_cancel] using
          integral_sub_left_eq_self (fun z => psi k (z / s) * fEx (x - z)) volume x
      rw [h1]
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have h2 := Measure.integral_comp_smul_of_nonneg (μ := volume)
        (fun z => psi k (z / s) * fEx (x - z)) s (hR := hs_pos.le)
      simp only [Module.finrank_self, pow_one, smul_eq_mul] at h2
      simp_rw [mul_div_cancel_left₀ _ hs_ne] at h2
      have h3 := congrArg (s * ·) h2
      rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul] at h3
      exact h3.symm
    -- For |x| ≥ bSeq n / 2 = L_n^{16} / 2, we have s = 2 * L_n^{12} ≤ 4 * (1 + |x|).
    have hs_le_x : s ≤ 4 * (1 + |x|) := by
      dsimp only [s]; rw [sqrt_four_tSeq n]
      have hL := L_ge_four n
      have h12_16 : (L n) ^ 12 ≤ (L n) ^ 16 := pow_le_pow_right₀ (by linarith) (by norm_num)
      dsimp only [bSeq] at hx
      linarith [abs_nonneg x]
    have hint_v : Integrable (fun v : ℝ => |psi k v * fEx (x - s * v)|) volume := by
      refine (hI8_int.const_mul (1025 * 256 * 256 * (1 + |x|) ^ 8)).mono'
        (((psi_contDiff k).continuous.mul
          (fEx_contDiff.continuous.comp (continuous_const.sub (continuous_const.mul continuous_id)))).abs).aestronglyMeasurable
        (Eventually.of_forall fun v => ?_)
      rw [Real.norm_of_nonneg (abs_nonneg _), abs_mul]
      have hfv := fEx_abs_bound (x - s * v)
      have htri : 1 + |x - s * v| ≤ 4 * (1 + |x|) * (1 + |v|) := by
        have h1 : |x - s * v| ≤ |x| + s * |v| := by
          calc |x - s * v| ≤ |x| + |s * v| := abs_sub _ _
            _ = |x| + s * |v| := by rw [abs_mul, abs_of_pos hs_pos]
        nlinarith [abs_nonneg x, abs_nonneg v]
      have hpow : (1 + |x - s * v|) ^ 8 ≤ (4 * (1 + |x|)) ^ 8 * (1 + |v|) ^ 8 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri 8
      have h48 : (4 * (1 + |x|)) ^ 8 = 256 * 256 * (1 + |x|) ^ 8 := by ring
      calc |psi k v| * |fEx (x - s * v)|
          ≤ |psi k v| * (1025 * (1 + |x - s * v|) ^ 8) := by gcongr
        _ ≤ |psi k v| * (1025 * (256 * 256 * (1 + |x|) ^ 8 * (1 + |v|) ^ 8)) := by
            rw [← h48]; gcongr
        _ = 1025 * 256 * 256 * (1 + |x|) ^ 8 * (|psi k v| * (1 + |v|) ^ 8) := by ring
    have hint_bound : |∫ v : ℝ, psi k v * fEx (x - s * v)| ≤
        1025 * 256 * 256 * (1 + |x|) ^ 8 * I8 := by
      calc |∫ v : ℝ, psi k v * fEx (x - s * v)|
          ≤ ∫ v : ℝ, |psi k v * fEx (x - s * v)| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun v : ℝ => psi k v * fEx (x - s * v))
        _ ≤ ∫ v : ℝ, (1025 * 256 * 256 * (1 + |x|) ^ 8) * (|psi k v| * (1 + |v|) ^ 8) := by
            refine integral_mono hint_v (hI8_int.const_mul _) fun v => ?_
            rw [abs_mul]
            have hfv := fEx_abs_bound (x - s * v)
            have htri : 1 + |x - s * v| ≤ 4 * (1 + |x|) * (1 + |v|) := by
              have h1 : |x - s * v| ≤ |x| + s * |v| := by
                calc |x - s * v| ≤ |x| + |s * v| := abs_sub _ _
                  _ = |x| + s * |v| := by rw [abs_mul, abs_of_pos hs_pos]
              nlinarith [abs_nonneg x, abs_nonneg v]
            have hpow : (1 + |x - s * v|) ^ 8 ≤ (4 * (1 + |x|)) ^ 8 * (1 + |v|) ^ 8 := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) htri 8
            have h48 : (4 * (1 + |x|)) ^ 8 = 256 * 256 * (1 + |x|) ^ 8 := by ring
            calc |psi k v| * |fEx (x - s * v)|
                ≤ |psi k v| * (1025 * (1 + |x - s * v|) ^ 8) := by gcongr
              _ ≤ |psi k v| * (1025 * (256 * 256 * (1 + |x|) ^ 8 * (1 + |v|) ^ 8)) := by
                  rw [← h48]; gcongr
              _ = 1025 * 256 * 256 * (1 + |x|) ^ 8 * (|psi k v| * (1 + |v|) ^ 8) := by ring
        _ = 1025 * 256 * 256 * (1 + |x|) ^ 8 * I8 := integral_const_mul _ _
    rw [hchg, abs_mul, abs_mul s, abs_of_pos hs_pos]
    calc |(4 * Real.pi * tSeq n) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ k| *
          (s * |∫ v : ℝ, psi k v * fEx (x - s * v)|)
        ≤ s⁻¹ * (s * (1025 * 256 * 256 * (1 + |x|) ^ 8 * I8)) := by gcongr
      _ = 1025 * 256 * 256 * I8 * (1 + |x|) ^ 8 := by
          rw [← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]; ring
      _ ≤ 1025 * 256 * 256 * (I8 + 1) * (1 + |x|) ^ 8 := by
          have : (0 : ℝ) ≤ (1 + |x|) ^ 8 := by positivity
          nlinarith
  have hsum_le : |iteratedDeriv k (heat1D (tSeq n) fEx) x - iteratedDeriv k (fun u : ℝ => u ^ 2) x| ≤
      (1025 * 256 * 256 * (I8 + 1) + 2) * (1 + |x|) ^ 8 := by
    calc |iteratedDeriv k (heat1D (tSeq n) fEx) x - iteratedDeriv k (fun u : ℝ => u ^ 2) x|
        ≤ |iteratedDeriv k (heat1D (tSeq n) fEx) x| + |iteratedDeriv k (fun u : ℝ => u ^ 2) x| :=
          abs_sub _ _
      _ ≤ 1025 * 256 * 256 * (I8 + 1) * (1 + |x|) ^ 8 + 2 * (1 + |x|) ^ 8 :=
          add_le_add hheat_le hq_le
      _ = (1025 * 256 * 256 * (I8 + 1) + 2) * (1 + |x|) ^ 8 := by ring
  -- Since (L n)^16 / 2 ≤ |x| ≤ 1 + |x|, we have (L n)^32 / 4 ≤ (1 + |x|)^2!
  have hsq_ge : (L n) ^ 32 / 4 ≤ (1 + |x|) ^ 2 := by
    have h1 : (L n) ^ 16 / 2 ≤ 1 + |x| := by dsimp only [bSeq] at hx; linarith
    have h2 : ((L n) ^ 16 / 2) ^ 2 ≤ (1 + |x|) ^ 2 := pow_le_pow_left₀ (by positivity) h1 2
    have h3 : ((L n) ^ 16 / 2) ^ 2 = (L n) ^ 32 / 4 := by ring
    rwa [h3] at h2
  have hdiv : (1 + |x|) ^ 8 ≤ (4 / (L n) ^ 32) * (1 + |x|) ^ 10 := by
    have hposL : 0 < (L n) ^ 32 := pow_pos (L_pos n) 32
    have h10 : (1 + |x|) ^ 10 = (1 + |x|) ^ 8 * (1 + |x|) ^ 2 := by ring
    rw [h10]
    have hmul : 1 ≤ (4 / (L n) ^ 32) * (1 + |x|) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hsq_ge (show (0 : ℝ) ≤ 4 / (L n) ^ 32 by positivity)
      have hc : 4 / (L n) ^ 32 * ((L n) ^ 32 / 4) = 1 := by field_simp [(L_pos n).ne']
      linarith
    calc (1 + |x|) ^ 8 = (1 + |x|) ^ 8 * 1 := (mul_one _).symm
      _ ≤ (1 + |x|) ^ 8 * ((4 / (L n) ^ 32) * (1 + |x|) ^ 2) := by gcongr
      _ = 4 / (L n) ^ 32 * ((1 + |x|) ^ 8 * (1 + |x|) ^ 2) := by ring
  calc |iteratedDeriv k (heat1D (tSeq n) fEx) x - iteratedDeriv k (fun u : ℝ => u ^ 2) x|
      ≤ (1025 * 256 * 256 * (I8 + 1) + 2) * (1 + |x|) ^ 8 := hsum_le
    _ ≤ (1025 * 256 * 256 * (I8 + 1) + 2) * ((4 / (L n) ^ 32) * (1 + |x|) ^ 10) := by gcongr
    _ = 4 * (1025 * 256 * 256 * (I8 + 1) + 2) / (L n) ^ 32 * (1 + |x|) ^ 10 := by ring

/-- For `k ≥ 1` and `|x| ≤ bSeq n / 2`, `|iteratedDeriv k (heat1D (tSeq n) fEx - (·^2)) x|`
decays like `C_k / L_n^6 * (1 + |x|)`. -/
private lemma small_x_decay_succ (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ, |x| ≤ bSeq n / 2 →
      |iteratedDeriv (k + 1) (fun u => heat1D (tSeq n) fEx u - u ^ 2) x| ≤
        (C / (L n) ^ 6) * (1 + |x|) := by
  obtain ⟨B₀, hB₀, hdec0⟩ := psi_decay (k + 1) 0
  obtain ⟨B48, hB48, hinv48⟩ := psi_inv_pow_bound (k + 1) 24
  let C : ℝ := 20000 * (B₀ + 1) + 20000 * (4 : ℝ) ^ 48 * (B48 + 1)
  refine ⟨C, by positivity, fun n x hx => ?_⟩
  let t := tSeq n
  let s := Real.sqrt (4 * t)
  have ht : 0 < t := tSeq_pos n
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_eq : s = 2 * (L n) ^ 12 := sqrt_four_tSeq n
  -- Rewrite heat1D t fEx u - u^2 = heat1D t (fun y => fEx y - (y^2 - 2*t)) u.
  let q_fn : ℝ → ℝ := fun y => y ^ 2 - 2 * t
  have hq_bound : ∀ y : ℝ, |q_fn y| ≤ (1 + 2 * t) * (1 + |y|) ^ 8 := fun y => by
    have h1 : (1 : ℝ) ≤ (1 + |y|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg y])
    have hy2 : y ^ 2 ≤ (1 + |y|) ^ 8 := by
      rw [← sq_abs y]
      exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) 2).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by norm_num))
    dsimp only [q_fn]
    calc |y ^ 2 - 2 * t| ≤ |y ^ 2| + |2 * t| := abs_sub _ _
      _ = y ^ 2 + 2 * t := by rw [abs_of_nonneg (sq_nonneg y), abs_of_pos (by positivity)]
      _ ≤ (1 + |y|) ^ 8 + 2 * t * (1 + |y|) ^ 8 := by nlinarith
      _ = (1 + 2 * t) * (1 + |y|) ^ 8 := by ring
  let diff_fn : ℝ → ℝ := fun y => fEx y - q_fn y
  have hdiff_cont : Continuous diff_fn :=
    fEx_contDiff.continuous.sub ((continuous_id.pow 2).sub continuous_const)
  have hdiff_bound : ∀ y : ℝ, |diff_fn y| ≤ (1026 + 2 * t) * (1 + |y|) ^ 8 := fun y => by
    calc |fEx y - q_fn y| ≤ |fEx y| + |q_fn y| := abs_sub _ _
      _ ≤ 1025 * (1 + |y|) ^ 8 + (1 + 2 * t) * (1 + |y|) ^ 8 :=
          add_le_add (fEx_abs_bound y) (hq_bound y)
      _ = (1026 + 2 * t) * (1 + |y|) ^ 8 := by ring
  have hheat_eq : (fun u => heat1D t fEx u - u ^ 2) = heat1D t diff_fn := by
    ext u
    rw [← heat1D_quad ht u]
    unfold heat1D diff_fn
    rw [← mul_sub, ← integral_sub]
    · congr 1; refine integral_congr_ae (Eventually.of_forall fun y => by ring)
    · have := integrable_psi_heat 0 ht fEx_contDiff.continuous (by norm_num) fEx_abs_bound u
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [psi, iteratedDeriv_zero, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * t)]
      congr 2; ring
    · have := integrable_psi_heat 0 ht ((continuous_id.pow 2).sub continuous_const) (by positivity)
        hq_bound u
      refine this.congr (Eventually.of_forall fun y => ?_)
      simp only [psi, iteratedDeriv_zero, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * t)]
      congr 2; ring
  rw [hheat_eq, contDiff_and_iteratedDeriv_heat1D (k + 1) ht hdiff_cont (by positivity) hdiff_bound x]
  -- Subtract the constant `(2 * t - cSeq n)` using `∫ y, psi (k + 1) ((x - y) / s) = 0`!
  let R_fn : ℝ → ℝ := fun y => fEx y - (y ^ 2 - cSeq n)
  have hpsi_zero : ∫ y : ℝ, psi (k + 1) ((x - y) / s) = 0 := by
    have h1 : ∫ y : ℝ, psi (k + 1) ((x - y) / s) = ∫ z : ℝ, psi (k + 1) (z / s) := by
      simpa using integral_sub_left_eq_self (fun z => psi (k + 1) (z / s)) volume x
    rw [h1]
    have h2 := Measure.integral_comp_smul_of_nonneg (μ := volume) (fun z => psi (k + 1) (z / s)) s
      (hR := hs_pos.le)
    simp only [Module.finrank_self, pow_one, smul_eq_mul] at h2
    simp_rw [mul_div_cancel_left₀ _ hs_pos.ne'] at h2
    rw [integral_psi_succ k] at h2
    have h3 := congrArg (s * ·) h2
    rw [← mul_assoc, mul_inv_cancel₀ hs_pos.ne', one_mul, mul_zero] at h3
    exact h3.symm
  have hR_cont : Continuous R_fn :=
    fEx_contDiff.continuous.sub ((continuous_id.pow 2).sub continuous_const)
  have hR_bound : ∀ y : ℝ, |R_fn y| ≤ (1026 + 4 * t) * (1 + |y|) ^ 8 := fun y => by
    have h1 : (1 : ℝ) ≤ (1 + |y|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg y])
    have hy2 : y ^ 2 ≤ (1 + |y|) ^ 8 := by
      rw [← sq_abs y]
      exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) 2).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by norm_num))
    calc |fEx y - (y ^ 2 - cSeq n)| ≤ |fEx y| + |y ^ 2 - cSeq n| := abs_sub _ _
      _ ≤ 1025 * (1 + |y|) ^ 8 + (y ^ 2 + 4 * t) := by
          have hc : |y ^ 2 - cSeq n| ≤ y ^ 2 + 4 * t := by
            calc |y ^ 2 - cSeq n| ≤ |y ^ 2| + |cSeq n| := abs_sub _ _
              _ = y ^ 2 + cSeq n := by rw [abs_of_nonneg (sq_nonneg y), abs_of_nonneg (cSeq_nonneg n)]
              _ ≤ y ^ 2 + 4 * t := by linarith [cSeq_le n]
          linarith [fEx_abs_bound y]
      _ ≤ (1026 + 4 * t) * (1 + |y|) ^ 8 := by nlinarith
  have hR_int : Integrable (fun y : ℝ => psi (k + 1) ((x - y) / s) * R_fn y) volume :=
    integrable_psi_heat (k + 1) ht hR_cont (by positivity) hR_bound x
  have hconst_int : Integrable (fun y : ℝ => psi (k + 1) ((x - y) / s) * (2 * t - cSeq n)) volume := by
    have h1 := integrable_psi_heat (k + 1) ht continuous_const (by positivity)
      (A := |2 * t - cSeq n|) (fun y => by
        calc |2 * t - cSeq n| = |2 * t - cSeq n| * 1 := (mul_one _).symm
          _ ≤ |2 * t - cSeq n| * (1 + |y|) ^ 8 :=
            mul_le_mul_of_nonneg_left (one_le_pow₀ (by linarith [abs_nonneg y])) (abs_nonneg _)) x
    exact h1
  have hint_shift : (∫ y : ℝ, psi (k + 1) ((x - y) / s) * diff_fn y) =
      ∫ y : ℝ, psi (k + 1) ((x - y) / s) * R_fn y := by
    have hsplit : (fun y : ℝ => psi (k + 1) ((x - y) / s) * diff_fn y) =
        fun y => psi (k + 1) ((x - y) / s) * R_fn y +
          psi (k + 1) ((x - y) / s) * (2 * t - cSeq n) := by
      ext y; dsimp only [diff_fn, q_fn, R_fn]; ring
    rw [hsplit, integral_add hR_int hconst_int, integral_mul_const, hpsi_zero, zero_mul, add_zero]
  rw [hint_shift]
  -- Now R_fn y = 0 on `aSeq n ≤ |y| ≤ bSeq n`! Split into `|y| < aSeq n` and `|y| > bSeq n`.
  let S_in : Set ℝ := Icc (-aSeq n) (aSeq n)
  let S_out : Set ℝ := {y : ℝ | bSeq n ≤ |y|}
  have hR_zero_mid : ∀ y : ℝ, y ∉ S_in → y ∉ S_out → R_fn y = 0 := by
    intro y hin hout
    have hlo : aSeq n ≤ |y| := by
      by_contra hlt; apply hin; exact abs_le.mp (le_of_not_ge hlt)
    have hhi : |y| ≤ bSeq n := by
      by_contra hgt; apply hout; exact le_of_not_ge hgt
    dsimp only [R_fn]
    rw [fEx_eq_quad_on_annulus n hlo hhi, sub_self]
  have habs_int : |∫ y : ℝ, psi (k + 1) ((x - y) / s) * R_fn y| ≤
      (∫ y in S_in, |psi (k + 1) ((x - y) / s) * R_fn y|) +
      (∫ y in S_out, |psi (k + 1) ((x - y) / s) * R_fn y|) := by
    have h1 : |∫ y : ℝ, psi (k + 1) ((x - y) / s) * R_fn y| ≤
        ∫ y : ℝ, |psi (k + 1) ((x - y) / s) * R_fn y| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : ℝ => psi (k + 1) ((x - y) / s) * R_fn y)
    have h2 : ∫ y : ℝ, |psi (k + 1) ((x - y) / s) * R_fn y| =
        ∫ y in S_in ∪ S_out, |psi (k + 1) ((x - y) / s) * R_fn y| := by
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) fun y hy => ?_
      have hnot : y ∉ S_in ∧ y ∉ S_out := by simpa [mem_union, not_or] using hy.2
      rw [hR_zero_mid y hnot.1 hnot.2, mul_zero, abs_zero]
    have hdisj : Disjoint S_in S_out := Set.disjoint_left.mpr fun y h1 h2 => by
      have hle : |y| ≤ aSeq n := abs_le.mpr h1
      have hge : bSeq n ≤ |y| := h2
      linarith [aSeq_lt_bSeq n]
    rw [h2, setIntegral_union hdisj (isClosed_le continuous_const continuous_abs).measurableSet
      hR_int.abs.integrableOn hR_int.abs.integrableOn] at h1
    exact h1
  -- Inner bound on `S_in = [-aSeq n, aSeq n]`:
  -- On `S_in`, `|R_fn y| ≤ 1025 * (1 + aSeq n)^8 + aSeq n^2 + 4 * t ≤ 1030 * t`.
  have hR_in_le : ∀ y ∈ S_in, |R_fn y| ≤ 2000 * t := by
    intro y hy
    have hya : |y| ≤ aSeq n := abs_le.mpr hy
    have h1a : 1 + |y| ≤ 2 * aSeq n := by linarith [aSeq_ge_four n]
    have hpow : (1 + |y|) ^ 8 ≤ 256 * t := by
      have h1 : (1 + |y|) ^ 8 ≤ (2 * aSeq n) ^ 8 := pow_le_pow_left₀ (by positivity) h1a 8
      have h2 : (2 * aSeq n) ^ 8 = 256 * t := by dsimp only [t, tSeq, aSeq]; ring
      exact h1.trans_eq h2
    have hy2 : y ^ 2 ≤ t := by
      rw [← sq_abs y]
      have h1 : |y| ^ 2 ≤ (aSeq n) ^ 2 := pow_le_pow_left₀ (abs_nonneg y) hya 2
      have h2 : (aSeq n) ^ 2 ≤ t := by
        dsimp only [t, tSeq, aSeq]
        have : (L n) ^ 6 ≤ (L n) ^ 24 := pow_le_pow_right₀ (by linarith [L_ge_four n]) (by norm_num)
        linarith [show ((L n) ^ 3) ^ 2 = (L n) ^ 6 by ring]
      exact h1.trans h2
    have hf_le : |fEx y| ≤ 1025 * (256 * t) := by
      -- Wait: on S_in, |y| ≤ aSeq n, so any shell m with y ∈ supp(gShell m) has m < n,
      -- hence |y| ≤ 2 * bSeq (n-1) if m < n, OR m = n so aSeq n / 2 ≤ |y| ≤ aSeq n where |fEx y| ≤ y^2 + cSeq n ≤ 5 * t!
      -- Even simpler: check directly!
      exact (fEx_abs_bound y).trans (by gcongr)
    -- Wait: let's tighten |fEx y| on S_in! For |y| ≤ aSeq n, EVERY term gShell m y has |gShell m y| ≤ y^2 + 4 * tSeq m ≤ y^2 + 4 * tSeq n ≤ 5 * t!
    have hf_tight : |fEx y| ≤ 5 * t := by
      by_cases hex : ∃ m : ℕ, aSeq m / 2 ≤ |y| ∧ |y| ≤ 2 * bSeq m
      · obtain ⟨m, hm_lo, hm_hi⟩ := hex
        rw [fEx_eq_gShell_on_shell m hm_lo hm_hi, gShell, abs_mul, abs_of_nonneg (chi_nonneg m y)]
        have hmn : m ≤ n := by
          by_contra hgt
          have hlt : n < m := not_le.mp hgt
          have hsep := bSeq_lt_aSeq_of_lt hlt
          linarith [aSeq_lt_bSeq n]
        have htm : tSeq m ≤ t := by
          dsimp only [t, tSeq]
          exact pow_le_pow_left₀ (L_pos m).le (L_strictMono.monotone hmn) 24
        calc chi m y * |y ^ 2 - cSeq m|
            ≤ 1 * (|y ^ 2| + |cSeq m|) :=
              mul_le_mul (chi_le_one m y) (abs_sub _ _) (abs_nonneg _) zero_le_one
          _ = y ^ 2 + cSeq m := by rw [one_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg (cSeq_nonneg m)]
          _ ≤ t + 4 * t := by linarith [cSeq_le m]
          _ = 5 * t := by ring
      · have hf0 : fEx y = 0 := by
          dsimp only [fEx]
          have hzero : ∀ m : ℕ, gShell m y = 0 := fun m => gShell_eq_zero_of_outside m <| by
            have hnot : ¬ (aSeq m / 2 ≤ |y| ∧ |y| ≤ 2 * bSeq m) := fun h => hex ⟨m, h⟩
            rcases not_and_or.mp hnot with h1 | h2
            · exact Or.inl (le_of_not_ge h1)
            · exact Or.inr (le_of_not_ge h2)
          simp only [hzero, tsum_zero]
        rw [hf0, abs_zero]; positivity
    calc |R_fn y| = |fEx y - (y ^ 2 - cSeq n)| := rfl
      _ ≤ |fEx y| + |y ^ 2 - cSeq n| := abs_sub _ _
      _ ≤ 5 * t + (|y ^ 2| + |cSeq n|) := by linarith [abs_sub (y ^ 2) (cSeq n)]
      _ = 5 * t + (y ^ 2 + cSeq n) := by rw [abs_of_nonneg (sq_nonneg y), abs_of_nonneg (cSeq_nonneg n)]
      _ ≤ 5 * t + (t + 4 * t) := by linarith [cSeq_le n]
      _ ≤ 2000 * t := by linarith
  -- Bound the prefactor `P := |(4πt)^{-1/2} * s^{-(k+1)}|` times the inner integral!
  have hinner_prod :
      |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| *
        (∫ y in S_in, |psi (k + 1) ((x - y) / s) * R_fn y|) ≤
      (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) := by
    have hcoeff_nn : 0 ≤ (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1) := by positivity
    rw [abs_of_nonneg hcoeff_nn, coeff_heat1D_eq ht]
    have hpi : (1 : ℝ) ≤ Real.pi := by linarith [Real.two_le_pi]
    have hinv_s : (Real.sqrt (4 * Real.pi * t))⁻¹ ≤ s⁻¹ :=
      inv_anti₀ hs_pos (Real.sqrt_le_sqrt (by nlinarith))
    cases k with
    | zero =>
      -- k = 0: psi 1 v = -2 * v * exp(-v^2), so |psi 1 ((x - y)/s)| ≤ 2 * (|x| + aSeq n) / s!
      have hpsi1_bound : ∀ v : ℝ, |psi 1 v| ≤ 2 * |v| := fun v => by
        have h1 : psi 1 v = -2 * v * Real.exp (-v ^ 2) := by
          rw [psi_succ]
          have hd : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2)) (Real.exp (-v ^ 2) * (-2 * v)) v := by
            have := ((hasDerivAt_pow 2 v).neg).exp; simpa using this
          rw [show psi 0 = fun u => Real.exp (-u ^ 2) by ext u; simp [psi], hd.deriv]; ring
        rw [h1, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (Real.exp_pos _)]
        have hexp : Real.exp (-v ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
        nlinarith [abs_nonneg v]
      have hpt_in : ∀ y ∈ S_in, |psi 1 ((x - y) / s) * R_fn y| ≤
          (2 * (|x| + aSeq n) / s) * (2000 * t) := fun y hy => by
        rw [abs_mul]
        have hya : |y| ≤ aSeq n := abs_le.mpr hy
        have ha := aSeq_pos n
        have hxy : |(x - y) / s| ≤ (|x| + aSeq n) / s := by
          rw [abs_div, abs_of_pos hs_pos]
          exact div_le_div_of_nonneg_right ((abs_sub x y).trans (by linarith)) hs_pos.le
        have hpsi_le : |psi 1 ((x - y) / s)| ≤ 2 * (|x| + aSeq n) / s := by
          have h1 := hpsi1_bound ((x - y) / s)
          have h2 : 2 * ((|x| + aSeq n) / s) = 2 * (|x| + aSeq n) / s := by ring
          linarith
        exact mul_le_mul hpsi_le (hR_in_le y hy) (abs_nonneg _) (by positivity)
      have hint_in : ∫ y in S_in, |psi 1 ((x - y) / s) * R_fn y| ≤
          (2 * aSeq n) * ((2 * (|x| + aSeq n) / s) * (2000 * t)) := by
        have hle := setIntegral_mono_on hR_int.abs.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt_in
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [aSeq_pos n])] at hle
        linarith
      have hpow1 : s⁻¹ ^ 1 = s⁻¹ := pow_one _
      rw [hpow1]
      -- Simplify: s⁻¹ * s⁻¹ * (2*aSeq n) * (2*(|x|+aSeq n)/s) * (2000*t) = 8000*aSeq n*(|x|+aSeq n)*t / s^3.
      -- Since t = L^24, s = 2*L^12, aSeq = L^3: t / s^3 = L^24 / (8*L^36) = 1 / (8*L^12),
      -- and aSeq * (|x| + aSeq) ≤ aSeq^2 * (1 + |x|) = L^6 * (1 + |x|), giving 1000 / L^6 * (1 + |x|)!
      have halg : s⁻¹ * s⁻¹ * ((2 * aSeq n) * ((2 * (|x| + aSeq n) / s) * (2000 * t))) ≤
          (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) := by
        have ha := aSeq_pos n
        have hxa : |x| + aSeq n ≤ aSeq n * (1 + |x|) := by
          have : (1 : ℝ) ≤ aSeq n := by linarith [aSeq_ge_four n]
          nlinarith [abs_nonneg x]
        have hsim : s⁻¹ * s⁻¹ * ((2 * aSeq n) * ((2 * (aSeq n * (1 + |x|)) / s) * (2000 * t))) =
            (1000 / (L n) ^ 6) * (1 + |x|) := by
          rw [hs_eq]; dsimp only [t, tSeq, aSeq]
          field_simp [(L_pos n).ne']
          ring
        have h1 : s⁻¹ * s⁻¹ * ((2 * aSeq n) * ((2 * (|x| + aSeq n) / s) * (2000 * t))) ≤
            s⁻¹ * s⁻¹ * ((2 * aSeq n) * ((2 * (aSeq n * (1 + |x|)) / s) * (2000 * t))) := by gcongr
        rw [hsim] at h1
        have h2 : (1000 : ℝ) ≤ 20000 * (B₀ + 1) := by linarith
        have h3 : (1000 / (L n) ^ 6) * (1 + |x|) ≤ (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) := by
          have := L_pos n; gcongr
        exact h1.trans h3
      calc (Real.sqrt (4 * Real.pi * t))⁻¹ * s⁻¹ * ∫ y in S_in, |psi 1 ((x - y) / s) * R_fn y|
          ≤ s⁻¹ * s⁻¹ * ((2 * aSeq n) * ((2 * (|x| + aSeq n) / s) * (2000 * t))) :=
            mul_le_mul (mul_le_mul_of_nonneg_right hinv_s (inv_nonneg.mpr hs_pos.le))
              hint_in (integral_nonneg fun _ => abs_nonneg _) (by positivity)
        _ ≤ (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) := halg
    | succ k' =>
      -- k + 1 ≥ 2: |psi (k'+2) v| ≤ B₀, and s⁻¹^(k'+2) ≤ s⁻¹^2!
      have hpt_in : ∀ y ∈ S_in, |psi (k' + 2) ((x - y) / s) * R_fn y| ≤ B₀ * (2000 * t) := fun y hy => by
        rw [abs_mul]
        have hpsi_le : |psi (k' + 2) ((x - y) / s)| ≤ B₀ := by
          have h0 := hdec0 ((x - y) / s)
          have hexp : Real.exp (-((x - y) / s) ^ 2 / 2) ≤ 1 :=
            Real.exp_le_one_iff.mpr (by nlinarith)
          simp only [pow_zero, mul_one] at h0
          change |psi (k' + 1 + 1) ((x - y) / s)| ≤ B₀
          nlinarith
        exact mul_le_mul hpsi_le (hR_in_le y hy) (abs_nonneg _) hB₀.le
      have hint_in : ∫ y in S_in, |psi (k' + 2) ((x - y) / s) * R_fn y| ≤
          (2 * aSeq n) * (B₀ * (2000 * t)) := by
        have hle := setIntegral_mono_on hR_int.abs.integrableOn
          (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt_in
        rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith [aSeq_pos n])] at hle
        linarith
      have hs_ge1 : 1 ≤ s := by
        rw [hs_eq]; linarith [one_le_pow₀ (by linarith [L_ge_four n] : (1 : ℝ) ≤ L n) (n := 12)]
      have hpow_le : s⁻¹ ^ (k' + 2) ≤ s⁻¹ ^ 2 := by
        rw [pow_add]
        exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (inv_nonneg.mpr hs_pos.le)
          (inv_le_one_of_one_le₀ hs_ge1))
      have halg : s⁻¹ * s⁻¹ ^ 2 * ((2 * aSeq n) * (B₀ * (2000 * t))) ≤
          (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) := by
        have hsim : s⁻¹ * s⁻¹ ^ 2 * ((2 * aSeq n) * (B₀ * (2000 * t))) =
            500 * B₀ / (L n) ^ 9 := by
          rw [hs_eq]; dsimp only [t, tSeq, aSeq]
          field_simp [(L_pos n).ne']; ring
        rw [hsim]
        have hL69 : (L n) ^ 6 ≤ (L n) ^ 9 := pow_le_pow_right₀ (by linarith [L_ge_four n]) (by norm_num)
        have h1 : 500 * B₀ / (L n) ^ 9 ≤ 20000 * (B₀ + 1) / (L n) ^ 6 := by
          have : 500 * B₀ / (L n) ^ 9 ≤ 500 * B₀ / (L n) ^ 6 :=
            div_le_div_of_nonneg_left (by positivity) (pow_pos (L_pos n) 6) hL69
          have : 500 * B₀ / (L n) ^ 6 ≤ 20000 * (B₀ + 1) / (L n) ^ 6 :=
            div_le_div_of_nonneg_right (by linarith) (pow_pos (L_pos n) 6).le
          linarith
        have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
        calc 500 * B₀ / (L n) ^ 9 ≤ 20000 * (B₀ + 1) / (L n) ^ 6 := h1
          _ = (20000 * (B₀ + 1) / (L n) ^ 6) * 1 := (mul_one _).symm
          _ ≤ (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) := by gcongr
      calc (Real.sqrt (4 * Real.pi * t))⁻¹ * s⁻¹ ^ (k' + 2) *
            ∫ y in S_in, |psi (k' + 2) ((x - y) / s) * R_fn y|
          ≤ s⁻¹ * s⁻¹ ^ 2 * ((2 * aSeq n) * (B₀ * (2000 * t))) := by
            have hnn_int : 0 ≤ ∫ y in S_in, |psi (k' + 2) ((x - y) / s) * R_fn y| :=
              integral_nonneg fun _ => abs_nonneg _
            have hmul1 : (Real.sqrt (4 * Real.pi * t))⁻¹ * s⁻¹ ^ (k' + 2) ≤ s⁻¹ * s⁻¹ ^ 2 :=
              mul_le_mul hinv_s hpow_le (by positivity) (inv_nonneg.mpr hs_pos.le)
            exact mul_le_mul hmul1 hint_in hnn_int (by positivity)
        _ ≤ (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) := halg
  -- Outer bound on `S_out = {|y| ≥ bSeq n}` (with `|x| ≤ bSeq n / 2` ⇒ `|x - y| ≥ |y| / 2`):
  have houter_prod :
      |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| *
        (∫ y in S_out, |psi (k + 1) ((x - y) / s) * R_fn y|) ≤
      (20000 * (4 : ℝ) ^ 48 * (B48 + 1) / (L n) ^ 6) * (1 + |x|) := by
    have hcoeff_le1 : |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| ≤ 1 := by
      rw [abs_of_pos (by positivity), coeff_heat1D_eq ht]
      have hs_ge1 : 1 ≤ s := by
        rw [hs_eq]; linarith [one_le_pow₀ (by linarith [L_ge_four n] : (1 : ℝ) ≤ L n) (n := 12)]
      have hsq_ge1 : 1 ≤ Real.sqrt (4 * Real.pi * t) :=
        hs_ge1.trans (Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi, ht]))
      exact mul_le_one₀ (inv_le_one_of_one_le₀ hsq_ge1) (by positivity)
        (pow_le_one₀ (inv_nonneg.mpr hs_pos.le) (inv_le_one_of_one_le₀ hs_ge1))
    obtain ⟨htail_int, htail_le⟩ := integral_tail_inv_pow40 (bSeq_pos n)
    have hpt_out : ∀ y ∈ S_out, |psi (k + 1) ((x - y) / s) * R_fn y| ≤
        (20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (|y| ^ 40)⁻¹ := by
      intro y hy
      have hyb : bSeq n ≤ |y| := hy
      have hypos : 0 < |y| := lt_of_lt_of_le (bSeq_pos n) hyb
      have hxy : |y| / 2 ≤ |x - y| := by
        have htri := abs_sub_abs_le_abs_sub y x
        rw [abs_sub_comm y x] at htri
        linarith
      have hv_ne : (x - y) / s ≠ 0 := by
        apply div_ne_zero _ hs_pos.ne'
        intro h0; rw [h0, abs_zero] at hxy; linarith
      have hpsi_le : |psi (k + 1) ((x - y) / s)| ≤ B48 * (4 * (L n) ^ 12) ^ 48 / |y| ^ 48 := by
        have hLpos := L_pos n
        have h1 := hinv48 ((x - y) / s) hv_ne
        have h2 : |y| / (4 * (L n) ^ 12) ≤ |(x - y) / s| := by
          rw [abs_div, abs_of_pos hs_pos, hs_eq]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hLpos 12]
        have h3 : (|y| / (4 * (L n) ^ 12)) ^ 48 ≤ |(x - y) / s| ^ 48 :=
          pow_le_pow_left₀ (by positivity) h2 48
        have h4 : B48 / |(x - y) / s| ^ (2 * 24) ≤ B48 / (|y| / (4 * (L n) ^ 12)) ^ 48 :=
          div_le_div_of_nonneg_left hB48.le (pow_pos (by positivity) 48) (by simpa using h3)
        have h5 : B48 / (|y| / (4 * (L n) ^ 12)) ^ 48 = B48 * (4 * (L n) ^ 12) ^ 48 / |y| ^ 48 := by
          rw [div_pow, div_div_eq_mul_div]
        exact (h1.trans h4).trans_eq h5
      -- On S_out (`|y| ≥ bSeq n = L_n^{16}`), `t = L_n^{24} ≤ |y|^2` and `1 + |y| ≤ 2 * |y|`,
      -- so `|R_fn y| ≤ 1025 * (2|y|)^8 + y^2 + 4*|y|^2` — wait: `(2|y|)^8 = 256*|y|^8`,
      -- so `|fEx y| ≤ 1025 * 256 * |y|^8`? Wait: check constant! Use `|y| ≥ 4` ⇒ `(1 + |y|)^8 ≤ 2^8 * |y|^8`?
      -- Even better: `|y| ≥ bSeq n ≥ 4^16 ≥ 1000`, so `1 + |y| ≤ 2 * |y|`... wait: `1025 * 256 > 20000`!
      -- Instead, `1 + |y| ≤ (5/4) * |y|`, so `(1 + |y|)^8 ≤ (5/4)^8 * |y|^8 ≤ 6 * |y|^8`, so `1025 * 6 + 5 ≤ 7000 < 20000`!!
      have h1y : 1 + |y| ≤ (5 / 4 : ℝ) * |y| := by
        have hb4 : (4 : ℝ) ≤ bSeq n := by linarith [aSeq_ge_four n, aSeq_lt_bSeq n]
        linarith
      have hy8 : (1 + |y|) ^ 8 ≤ 6 * |y| ^ 8 := by
        calc (1 + |y|) ^ 8 ≤ ((5 / 4 : ℝ) * |y|) ^ 8 := pow_le_pow_left₀ (by positivity) h1y 8
          _ = (5 / 4 : ℝ) ^ 8 * |y| ^ 8 := mul_pow _ _ _
          _ ≤ 6 * |y| ^ 8 := by gcongr; norm_num
      have ht_le_y8 : t ≤ |y| ^ 8 := by
        have h1 : t ≤ (bSeq n) ^ 2 := by
          dsimp only [t, tSeq, bSeq]
          have : (L n) ^ 24 ≤ (L n) ^ 32 := pow_le_pow_right₀ (by linarith [L_ge_four n]) (by norm_num)
          linarith [show ((L n) ^ 16) ^ 2 = (L n) ^ 32 by ring]
        have h2 : (bSeq n) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (bSeq_pos n).le hyb 2
        have h3 : |y| ^ 2 ≤ |y| ^ 8 := pow_le_pow_right₀ (by linarith [aSeq_ge_four n, aSeq_lt_bSeq n]) (by norm_num)
        linarith
      have hy2_le_y8 : y ^ 2 ≤ |y| ^ 8 := by
        rw [← sq_abs y]
        exact pow_le_pow_right₀ (by linarith [aSeq_ge_four n, aSeq_lt_bSeq n]) (by norm_num)
      have hR_out_le : |R_fn y| ≤ 20000 * |y| ^ 8 := by
        calc |R_fn y| ≤ |fEx y| + |y ^ 2 - cSeq n| := abs_sub _ _
          _ ≤ 1025 * (6 * |y| ^ 8) + (y ^ 2 + 4 * t) := by
              have hf := (fEx_abs_bound y).trans (by gcongr)
              have hc : |y ^ 2 - cSeq n| ≤ y ^ 2 + 4 * t := by
                calc |y ^ 2 - cSeq n| ≤ |y ^ 2| + |cSeq n| := abs_sub _ _
                  _ = y ^ 2 + cSeq n := by rw [abs_of_nonneg (sq_nonneg y), abs_of_nonneg (cSeq_nonneg n)]
                  _ ≤ y ^ 2 + 4 * t := by linarith [cSeq_le n]
              linarith
          _ ≤ 20000 * |y| ^ 8 := by linarith
      rw [abs_mul]
      calc |psi (k + 1) ((x - y) / s)| * |R_fn y|
          ≤ (B48 * (4 * (L n) ^ 12) ^ 48 / |y| ^ 48) * (20000 * |y| ^ 8) :=
            mul_le_mul hpsi_le hR_out_le (abs_nonneg _) (by have := L_pos n; positivity)
        _ = (20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (|y| ^ 40)⁻¹ := by
            have hyne : |y| ≠ 0 := hypos.ne'
            rw [mul_pow, ← pow_mul]
            field_simp [hyne]
    have hint_out : ∫ y in S_out, |psi (k + 1) ((x - y) / s) * R_fn y| ≤
        (20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (bSeq n)⁻¹ ^ 39 := by
      have hle := setIntegral_mono_on hR_int.abs.integrableOn (htail_int.const_mul _)
        (isClosed_le continuous_const continuous_abs).measurableSet hpt_out
      rw [integral_const_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left htail_le (by have := L_pos n; positivity))
    -- Note: (L n)^576 * (L n^16)⁻¹^39 = (L n)^576 / (L n)^624 = 1 / (L n)^48 ≤ 1 / (L n)^6!
    have hpow_out : (L n) ^ 576 * (bSeq n)⁻¹ ^ 39 ≤ 1 / (L n) ^ 6 := by
      dsimp only [bSeq]
      have h1 : (L n) ^ 576 * ((L n) ^ 16)⁻¹ ^ 39 = 1 / (L n) ^ 48 := by
        rw [inv_pow, ← pow_mul]; field_simp [(L_pos n).ne']
      rw [h1]
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos (L_pos n) 6)
        (pow_le_pow_right₀ (by linarith [L_ge_four n]) (by norm_num))
    have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
    have hLpos := L_pos n
    have hbpos := bSeq_pos n
    calc |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| *
          ∫ y in S_out, |psi (k + 1) ((x - y) / s) * R_fn y|
        ≤ 1 * ((20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (bSeq n)⁻¹ ^ 39) :=
          mul_le_mul hcoeff_le1 hint_out (integral_nonneg fun _ => abs_nonneg _) zero_le_one
      _ = 20000 * (4 : ℝ) ^ 48 * B48 * ((L n) ^ 576 * (bSeq n)⁻¹ ^ 39) := by ring
      _ ≤ 20000 * (4 : ℝ) ^ 48 * (B48 + 1) * (1 / (L n) ^ 6) := by
          have hnn : 0 ≤ (L n) ^ 576 * (bSeq n)⁻¹ ^ 39 := by positivity
          have : B48 * ((L n) ^ 576 * (bSeq n)⁻¹ ^ 39) ≤ (B48 + 1) * (1 / (L n) ^ 6) :=
            mul_le_mul (by linarith) hpow_out hnn (by positivity)
          have hpos : (0 : ℝ) ≤ 20000 * (4 : ℝ) ^ 48 := by positivity
          calc 20000 * (4 : ℝ) ^ 48 * B48 * ((L n) ^ 576 * (bSeq n)⁻¹ ^ 39)
              = 20000 * (4 : ℝ) ^ 48 * (B48 * ((L n) ^ 576 * (bSeq n)⁻¹ ^ 39)) := by ring
            _ ≤ 20000 * (4 : ℝ) ^ 48 * ((B48 + 1) * (1 / (L n) ^ 6)) :=
                mul_le_mul_of_nonneg_left this hpos
            _ = 20000 * (4 : ℝ) ^ 48 * (B48 + 1) * (1 / (L n) ^ 6) := by ring
      _ = (20000 * (4 : ℝ) ^ 48 * (B48 + 1) / (L n) ^ 6) * 1 := by ring
      _ ≤ (20000 * (4 : ℝ) ^ 48 * (B48 + 1) / (L n) ^ 6) * (1 + |x|) := by gcongr
  rw [abs_mul]
  calc |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| *
        |∫ y : ℝ, psi (k + 1) ((x - y) / s) * R_fn y|
      ≤ |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| *
        ((∫ y in S_in, |psi (k + 1) ((x - y) / s) * R_fn y|) +
         (∫ y in S_out, |psi (k + 1) ((x - y) / s) * R_fn y|)) :=
        mul_le_mul_of_nonneg_left habs_int (abs_nonneg _)
    _ = |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| *
          (∫ y in S_in, |psi (k + 1) ((x - y) / s) * R_fn y|) +
        |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * s⁻¹ ^ (k + 1)| *
          (∫ y in S_out, |psi (k + 1) ((x - y) / s) * R_fn y|) := mul_add _ _ _
    _ ≤ (20000 * (B₀ + 1) / (L n) ^ 6) * (1 + |x|) +
        (20000 * (4 : ℝ) ^ 48 * (B48 + 1) / (L n) ^ 6) * (1 + |x|) :=
        add_le_add hinner_prod houter_prod
    _ = (C / (L n) ^ 6) * (1 + |x|) := by dsimp only [C]; ring

/-- Value at `x = 0`: `|heat1D (tSeq n) fEx 0| ≤ C₀ / L_n^6`. -/
private lemma heat1D_fEx_at_zero_decay :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, |heat1D (tSeq n) fEx 0| ≤ C / (L n) ^ 6 := by
  obtain ⟨B48, hB48, hinv48⟩ := psi_inv_pow_bound 0 24
  let C : ℝ := 10000 + 20000 * (4 : ℝ) ^ 48 * (B48 + 1)
  refine ⟨C, by positivity, fun n => ?_⟩
  let t := tSeq n
  let s := Real.sqrt (4 * t)
  have ht : 0 < t := tSeq_pos n
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hs_eq : s = 2 * (L n) ^ 12 := sqrt_four_tSeq n
  -- Since heat1D t (gShell n) 0 = 0, rewrite heat1D t fEx 0 = heat1D t (fEx - gShell n) 0.
  let h_fn : ℝ → ℝ := fun y => fEx y - gShell n y
  have hg_bound : ∀ y : ℝ, |gShell n y| ≤ (1 + 4 * t) * (1 + |y|) ^ 8 := fun y => by
    have h1 : (1 : ℝ) ≤ (1 + |y|) ^ 8 := one_le_pow₀ (by linarith [abs_nonneg y])
    have hy2 : y ^ 2 ≤ (1 + |y|) ^ 8 := by
      rw [← sq_abs y]
      exact (pow_le_pow_left₀ (abs_nonneg y) (by linarith) 2).trans
        (pow_le_pow_right₀ (by linarith [abs_nonneg y]) (by norm_num))
    dsimp only [gShell]
    rw [abs_mul, abs_of_nonneg (chi_nonneg n y)]
    calc chi n y * |y ^ 2 - cSeq n|
        ≤ 1 * (|y ^ 2| + |cSeq n|) := mul_le_mul (chi_le_one n y) (abs_sub _ _) (abs_nonneg _) zero_le_one
      _ = y ^ 2 + cSeq n := by rw [one_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg (cSeq_nonneg n)]
      _ ≤ (1 + 4 * t) * (1 + |y|) ^ 8 := by nlinarith [cSeq_le n]
  have hh_cont : Continuous h_fn := fEx_contDiff.continuous.sub (gShell_contDiff n).continuous
  have hh_bound : ∀ y : ℝ, |h_fn y| ≤ (1026 + 4 * t) * (1 + |y|) ^ 8 := fun y => by
    calc |fEx y - gShell n y| ≤ |fEx y| + |gShell n y| := abs_sub _ _
      _ ≤ 1025 * (1 + |y|) ^ 8 + (1 + 4 * t) * (1 + |y|) ^ 8 := add_le_add (fEx_abs_bound y) (hg_bound y)
      _ = (1026 + 4 * t) * (1 + |y|) ^ 8 := by ring
  have h0_eq : heat1D t fEx 0 =
      (4 * Real.pi * t) ^ (-(1 : ℝ) / 2) * ∫ y : ℝ, psi 0 ((0 - y) / s) * h_fn y := by
    have hsub : heat1D t fEx 0 = heat1D t h_fn 0 := by
      have hz : heat1D t (gShell n) 0 = 0 := heat1D_gShell_zero n
      calc heat1D t fEx 0 = heat1D t fEx 0 - heat1D t (gShell n) 0 := by rw [hz, sub_zero]
        _ = heat1D t h_fn 0 := by
          unfold heat1D h_fn
          rw [← mul_sub, ← integral_sub]
          · congr 1; refine integral_congr_ae (Eventually.of_forall fun y => by ring)
          · have := integrable_psi_heat 0 ht fEx_contDiff.continuous (by norm_num) fEx_abs_bound 0
            refine this.congr (Eventually.of_forall fun y => ?_)
            simp only [psi, iteratedDeriv_zero, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * t)]
            congr 2; ring
          · have := integrable_psi_heat 0 ht (gShell_contDiff n).continuous (by positivity) hg_bound 0
            refine this.congr (Eventually.of_forall fun y => ?_)
            simp only [psi, iteratedDeriv_zero, div_pow, Real.sq_sqrt (by positivity : 0 ≤ 4 * t)]
            congr 2; ring
    rw [hsub]
    simpa only [iteratedDeriv_zero, pow_zero, mul_one] using
      contDiff_and_iteratedDeriv_heat1D 0 ht hh_cont (by positivity) hh_bound 0
  rw [h0_eq, abs_mul]
  -- h_fn vanishes on `aSeq n / 2 ≤ |y| ≤ 2 * bSeq n`!
  -- Moreover, on `|y| < aSeq n / 2`, h_fn y = fEx y, which is supported on `|y| ≤ 2 * bSeq (n-1)` (or 0 if n = 0)!
  let S_in : Set ℝ := if hn : n = 0 then ∅ else Icc (-(2 * bSeq (n - 1))) (2 * bSeq (n - 1))
  let S_out : Set ℝ := {y : ℝ | bSeq n ≤ |y|}
  have hS_in_meas : MeasurableSet S_in := by
    dsimp only [S_in]; split_ifs; exact MeasurableSet.empty; exact measurableSet_Icc
  have hS_out_meas : MeasurableSet S_out := (isClosed_le continuous_const continuous_abs).measurableSet
  have hh_zero_mid : ∀ y : ℝ, y ∉ S_in → y ∉ S_out → h_fn y = 0 := by
    intro y hin hout
    have hlt_b : |y| < bSeq n := not_le.mp hout
    by_cases hge_a : aSeq n / 2 ≤ |y|
    · dsimp only [h_fn]
      rw [fEx_eq_gShell_on_shell n hge_a (by linarith [bSeq_pos n]), sub_self]
    · have hlt_a : |y| < aSeq n / 2 := not_le.mp hge_a
      have hg0 : gShell n y = 0 := gShell_eq_zero_of_outside n (Or.inl hlt_a.le)
      have hf0 : fEx y = 0 := by
        dsimp only [fEx]
        have hzero : ∀ m : ℕ, gShell m y = 0 := fun m => gShell_eq_zero_of_outside m <| by
          by_cases hmn : m < n
          · right
            have hn0 : n ≠ 0 := Nat.pos_iff_ne_zero.mp (lt_of_le_of_lt (Nat.zero_le m) hmn)
            have hnotIcc : y ∉ Icc (-(2 * bSeq (n - 1))) (2 * bSeq (n - 1)) := by
              simpa [S_in, hn0] using hin
            have hgt : 2 * bSeq (n - 1) < |y| := by
              by_contra hle; exact hnotIcc (abs_le.mp (not_lt.mp hle))
            have hbm : bSeq m ≤ bSeq (n - 1) := by
              dsimp only [bSeq]
              exact pow_le_pow_left₀ (L_pos m).le (L_strictMono.monotone (Nat.le_sub_one_of_lt hmn)) 16
            linarith
          · left
            have hge : n ≤ m := not_lt.mp hmn
            have ham : aSeq n ≤ aSeq m := by
              dsimp only [aSeq]
              exact pow_le_pow_left₀ (L_pos n).le (L_strictMono.monotone hge) 3
            linarith
        simp only [hzero, tsum_zero]
      dsimp only [h_fn]; rw [hf0, hg0, sub_zero]
  have hh_int := integrable_psi_heat 0 ht hh_cont (by positivity) hh_bound 0
  have habs_int : |∫ y : ℝ, psi 0 ((0 - y) / s) * h_fn y| ≤
      (∫ y in S_in, |psi 0 ((0 - y) / s) * h_fn y|) +
      (∫ y in S_out, |psi 0 ((0 - y) / s) * h_fn y|) := by
    have h1 : |∫ y : ℝ, psi 0 ((0 - y) / s) * h_fn y| ≤
        ∫ y : ℝ, |psi 0 ((0 - y) / s) * h_fn y| := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y : ℝ => psi 0 ((0 - y) / s) * h_fn y)
    have h2 : ∫ y : ℝ, |psi 0 ((0 - y) / s) * h_fn y| =
        ∫ y in S_in ∪ S_out, |psi 0 ((0 - y) / s) * h_fn y| := by
      rw [← setIntegral_univ]
      refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero MeasurableSet.univ
        (subset_univ _) fun y hy => ?_
      have hnot : y ∉ S_in ∧ y ∉ S_out := by simpa [mem_union, not_or] using hy.2
      rw [hh_zero_mid y hnot.1 hnot.2, mul_zero, abs_zero]
    have hdisj : Disjoint S_in S_out := Set.disjoint_left.mpr fun y h1 h2 => by
      dsimp only [S_in] at h1
      split_ifs at h1 with hn0
      · exact h1
      · have hle : |y| ≤ 2 * bSeq (n - 1) := abs_le.mpr h1
        have hsep : 2 * bSeq (n - 1) + 4 < aSeq n / 2 :=
          bSeq_lt_aSeq_of_lt (Nat.sub_lt (Nat.pos_of_ne_zero hn0) zero_lt_one)
        have hge : bSeq n ≤ |y| := h2
        linarith [aSeq_lt_bSeq n, aSeq_pos n]
    rw [h2, setIntegral_union hdisj hS_out_meas hh_int.abs.integrableOn hh_int.abs.integrableOn] at h1
    exact h1
  -- Inner bound:
  have hinner : |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| *
      (∫ y in S_in, |psi 0 ((0 - y) / s) * h_fn y|) ≤ 10000 / (L n) ^ 6 := by
    by_cases hn0 : n = 0
    · simp only [S_in, hn0, ↓reduceDIte, setIntegral_empty, mul_zero]; have := L_pos n; positivity
    · rw [abs_of_pos (by positivity), coeff_heat1D_eq ht]
      have hinv_s : (Real.sqrt (4 * Real.pi * t))⁻¹ ≤ s⁻¹ :=
        inv_anti₀ hs_pos (Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi, ht]))
      let m := n - 1
      have hnm : n = m + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn0)).symm
      have hS_eq : S_in = Icc (-(2 * bSeq m)) (2 * bSeq m) := by simp [S_in, hn0, m]
      rw [hS_eq]
      -- On `[-2*bSeq m, 2*bSeq m]`, `|y| < aSeq n / 2`, so `gShell n y = 0`, `h_fn y = fEx y`,
      -- and `|fEx y| ≤ 1025 * (1 + 2 * bSeq m)^8 ≤ 1025 * (3 * bSeq m)^8`!
      have hpt : ∀ y ∈ Icc (-(2 * bSeq m)) (2 * bSeq m),
          |psi 0 ((0 - y) / s) * h_fn y| ≤ 1025 * (3 * bSeq m) ^ 8 := fun y hy => by
        have hyle : |y| ≤ 2 * bSeq m := abs_le.mpr hy
        have hsep : 2 * bSeq m + 4 < aSeq n / 2 := bSeq_lt_aSeq_of_lt (by omega)
        have hg0 : gShell n y = 0 := gShell_eq_zero_of_outside n (Or.inl (by linarith))
        have hh_eq : h_fn y = fEx y := by dsimp only [h_fn]; rw [hg0, sub_zero]
        rw [abs_mul, hh_eq]
        have hpsi0 : |psi 0 ((0 - y) / s)| ≤ 1 := by
          simp only [psi, iteratedDeriv_zero, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_one_iff.mpr (by nlinarith)
        have h1y : 1 + |y| ≤ 3 * bSeq m := by
          have : (1 : ℝ) ≤ bSeq m := by linarith [aSeq_ge_four m, aSeq_lt_bSeq m]
          linarith
        have hf := (fEx_abs_bound y).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) h1y 8) (by norm_num))
        calc |psi 0 ((0 - y) / s)| * |fEx y| ≤ 1 * (1025 * (3 * bSeq m) ^ 8) :=
              mul_le_mul hpsi0 hf (abs_nonneg _) zero_le_one
          _ = 1025 * (3 * bSeq m) ^ 8 := one_mul _
      have hint_le := setIntegral_mono_on hh_int.abs.integrableOn
        (integrableOn_const (hs := measure_Icc_lt_top.ne)) measurableSet_Icc hpt
      rw [setIntegral_const, smul_eq_mul,
        Real.volume_real_Icc_of_le (by linarith [bSeq_pos m])] at hint_le
      -- (4 * bSeq m) * 1025 * (3 * bSeq m)^8 / (2 * L_n^12) = 2050 * 3^8 * L_m^144 / L_m^384 ≤ 10000 / L_n^6!
      have hLn_eq : L n = (L m) ^ 32 := by rw [hnm, L_succ]
      have hLm_ge : (2 : ℝ) ^ 32 ≤ L m := L_ge m
      have hfinal : s⁻¹ * ((2 * bSeq m - -(2 * bSeq m)) * (1025 * (3 * bSeq m) ^ 8)) ≤
          10000 / (L n) ^ 6 := by
        rw [hs_eq, hLn_eq]; dsimp only [bSeq]
        have hLHS : (2 * ((L m) ^ 32) ^ 12)⁻¹ *
            ((2 * (L m) ^ 16 - -(2 * (L m) ^ 16)) * (1025 * (3 * (L m) ^ 16) ^ 8)) =
            (2050 * (3 : ℝ) ^ 8) / (L m) ^ 240 := by
          field_simp [(L_pos m).ne']; ring
        rw [hLHS]
        have hRHS : 10000 / ((L m) ^ 32) ^ 6 = 10000 / (L m) ^ 192 := by ring
        rw [hRHS, div_le_div_iff₀ (pow_pos (L_pos m) 240) (pow_pos (L_pos m) 192)]
        have h48 : (3 : ℝ) ^ 8 ≤ (L m) ^ 48 := by
          have h1 : (3 : ℝ) ^ 8 ≤ (2 : ℝ) ^ 32 := by norm_num
          exact h1.trans (hLm_ge.trans (le_self_pow₀ (by linarith) (by norm_num)))
        have h240 : (L m) ^ 240 = (L m) ^ 48 * (L m) ^ 192 := by ring
        rw [h240]
        nlinarith [pow_pos (L_pos m) 192]
      calc (Real.sqrt (4 * Real.pi * t))⁻¹ *
            ∫ y in Icc (-(2 * bSeq m)) (2 * bSeq m), |psi 0 ((0 - y) / s) * h_fn y|
          ≤ s⁻¹ * ((2 * bSeq m - -(2 * bSeq m)) * (1025 * (3 * bSeq m) ^ 8)) :=
            mul_le_mul hinv_s hint_le (integral_nonneg fun _ => abs_nonneg _) (inv_nonneg.mpr hs_pos.le)
        _ ≤ 10000 / (L n) ^ 6 := hfinal
  -- Outer bound on `S_out = {|y| ≥ bSeq n}` (exact same `|v|^{-48}` bound!):
  have houter : |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| *
      (∫ y in S_out, |psi 0 ((0 - y) / s) * h_fn y|) ≤
      20000 * (4 : ℝ) ^ 48 * (B48 + 1) / (L n) ^ 6 := by
    have hcoeff_le1 : |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| ≤ 1 := by
      rw [abs_of_pos (by positivity), coeff_heat1D_eq ht]
      have hs_ge1 : 1 ≤ s := by
        rw [hs_eq]; linarith [one_le_pow₀ (by linarith [L_ge_four n] : (1 : ℝ) ≤ L n) (n := 12)]
      exact inv_le_one_of_one_le₀ (hs_ge1.trans (Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi, ht])))
    obtain ⟨htail_int, htail_le⟩ := integral_tail_inv_pow40 (bSeq_pos n)
    have hpt : ∀ y ∈ S_out, |psi 0 ((0 - y) / s) * h_fn y| ≤
        (20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (|y| ^ 40)⁻¹ := by
      intro y hy
      have hyb : bSeq n ≤ |y| := hy
      have hypos : 0 < |y| := lt_of_lt_of_le (bSeq_pos n) hyb
      have hv_ne : (0 - y) / s ≠ 0 := div_ne_zero (by simp [abs_pos.mp hypos]) hs_pos.ne'
      have hpsi_le : |psi 0 ((0 - y) / s)| ≤ B48 * (4 * (L n) ^ 12) ^ 48 / |y| ^ 48 := by
        have hLpos := L_pos n
        have h1 := hinv48 ((0 - y) / s) hv_ne
        have h2 : |y| / (4 * (L n) ^ 12) ≤ |(0 - y) / s| := by
          rw [zero_sub, abs_div, abs_neg, abs_of_pos hs_pos, hs_eq]
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith [pow_pos hLpos 12]
        have h3 : (|y| / (4 * (L n) ^ 12)) ^ 48 ≤ |(0 - y) / s| ^ 48 :=
          pow_le_pow_left₀ (by positivity) h2 48
        have h4 : B48 / |(0 - y) / s| ^ (2 * 24) ≤ B48 / (|y| / (4 * (L n) ^ 12)) ^ 48 :=
          div_le_div_of_nonneg_left hB48.le (pow_pos (by positivity) 48) (by simpa using h3)
        have h5 : B48 / (|y| / (4 * (L n) ^ 12)) ^ 48 = B48 * (4 * (L n) ^ 12) ^ 48 / |y| ^ 48 := by
          rw [div_pow, div_div_eq_mul_div]
        exact (h1.trans h4).trans_eq h5
      have h1y : 1 + |y| ≤ (5 / 4 : ℝ) * |y| := by
        have hb4 : (4 : ℝ) ≤ bSeq n := by linarith [aSeq_ge_four n, aSeq_lt_bSeq n]
        linarith
      have hy8 : (1 + |y|) ^ 8 ≤ 6 * |y| ^ 8 := by
        calc (1 + |y|) ^ 8 ≤ ((5 / 4 : ℝ) * |y|) ^ 8 := pow_le_pow_left₀ (by positivity) h1y 8
          _ = (5 / 4 : ℝ) ^ 8 * |y| ^ 8 := mul_pow _ _ _
          _ ≤ 6 * |y| ^ 8 := by gcongr; norm_num
      have ht_le_y8 : t ≤ |y| ^ 8 := by
        have h1 : t ≤ (bSeq n) ^ 2 := by
          dsimp only [t, tSeq, bSeq]
          have : (L n) ^ 24 ≤ (L n) ^ 32 := pow_le_pow_right₀ (by linarith [L_ge_four n]) (by norm_num)
          linarith [show ((L n) ^ 16) ^ 2 = (L n) ^ 32 by ring]
        have h2 : (bSeq n) ^ 2 ≤ |y| ^ 2 := pow_le_pow_left₀ (bSeq_pos n).le hyb 2
        have h3 : |y| ^ 2 ≤ |y| ^ 8 := pow_le_pow_right₀ (by linarith [aSeq_ge_four n, aSeq_lt_bSeq n]) (by norm_num)
        linarith
      have hy2_le_y8 : y ^ 2 ≤ |y| ^ 8 := by
        rw [← sq_abs y]
        exact pow_le_pow_right₀ (by linarith [aSeq_ge_four n, aSeq_lt_bSeq n]) (by norm_num)
      have hh_out : |h_fn y| ≤ 20000 * |y| ^ 8 := by
        have hg_le : |gShell n y| ≤ y ^ 2 + 4 * t := by
          dsimp only [gShell]; rw [abs_mul, abs_of_nonneg (chi_nonneg n y)]
          calc chi n y * |y ^ 2 - cSeq n|
              ≤ 1 * (|y ^ 2| + |cSeq n|) := mul_le_mul (chi_le_one n y) (abs_sub _ _) (abs_nonneg _) zero_le_one
            _ = y ^ 2 + cSeq n := by rw [one_mul, abs_of_nonneg (sq_nonneg y), abs_of_nonneg (cSeq_nonneg n)]
            _ ≤ y ^ 2 + 4 * t := by linarith [cSeq_le n]
        calc |h_fn y| ≤ |fEx y| + |gShell n y| := abs_sub _ _
          _ ≤ 1025 * (6 * |y| ^ 8) + (y ^ 2 + 4 * t) := add_le_add ((fEx_abs_bound y).trans (by gcongr)) hg_le
          _ ≤ 20000 * |y| ^ 8 := by linarith
      rw [abs_mul]
      calc |psi 0 ((0 - y) / s)| * |h_fn y|
          ≤ (B48 * (4 * (L n) ^ 12) ^ 48 / |y| ^ 48) * (20000 * |y| ^ 8) :=
            mul_le_mul hpsi_le hh_out (abs_nonneg _) (by have := L_pos n; positivity)
        _ = (20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (|y| ^ 40)⁻¹ := by
            have hyne : |y| ≠ 0 := hypos.ne'
            rw [mul_pow, ← pow_mul]; field_simp [hyne]
    have hLpos := L_pos n
    have hbpos := bSeq_pos n
    have hint_out : ∫ y in S_out, |psi 0 ((0 - y) / s) * h_fn y| ≤
        (20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (bSeq n)⁻¹ ^ 39 := by
      have hle := setIntegral_mono_on hh_int.abs.integrableOn (htail_int.const_mul _)
        hS_out_meas hpt
      rw [integral_const_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left htail_le (by positivity))
    have hpow_out : (L n) ^ 576 * (bSeq n)⁻¹ ^ 39 ≤ 1 / (L n) ^ 6 := by
      dsimp only [bSeq]
      have h1 : (L n) ^ 576 * ((L n) ^ 16)⁻¹ ^ 39 = 1 / (L n) ^ 48 := by
        rw [inv_pow, ← pow_mul]; field_simp [(L_pos n).ne']
      rw [h1]
      exact div_le_div_of_nonneg_left zero_le_one (pow_pos (L_pos n) 6)
        (pow_le_pow_right₀ (by linarith [L_ge_four n]) (by norm_num))
    calc |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| *
          ∫ y in S_out, |psi 0 ((0 - y) / s) * h_fn y|
        ≤ 1 * ((20000 * (4 : ℝ) ^ 48 * B48 * (L n) ^ 576) * (bSeq n)⁻¹ ^ 39) :=
          mul_le_mul hcoeff_le1 hint_out (integral_nonneg fun _ => abs_nonneg _) zero_le_one
      _ = 20000 * (4 : ℝ) ^ 48 * (B48 * ((L n) ^ 576 * (bSeq n)⁻¹ ^ 39)) := by ring
      _ ≤ 20000 * (4 : ℝ) ^ 48 * ((B48 + 1) * (1 / (L n) ^ 6)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (by linarith) hpow_out (by positivity) (by positivity))
            (by positivity)
      _ = 20000 * (4 : ℝ) ^ 48 * (B48 + 1) / (L n) ^ 6 := by ring
  calc |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| * |∫ y : ℝ, psi 0 ((0 - y) / s) * h_fn y|
      ≤ |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| *
        ((∫ y in S_in, |psi 0 ((0 - y) / s) * h_fn y|) +
         (∫ y in S_out, |psi 0 ((0 - y) / s) * h_fn y|)) :=
        mul_le_mul_of_nonneg_left habs_int (abs_nonneg _)
    _ = |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| * (∫ y in S_in, |psi 0 ((0 - y) / s) * h_fn y|) +
        |(4 * Real.pi * t) ^ (-(1 : ℝ) / 2)| * (∫ y in S_out, |psi 0 ((0 - y) / s) * h_fn y|) :=
        mul_add _ _ _
    _ ≤ 10000 / (L n) ^ 6 + 20000 * (4 : ℝ) ^ 48 * (B48 + 1) / (L n) ^ 6 :=
        add_le_add hinner houter
    _ = C / (L n) ^ 6 := by dsimp only [C]; ring

/-- Unified 1D `C_p^∞` convergence: for every `k : ℕ`,
`|iteratedDeriv k (heat1D (tSeq n) fEx - (·^2)) x| ≤ (C_k / L_n^6) * (1 + |x|)^{10}`. -/
private lemma uniform_decay_1D (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ x : ℝ,
      |iteratedDeriv k (fun u => heat1D (tSeq n) fEx u - u ^ 2) x| ≤
        (C / (L n) ^ 6) * (1 + |x|) ^ 10 := by
  obtain ⟨C_lg, hC_lg, hlg⟩ := large_x_decay k
  have hL_pow : ∀ n : ℕ, (L n) ^ 6 ≤ (L n) ^ 32 := fun n =>
    pow_le_pow_right₀ (by linarith [L_ge_four n]) (by norm_num)
  cases k with
  | zero =>
    obtain ⟨C₀, hC₀, h0⟩ := heat1D_fEx_at_zero_decay
    obtain ⟨C₁, hC₁, h1⟩ := small_x_decay_succ 0
    refine ⟨max C_lg (C₀ + C₁), by positivity, fun n x => ?_⟩
    by_cases hx : bSeq n / 2 ≤ |x|
    · have h1' := hlg n x hx
      have h2' : C_lg / (L n) ^ 32 ≤ max C_lg (C₀ + C₁) / (L n) ^ 6 :=
        (div_le_div_of_nonneg_left hC_lg.le (pow_pos (L_pos n) 6) (hL_pow n)).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (pow_pos (L_pos n) 6).le)
      exact h1'.trans (mul_le_mul_of_nonneg_right h2' (by positivity))
    · have hx_le : |x| ≤ bSeq n / 2 := le_of_not_ge hx
      let F : ℝ → ℝ := fun u => heat1D (tSeq n) fEx u - u ^ 2
      have hF_diff : Differentiable ℝ F :=
        ((contDiff_heat1D (tSeq_pos n) fEx_contDiff.continuous (by norm_num) fEx_abs_bound).sub
          (contDiff_id.pow 2)).differentiable (by simp)
      have hmvt : ‖F x - F 0‖ ≤ ((C₁ / (L n) ^ 6) * (1 + |x|)) * ‖x - 0‖ := by
        refine Convex.norm_image_sub_le_of_norm_deriv_le (s := uIcc 0 x)
          (fun u _ => hF_diff u) (fun u hu => ?_) (convex_uIcc 0 x) left_mem_uIcc right_mem_uIcc
        have hu_le : |u| ≤ |x| := by
          rw [mem_uIcc] at hu
          rcases hu with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [abs_of_nonneg h1, abs_of_nonneg (h1.trans h2)]; exact h2
          · rw [abs_of_nonpos h2, abs_of_nonpos (h1.trans h2)]; linarith
        have hd := h1 n u (hu_le.trans hx_le)
        rw [iteratedDeriv_one] at hd
        rw [Real.norm_eq_abs]
        exact hd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
      simp only [iteratedDeriv_zero, Real.norm_eq_abs, sub_zero] at hmvt ⊢
      have hF0 : |F 0| ≤ C₀ / (L n) ^ 6 := by simpa [F] using h0 n
      have hFx : |F x| ≤ (C₀ + C₁) / (L n) ^ 6 * (1 + |x|) ^ 2 := by
        have h1x : 1 ≤ 1 + |x| := by linarith [abs_nonneg x]
        have hx1 : |x| ≤ 1 + |x| := by linarith
        calc |F x| ≤ |F x - F 0| + |F 0| := by
              have : F x = (F x - F 0) + F 0 := by ring
              nth_rw 1 [this]; exact abs_add_le _ _
          _ ≤ (C₁ / (L n) ^ 6) * (1 + |x|) * |x| + C₀ / (L n) ^ 6 := by linarith
          _ ≤ (C₁ / (L n) ^ 6) * (1 + |x|) * (1 + |x|) +
                (C₀ / (L n) ^ 6) * (1 + |x|) ^ 2 := by
              have hA : (C₁ / (L n) ^ 6) * (1 + |x|) * |x| ≤
                  (C₁ / (L n) ^ 6) * (1 + |x|) * (1 + |x|) := by gcongr
              have hB : C₀ / (L n) ^ 6 ≤ (C₀ / (L n) ^ 6) * (1 + |x|) ^ 2 :=
                le_mul_of_one_le_right (by positivity) (one_le_pow₀ h1x)
              linarith
          _ = (C₀ + C₁) / (L n) ^ 6 * (1 + |x|) ^ 2 := by ring
      have hpow210 : (1 + |x|) ^ 2 ≤ (1 + |x|) ^ 10 :=
        pow_le_pow_right₀ (by linarith [abs_nonneg x]) (by norm_num)
      calc |F x| ≤ (C₀ + C₁) / (L n) ^ 6 * (1 + |x|) ^ 2 := hFx
        _ ≤ max C_lg (C₀ + C₁) / (L n) ^ 6 * (1 + |x|) ^ 10 :=
            mul_le_mul (div_le_div_of_nonneg_right (le_max_right _ _) (pow_pos (L_pos n) 6).le)
              hpow210 (by positivity) (by positivity)
  | succ k' =>
    obtain ⟨C_sm, hC_sm, hsm⟩ := small_x_decay_succ k'
    refine ⟨max C_lg C_sm, by positivity, fun n x => ?_⟩
    by_cases hx : bSeq n / 2 ≤ |x|
    · have h1' := hlg n x hx
      have h2' : C_lg / (L n) ^ 32 ≤ max C_lg C_sm / (L n) ^ 6 :=
        (div_le_div_of_nonneg_left hC_lg.le (pow_pos (L_pos n) 6) (hL_pow n)).trans
          (div_le_div_of_nonneg_right (le_max_left _ _) (pow_pos (L_pos n) 6).le)
      exact h1'.trans (mul_le_mul_of_nonneg_right h2' (by positivity))
    · have h1' := hsm n x (le_of_not_ge hx)
      have hpow : 1 + |x| ≤ (1 + |x|) ^ 10 :=
        le_self_pow₀ (by linarith [abs_nonneg x]) (by norm_num)
      exact h1'.trans (mul_le_mul
        (div_le_div_of_nonneg_right (le_max_right _ _) (pow_pos (L_pos n) 6).le)
        hpow (by positivity) (by positivity))

/-! ### Section 5: Transport to `EuclideanSpace ℝ (Fin 1)` and disproof of `OMA.S_mo_489396.main` -/

/-- Canonical linear isometry equivalence `EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ`. -/
private noncomputable def e1 : EuclideanSpace ℝ (Fin 1) ≃ₗᵢ[ℝ] ℝ where
  toFun x := x 0
  invFun r := WithLp.toLp 2 (fun _ : Fin 1 => r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by ext i; fin_cases i; rfl
  right_inv _ := rfl
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
    simp [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
    rfl

private lemma e1_measurePreserving : MeasurePreserving e1 volume volume := by
  have h1 : MeasurePreserving (WithLp.ofLp (p := 2) (V := Fin 1 → ℝ)) volume volume :=
    PiLp.volume_preserving_ofLp (Fin 1)
  have h2 : MeasurePreserving (MeasurableEquiv.funUnique (Fin 1) ℝ) volume volume :=
    MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ
  have hcomp := h2.comp h1
  have hfun : ((⇑(MeasurableEquiv.funUnique (Fin 1) ℝ)) ∘ WithLp.ofLp (p := 2) (V := Fin 1 → ℝ)) =
      ⇑e1 := rfl
  rwa [hfun] at hcomp

private lemma heatSemigroup_comp_e1 (t : ℝ) (g : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    OMA.S_mo_489396.heatSemigroup t (fun y => g (e1 y)) x = heat1D t g (e1 x) := by
  unfold OMA.S_mo_489396.heatSemigroup heat1D
  simp only [Nat.cast_one]
  congr 1
  have hmp := e1_measurePreserving
  have hchg := hmp.integral_comp' (f := e1.toHomeomorph.toMeasurableEquiv)
    (g := fun r : ℝ => Real.exp (-(e1 x - r) ^ 2 / (4 * t)) * g r)
  rw [← hchg]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  have hnorm : ‖x - y‖ = |e1 x - e1 y| := by
    rw [← e1.norm_map, map_sub, Real.norm_eq_abs]
  rw [hnorm, sq_abs]
  rfl

end OMA.P_mo_489396

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_489396.main) := by
  intro hmain
  let F : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => OMA.P_mo_489396.fEx (OMA.P_mo_489396.e1 x)
  let FStar : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (OMA.P_mo_489396.e1 x) ^ 2
  have hF_smooth : OMA.S_mo_489396.IsPolyGrowthSmooth F := by
    refine ⟨OMA.P_mo_489396.fEx_contDiff.comp OMA.P_mo_489396.e1.contDiff, fun k => ?_⟩
    obtain ⟨M, hM, hMb⟩ := OMA.P_mo_489396.fEx_iteratedDeriv_bound k
    refine ⟨M, 8, hM, fun x => ?_⟩
    have h1 : ‖iteratedFDeriv ℝ k F x‖ =
        ‖iteratedFDeriv ℝ k OMA.P_mo_489396.fEx (OMA.P_mo_489396.e1 x)‖ :=
      OMA.P_mo_489396.e1.norm_iteratedFDeriv_comp_right OMA.P_mo_489396.fEx x k
    rw [h1, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hnx : |OMA.P_mo_489396.e1 x| = ‖x‖ := by
      rw [← Real.norm_eq_abs, OMA.P_mo_489396.e1.norm_map]
    rw [← hnx]
    exact hMb (OMA.P_mo_489396.e1 x)
  have hFStar_smooth : OMA.S_mo_489396.IsPolyGrowthSmooth FStar := by
    refine ⟨(contDiff_id.pow 2).comp OMA.P_mo_489396.e1.contDiff, fun k => ?_⟩
    refine ⟨2, 2, by norm_num, fun x => ?_⟩
    have h1 : ‖iteratedFDeriv ℝ k FStar x‖ =
        ‖iteratedFDeriv ℝ k (fun r : ℝ => r ^ 2) (OMA.P_mo_489396.e1 x)‖ :=
      OMA.P_mo_489396.e1.norm_iteratedFDeriv_comp_right (fun r : ℝ => r ^ 2) x k
    rw [h1, norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hnx : |OMA.P_mo_489396.e1 x| = ‖x‖ := by
      rw [← Real.norm_eq_abs, OMA.P_mo_489396.e1.norm_map]
    rw [← hnx]
    set r := OMA.P_mo_489396.e1 x
    have hr1 : (1 : ℝ) ≤ (1 + |r|) ^ 2 := one_le_pow₀ (by linarith [abs_nonneg r])
    have hr2 : |r| ≤ (1 + |r|) ^ 2 :=
      (by linarith : |r| ≤ 1 + |r|).trans (le_self_pow₀ (by linarith [abs_nonneg r]) (by norm_num))
    have hr3 : r ^ 2 ≤ (1 + |r|) ^ 2 := by
      rw [← sq_abs r]; exact pow_le_pow_left₀ (abs_nonneg r) (by linarith) 2
    match k with
    | 0 => simp; linarith
    | 1 =>
      have hd : deriv (fun u : ℝ => u ^ 2) r = 2 * r := by simp
      rw [iteratedDeriv_one, hd, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    | 2 =>
      have h1' : deriv (fun u : ℝ => u ^ 2) = fun u => 2 * u := by ext u; simp
      have h2' : deriv (fun u : ℝ => 2 * u) r = 2 := by simp
      rw [iteratedDeriv_succ, iteratedDeriv_one, h1', h2', abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    | m + 3 =>
      have h1' : deriv (fun u : ℝ => u ^ 2) = fun u => 2 * u := by ext u; simp
      have h2' : deriv (fun u : ℝ => 2 * u) = fun _ => (2 : ℝ) := by ext u; simp
      have h3' : deriv (fun _ : ℝ => (2 : ℝ)) = fun _ => (0 : ℝ) := by
        ext u; exact deriv_const u (2 : ℝ)
      rw [iteratedDeriv_succ', iteratedDeriv_succ', iteratedDeriv_succ', h1', h2', h3',
        iteratedDeriv_const]
      simp; positivity
  have hconv : OMA.S_mo_489396.TendstoInCpInfty
      (fun n => OMA.S_mo_489396.heatSemigroup (OMA.P_mo_489396.tSeq n) F) FStar := by
    intro k
    obtain ⟨C, hC, hdec⟩ := OMA.P_mo_489396.uniform_decay_1D k
    refine ⟨10, fun ε hε => ?_⟩
    have hlim : Tendsto (fun n => C / (OMA.P_mo_489396.L n) ^ 6) atTop (𝓝 0) := by
      have hpow : Tendsto (fun n => (OMA.P_mo_489396.L n) ^ 6) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 6 ≠ 0)).comp OMA.P_mo_489396.tendsto_L_atTop
      simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp hpow).const_mul C
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim ε hε
    refine ⟨M, fun n hn x => ?_⟩
    have hfun : (fun z : EuclideanSpace ℝ (Fin 1) =>
        OMA.S_mo_489396.heatSemigroup (OMA.P_mo_489396.tSeq n) F z - FStar z) =
        (fun u => OMA.P_mo_489396.heat1D (OMA.P_mo_489396.tSeq n) OMA.P_mo_489396.fEx u - u ^ 2) ∘
          ⇑OMA.P_mo_489396.e1 := by
      ext z
      exact congrArg (· - FStar z) (OMA.P_mo_489396.heatSemigroup_comp_e1 _ _ z)
    rw [hfun,
      OMA.P_mo_489396.e1.norm_iteratedFDeriv_comp_right
        (fun u => OMA.P_mo_489396.heat1D (OMA.P_mo_489396.tSeq n) OMA.P_mo_489396.fEx u - u ^ 2) x k,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
    have hnx : |OMA.P_mo_489396.e1 x| = ‖x‖ := by
      rw [← Real.norm_eq_abs, OMA.P_mo_489396.e1.norm_map]
    rw [← hnx]
    have hCε : C / (OMA.P_mo_489396.L n) ^ 6 ≤ ε := by
      have := hM n hn
      have hLpos := OMA.P_mo_489396.L_pos n
      rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)] at this
      exact this.le
    exact (hdec n (OMA.P_mo_489396.e1 x)).trans (mul_le_mul_of_nonneg_right hCε (by positivity))
  have hharm := hmain 1 le_rfl F FStar hF_smooth hFStar_smooth
    OMA.P_mo_489396.tSeq OMA.P_mo_489396.tSeq_strictMono OMA.P_mo_489396.tSeq_pos
    OMA.P_mo_489396.tendsto_tSeq_atTop hconv 0
  have hlap : OMA.S_mo_489396.laplacian FStar 0 = 2 := by
    unfold OMA.S_mo_489396.laplacian
    rw [Fin.sum_univ_one]
    have he1_single : OMA.P_mo_489396.e1 (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) = 1 := by
      change (EuclideanSpace.single (0 : Fin 1) (1 : ℝ)) 0 = 1
      simp
    have hfun : (fun s : ℝ => FStar (0 + s • EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) =
        fun s : ℝ => s ^ 2 := by
      ext s
      simp [FStar, he1_single]
    have h1' : deriv (fun u : ℝ => u ^ 2) = fun u => 2 * u := by ext u; simp
    have h2' : deriv (fun u : ℝ => 2 * u) 0 = 2 := by simp
    rw [hfun, iteratedDeriv_succ, iteratedDeriv_one, h1', h2']
  linarith

