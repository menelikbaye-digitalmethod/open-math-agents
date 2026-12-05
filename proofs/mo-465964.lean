import OMAStatements.S_mo_465964
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod

open OMA.S_mo_465964 MeasureTheory

/-! ### Helper definitions and elementary trigonometric facts -/

private noncomputable def φ (x : ℝ) : ℝ :=
  Real.cos x / Real.sqrt (1 + Real.cos x ^ 2)

private noncomputable def maxCoord (x y : ℝ) : ℝ :=
  max (max (Real.sin y * |Real.cos x|) (Real.sin y * |Real.sin x|)) |Real.cos y|

private noncomputable def innerInt (κ x : ℝ) : ℝ :=
  ∫ y in (0 : ℝ)..Real.pi, Real.sin y * Real.exp (κ * maxCoord x y)

private noncomputable def pieceA (κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 4), ∫ u in φ x..(1 : ℝ), Real.exp (κ * u)

private noncomputable def pieceB (κ : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..(Real.pi / 4),
    ∫ y in Real.arctan (1 / Real.cos x)..(Real.pi / 2),
      Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))

private lemma continuous_phi : Continuous φ :=
  Real.continuous_cos.div (Real.continuous_sqrt.comp (by fun_prop))
    (fun x => (Real.sqrt_pos.mpr (by positivity)).ne')

private lemma inv_sqrt_two_eq : 1 / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  rw [div_eq_div_iff (by positivity) (by norm_num)]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private lemma inv_sqrt_two_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma inv_sqrt_three_sq : (1 / Real.sqrt 3) ^ 2 = 1 / 3 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

private lemma inv_sqrt_three_lt_inv_sqrt_two : 1 / Real.sqrt 3 < 1 / Real.sqrt 2 :=
  one_div_lt_one_div_of_lt (by positivity) (Real.sqrt_lt_sqrt (by norm_num) (by norm_num))

private lemma inv_sqrt_two_lt_one : 1 / Real.sqrt 2 < (1 : ℝ) := by
  rw [div_lt_one (by positivity)]
  have : (1 : ℝ) < Real.sqrt 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
  nlinarith [Real.sqrt_nonneg 2]

private lemma arcsin_half : Real.arcsin (1 / 2) = Real.pi / 6 := by
  rw [← Real.sin_pi_div_six,
    Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])]

private lemma arccos_inv_sqrt_two : Real.arccos (1 / Real.sqrt 2) = Real.pi / 4 := by
  rw [inv_sqrt_two_eq, ← Real.cos_pi_div_four,
    Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]

private lemma cos_ge_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    1 / Real.sqrt 2 ≤ Real.cos x := by
  have hle : Real.cos (Real.pi / 4) ≤ Real.cos x :=
    Real.antitoneOn_cos ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
  rw [Real.cos_pi_div_four] at hle
  linarith [inv_sqrt_two_eq]

private lemma cos_pos_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    0 < Real.cos x :=
  lt_of_lt_of_le (by positivity) (cos_ge_inv_sqrt_two hx)

private lemma sin_nonneg_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    0 ≤ Real.sin x :=
  Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))

private lemma sin_le_cos_of_Icc {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    Real.sin x ≤ Real.cos x := by
  rw [← Real.cos_pi_div_two_sub]
  exact Real.antitoneOn_cos
    ⟨hx.1, hx.2.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith [hx.2, Real.pi_pos], by linarith [hx.1, Real.pi_pos]⟩
    (by linarith [hx.2])

private lemma cos_gt_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)) :
    1 / Real.sqrt 2 < Real.cos x := by
  have hlt : Real.cos (Real.pi / 4) < Real.cos x :=
    Real.strictAntiOn_cos ⟨hx.1.le, hx.2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
  rw [Real.cos_pi_div_four] at hlt
  linarith [inv_sqrt_two_eq]

private lemma cos_lt_one_of_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)) :
    Real.cos x < 1 := by
  have hlt : Real.cos x < Real.cos 0 :=
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨hx.1.le, hx.2.le.trans (by linarith [Real.pi_pos])⟩ hx.1
  simpa using hlt

private lemma phi_ge_inv_sqrt_three {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    1 / Real.sqrt 3 ≤ φ x := by
  have hc : 1 / Real.sqrt 2 ≤ Real.cos x := cos_ge_inv_sqrt_two hx
  have hc0 : 0 < Real.cos x := cos_pos_of_Icc hx
  have h12 : (1 : ℝ) / 2 ≤ Real.cos x ^ 2 := by
    have : (1 / Real.sqrt 2) ^ 2 ≤ Real.cos x ^ 2 := by
      nlinarith [show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  rw [φ, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← Real.sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ Real.sqrt 3)),
    mul_pow, Real.sq_sqrt (by norm_num)]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma phi_le_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    φ x ≤ 1 / Real.sqrt 2 := by
  have hc0 : 0 < Real.cos x := cos_pos_of_Icc hx
  have hc1 : Real.cos x ≤ 1 := Real.cos_le_one x
  rw [φ, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← Real.sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ Real.sqrt 2)),
    mul_pow, Real.sq_sqrt (by norm_num)]
  exact Real.sqrt_le_sqrt (by nlinarith)

private lemma phi_lt_inv_sqrt_two {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)) :
    φ x < 1 / Real.sqrt 2 := by
  have hc0 : 0 < Real.cos x := cos_pos_of_Icc ⟨hx.1.le, hx.2.le⟩
  have hc1 : Real.cos x < 1 := cos_lt_one_of_Ioo hx
  rw [φ, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← Real.sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ Real.sqrt 2)),
    mul_pow, Real.sq_sqrt (by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)

private lemma phi_gt_inv_sqrt_three {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)) :
    1 / Real.sqrt 3 < φ x := by
  have hc : 1 / Real.sqrt 2 < Real.cos x := cos_gt_inv_sqrt_two hx
  have hc0 : 0 < Real.cos x := cos_pos_of_Icc ⟨hx.1.le, hx.2.le⟩
  have h12 : (1 : ℝ) / 2 < Real.cos x ^ 2 := by
    have : (1 / Real.sqrt 2) ^ 2 < Real.cos x ^ 2 := by
      nlinarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  rw [φ, div_lt_div_iff₀ (by positivity) (by positivity), one_mul]
  rw [← Real.sqrt_sq (mul_nonneg hc0.le (by positivity : (0 : ℝ) ≤ Real.sqrt 3)),
    mul_pow, Real.sq_sqrt (by norm_num)]
  exact Real.sqrt_lt_sqrt (by positivity) (by linarith)

private lemma phi_lt_one {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) : φ x < 1 :=
  (phi_le_inv_sqrt_two hx).trans_lt inv_sqrt_two_lt_one

private lemma phi_pos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) : 0 < φ x :=
  lt_of_lt_of_le (by positivity) (phi_ge_inv_sqrt_three hx)

private lemma sqrt_one_add_inv_cos_sq {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    Real.sqrt (1 + (1 / Real.cos x) ^ 2) = Real.sqrt (1 + Real.cos x ^ 2) / Real.cos x := by
  have hc : 0 < Real.cos x := cos_pos_of_Icc hx
  rw [eq_div_iff hc.ne', ← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hc.le),
    mul_pow, Real.sq_sqrt (by positivity)]
  congr 1
  field_simp [hc.ne']
  ring

private lemma cos_arctan_inv_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    Real.cos (Real.arctan (1 / Real.cos x)) = φ x := by
  rw [Real.cos_arctan, sqrt_one_add_inv_cos_sq hx, one_div_div, φ]

private lemma sin_arctan_inv_cos {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    Real.sin (Real.arctan (1 / Real.cos x)) = 1 / Real.sqrt (1 + Real.cos x ^ 2) := by
  have hc : 0 < Real.cos x := cos_pos_of_Icc hx
  rw [Real.sin_arctan, sqrt_one_add_inv_cos_sq hx]
  field_simp [hc.ne']

private lemma arctan_inv_cos_mem_Ioo {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    Real.arctan (1 / Real.cos x) ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := by
  have hc : 0 < Real.cos x := cos_pos_of_Icc hx
  refine ⟨?_, (Real.arctan_mem_Ioo _).2⟩
  rw [← Real.arctan_zero]
  exact Real.arctan_strictMono (by positivity)

/-! ### Part 1: Exact boundary curve on `I₁ = (0, π/4) × (0, π/2)` -/

private lemma part1 :
    ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4), ∀ y ∈ Set.Ioo (0 : ℝ) (Real.pi / 2),
      Real.sin y * |Real.sin x| ≤ Real.sin y * |Real.cos x| ∧
      (Real.cos y ≥ Real.sin y * Real.cos x ↔ y ≤ Real.arctan (1 / Real.cos x)) ∧
      Real.arctan (1 / Real.cos x) = Real.pi / 2 - Real.arctan (Real.cos x) := by
  intro x hx y hy
  have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hx.1.le, hx.2.le⟩
  have hcx : 0 < Real.cos x := cos_pos_of_Icc hx'
  have hsx : 0 ≤ Real.sin x := sin_nonneg_of_Icc hx'
  have hsy : 0 < Real.sin y := Real.sin_pos_of_pos_of_lt_pi hy.1 (hy.2.trans (by linarith [Real.pi_pos]))
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [abs_of_nonneg hsx, abs_of_pos hcx]
    exact mul_le_mul_of_nonneg_left (sin_le_cos_of_Icc hx') hsy.le
  · have htan_iff : Real.cos y ≥ Real.sin y * Real.cos x ↔ Real.tan y ≤ 1 / Real.cos x := by
      rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcy hcx, one_mul]
    rw [htan_iff]
    constructor
    · intro hle
      have h1 := Real.arctan_strictMono.monotone hle
      rwa [Real.arctan_tan (by linarith [hy.1, Real.pi_pos]) hy.2] at h1
    · intro hle
      have h1 := Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [hy.1, Real.pi_pos], hy.2⟩
        (Real.arctan_mem_Ioo _) hle
      rwa [Real.tan_arctan] at h1
  · rw [one_div, Real.arctan_inv_of_pos hcx]

/-! ### Shared continuity and measure helpers -/

private lemma continuous_maxCoord (x : ℝ) : Continuous (fun y => maxCoord x y) := by
  unfold maxCoord; fun_prop

private lemma continuous_innerInt (κ : ℝ) : Continuous (innerInt κ) := by
  unfold innerInt
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun x y => Real.sin y * Real.exp (κ * maxCoord x y)) ?_ 0 Real.pi
  unfold maxCoord; fun_prop

private lemma continuousOn_pieceA_integrand (κ : ℝ) :
    ContinuousOn (fun x => ∫ u in φ x..(1 : ℝ), Real.exp (κ * u))
      (Set.Icc 0 (Real.pi / 4)) := by
  have hcont_exp : Continuous (fun u : ℝ => Real.exp (κ * u)) := by fun_prop
  have hF : Continuous (fun a : ℝ => ∫ u in a..(1 : ℝ), Real.exp (κ * u)) := by
    have h1 : ∀ a : ℝ, ∫ u in a..(1 : ℝ), Real.exp (κ * u) =
        (∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (κ * u)) - ∫ u in (0 : ℝ)..a, Real.exp (κ * u) :=
      fun a => by
        linarith [intervalIntegral.integral_add_adjacent_intervals
          (hcont_exp.intervalIntegrable (μ := volume) 0 a)
          (hcont_exp.intervalIntegrable (μ := volume) a 1)]
    have heq : (fun a : ℝ => ∫ u in a..(1 : ℝ), Real.exp (κ * u)) =
        fun a => (∫ u in (0 : ℝ)..(1 : ℝ), Real.exp (κ * u)) - ∫ u in (0 : ℝ)..a, Real.exp (κ * u) :=
      funext h1
    rw [heq]
    exact continuous_const.sub
      (intervalIntegral.continuous_primitive (fun a b => hcont_exp.intervalIntegrable a b) 0)
  exact hF.comp_continuousOn continuous_phi.continuousOn

private lemma continuousOn_pieceB_integrand (κ : ℝ) :
    ContinuousOn
      (fun x => ∫ y in Real.arctan (1 / Real.cos x)..(Real.pi / 2),
        Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x)))
      (Set.Icc 0 (Real.pi / 4)) := by
  have hsub : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      (∫ y in Real.arctan (1 / Real.cos x)..(Real.pi / 2),
        Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) =
      (∫ y in (0 : ℝ)..(Real.pi / 2), Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) -
      (∫ y in (0 : ℝ)..(Real.arctan (1 / Real.cos x)),
        Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) := by
    intro x _
    have hc : Continuous (fun y => Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) := by
      fun_prop
    linarith [intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable (μ := volume) 0 (Real.arctan (1 / Real.cos x)))
      (hc.intervalIntegrable (μ := volume) (Real.arctan (1 / Real.cos x)) (Real.pi / 2))]
  refine ContinuousOn.congr ?_ hsub
  have h1 : Continuous (fun x => ∫ y in (0 : ℝ)..(Real.pi / 2),
      Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun x y => Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x)))
      (by fun_prop) 0 (Real.pi / 2)
  have h2 : Continuous (fun p : ℝ × ℝ => ∫ y in (0 : ℝ)..p.2,
      Real.sin y * Real.exp (κ * (Real.sin y * Real.cos p.1))) :=
    intervalIntegral.continuous_parametric_primitive_of_continuous
      (f := fun x y => Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) (a₀ := 0)
      (by fun_prop)
  have h3 : ContinuousOn (fun x => (x, Real.arctan (1 / Real.cos x))) (Set.Icc 0 (Real.pi / 4)) :=
    continuousOn_id.prodMk (Real.continuous_arctan.comp_continuousOn
      (continuousOn_const.div Real.continuous_cos.continuousOn
        (fun x hx => (cos_pos_of_Icc hx).ne')))
  exact h1.continuousOn.sub (h2.comp_continuousOn h3)

private lemma ae_eq_Ioo_split :
    (Set.Ioo (1 / Real.sqrt 3) (1 : ℝ) : Set ℝ) =ᵐ[(volume : Measure ℝ)]
      (Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2) ∪ Set.Ioo (1 / Real.sqrt 2) 1 : Set ℝ) := by
  have hdiff : Set.Ioo (1 / Real.sqrt 3) (1 : ℝ) \
      (Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2) ∪ Set.Ioo (1 / Real.sqrt 2) 1) =
      {1 / Real.sqrt 2} := by
    ext u
    simp only [Set.mem_sdiff, Set.mem_Ioo, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      push Not at hnot
      refine le_antisymm ?_ (hnot.1 h1)
      by_contra hlt
      push Not at hlt
      linarith [hnot.2 hlt]
    · rintro rfl
      exact ⟨⟨inv_sqrt_three_lt_inv_sqrt_two, inv_sqrt_two_lt_one⟩, by simp⟩
  have hsub : (Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2) ∪ Set.Ioo (1 / Real.sqrt 2) 1) ⊆
      Set.Ioo (1 / Real.sqrt 3) 1 := by
    rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact ⟨h1, h2.trans inv_sqrt_two_lt_one⟩
    · exact ⟨inv_sqrt_three_lt_inv_sqrt_two.trans h1, h2⟩
  refine MeasureTheory.ae_eq_set.mpr ⟨?_, ?_⟩
  · rw [hdiff]; simp
  · rw [Set.sdiff_eq_empty.mpr hsub]; simp

private lemma continuousOn_low_slice (κ : ℝ) :
    ContinuousOn
      (fun u => (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u))
      (Set.Icc (1 / Real.sqrt 3) (1 / Real.sqrt 2)) := by
  refine (continuousOn_const.sub ?_).mul (by fun_prop)
  refine Real.continuous_arccos.comp_continuousOn ?_
  refine continuousOn_id.div (Real.continuous_sqrt.comp_continuousOn (by fun_prop)) ?_
  intro u hu
  have hu0 : 0 ≤ u := le_trans (by positivity) hu.1
  have hu2 : u ^ 2 ≤ 1 / 2 := by
    have : u ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) ≤ 1 / Real.sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  exact (Real.sqrt_pos.mpr (by linarith)).ne'

private lemma ofReal_intervalIntegral_eq_lintegral_Ioo {a b : ℝ} (hab : a ≤ b)
    {f : ℝ → ℝ} (hf_nonneg : ∀ x ∈ Set.Ioo a b, 0 ≤ f x)
    (hf_int : IntervalIntegrable f volume a b) :
    ENNReal.ofReal (∫ x in a..b, f x) = ∫⁻ x in Set.Ioo a b, ENNReal.ofReal (f x) := by
  rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have h2 : IntegrableOn f (Set.Ioo a b) volume := hf_int.1.mono_set Set.Ioo_subset_Ioc_self
  rw [MeasureTheory.ofReal_integral_eq_lintegral_ofReal h2]
  exact (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall hf_nonneg)

/-! ### Part 2 Step 1: Reduction of `expTrigIntegral κ` to `16 * (pieceA κ + pieceB κ)` -/

private lemma innerInt_eq_two_mul_half (κ x : ℝ) :
    innerInt κ x = 2 * ∫ y in (0 : ℝ)..(Real.pi / 2), Real.sin y * Real.exp (κ * maxCoord x y) := by
  have hcont : Continuous (fun y => Real.sin y * Real.exp (κ * maxCoord x y)) :=
    Real.continuous_sin.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_maxCoord x)))
  rw [innerInt, ← intervalIntegral.integral_add_adjacent_intervals
    (b := Real.pi / 2) (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
  have hsym : ∫ y in (Real.pi / 2)..Real.pi, Real.sin y * Real.exp (κ * maxCoord x y) =
      ∫ y in (0 : ℝ)..(Real.pi / 2), Real.sin y * Real.exp (κ * maxCoord x y) := by
    have hcomp := intervalIntegral.integral_comp_sub_left
      (fun y => Real.sin y * Real.exp (κ * maxCoord x y)) Real.pi (a := Real.pi / 2) (b := Real.pi)
    have h1 : Real.pi - Real.pi = 0 := sub_self Real.pi
    have h2 : Real.pi - Real.pi / 2 = Real.pi / 2 := by ring
    rw [h1, h2] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr fun y _ => ?_
    simp [maxCoord, Real.sin_pi_sub, Real.cos_pi_sub]
  rw [hsym]; ring

private lemma innerInt_add_pi_div_two (κ x : ℝ) :
    innerInt κ (x + Real.pi / 2) = innerInt κ x := by
  unfold innerInt
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [maxCoord, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two, abs_neg]
  rw [max_comm (Real.sin y * |Real.sin x|) (Real.sin y * |Real.cos x|)]

private lemma innerInt_pi_div_two_sub (κ x : ℝ) :
    innerInt κ (Real.pi / 2 - x) = innerInt κ x := by
  unfold innerInt
  refine intervalIntegral.integral_congr fun y _ => ?_
  simp only [maxCoord, Real.cos_pi_div_two_sub, Real.sin_pi_div_two_sub]
  rw [max_comm (Real.sin y * |Real.sin x|) (Real.sin y * |Real.cos x|)]

private lemma expTrigIntegral_eq_sixteen (κ : ℝ) :
    expTrigIntegral κ =
      16 * ∫ x in (0 : ℝ)..(Real.pi / 4),
        ∫ y in (0 : ℝ)..(Real.pi / 2), Real.sin y * Real.exp (κ * maxCoord x y) := by
  have hcont := continuous_innerInt κ
  have hq1 : ∫ x in (Real.pi / 2)..Real.pi, innerInt κ x =
      ∫ x in (0 : ℝ)..(Real.pi / 2), innerInt κ x := by
    have h := intervalIntegral.integral_comp_add_right (innerInt κ) (Real.pi / 2)
      (a := 0) (b := Real.pi / 2)
    simp only [zero_add, add_halves, innerInt_add_pi_div_two] at h
    exact h.symm
  have hq2 : ∫ x in Real.pi..(3 * Real.pi / 2), innerInt κ x =
      ∫ x in (0 : ℝ)..(Real.pi / 2), innerInt κ x := by
    have h := intervalIntegral.integral_comp_add_right (innerInt κ) (Real.pi / 2)
      (a := Real.pi / 2) (b := Real.pi)
    have ha : Real.pi / 2 + Real.pi / 2 = Real.pi := by ring
    have hb : Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by ring
    rw [ha, hb] at h
    simp only [innerInt_add_pi_div_two] at h
    rw [← h, hq1]
  have hq3 : ∫ x in (3 * Real.pi / 2)..(2 * Real.pi), innerInt κ x =
      ∫ x in (0 : ℝ)..(Real.pi / 2), innerInt κ x := by
    have h := intervalIntegral.integral_comp_add_right (innerInt κ) (Real.pi / 2)
      (a := Real.pi) (b := 3 * Real.pi / 2)
    have ha : Real.pi + Real.pi / 2 = 3 * Real.pi / 2 := by ring
    have hb : 3 * Real.pi / 2 + Real.pi / 2 = 2 * Real.pi := by ring
    rw [ha, hb] at h
    simp only [innerInt_add_pi_div_two] at h
    rw [← h, hq2]
  have h4 : expTrigIntegral κ = 4 * ∫ x in (0 : ℝ)..(Real.pi / 2), innerInt κ x := by
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := Real.pi) (c := 2 * Real.pi)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (a := 0) (b := Real.pi / 2) (c := Real.pi)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    have hsplit3 := intervalIntegral.integral_add_adjacent_intervals
      (a := Real.pi) (b := 3 * Real.pi / 2) (c := 2 * Real.pi)
      (hcont.intervalIntegrable (μ := volume) _ _) (hcont.intervalIntegrable (μ := volume) _ _)
    change ∫ x in (0 : ℝ)..(2 * Real.pi), innerInt κ x = _
    linarith [hsplit1, hsplit2, hsplit3, hq1, hq2, hq3]
  have h2 : ∫ x in (0 : ℝ)..(Real.pi / 2), innerInt κ x =
      2 * ∫ x in (0 : ℝ)..(Real.pi / 4), innerInt κ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := Real.pi / 4)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have href : ∫ x in (Real.pi / 4)..(Real.pi / 2), innerInt κ x =
        ∫ x in (0 : ℝ)..(Real.pi / 4), innerInt κ x := by
      have h := intervalIntegral.integral_comp_sub_left (innerInt κ) (Real.pi / 2)
        (a := Real.pi / 4) (b := Real.pi / 2)
      have ha : Real.pi / 2 - Real.pi / 2 = 0 := sub_self _
      have hb : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      rw [ha, hb] at h
      simp only [innerInt_pi_div_two_sub] at h
      exact h
    rw [href]; ring
  rw [h4, h2]
  have hmul : ∫ x in (0 : ℝ)..(Real.pi / 4), innerInt κ x =
      2 * ∫ x in (0 : ℝ)..(Real.pi / 4),
        ∫ y in (0 : ℝ)..(Real.pi / 2), Real.sin y * Real.exp (κ * maxCoord x y) := by
    simp_rw [innerInt_eq_two_mul_half, intervalIntegral.integral_const_mul]
  rw [hmul]; ring

private lemma inner_pieceA_sub (κ : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    ∫ y in (0 : ℝ)..(Real.arctan (1 / Real.cos x)),
      Real.sin y * Real.exp (κ * Real.cos y) =
    ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) := by
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (a := 0) (b := Real.arctan (1 / Real.cos x))
    (f := Real.cos) (f' := fun y => -Real.sin y)
    (g := fun u => -Real.exp (κ * u))
    (fun y _ => Real.hasDerivAt_cos y)
    (Real.continuous_sin.neg.continuousOn)
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).neg.continuousOn)
  have hsub' : ∫ y in (0 : ℝ)..(Real.arctan (1 / Real.cos x)),
      Real.sin y * Real.exp (κ * Real.cos y) =
      ∫ u in (1 : ℝ)..(φ x), -Real.exp (κ * u) := by
    have h := hsub
    simp only [Real.cos_zero, cos_arctan_inv_cos hx] at h
    rw [← h]
    refine intervalIntegral.integral_congr fun y _ => ?_
    dsimp [Function.comp]
    ring
  rw [hsub', intervalIntegral.integral_neg, intervalIntegral.integral_symm (φ x) 1, neg_neg]

private lemma expTrigIntegral_eq_sixteen_add (κ : ℝ) :
    expTrigIntegral κ = 16 * (pieceA κ + pieceB κ) := by
  rw [expTrigIntegral_eq_sixteen]
  have hsplit : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      ∫ y in (0 : ℝ)..(Real.pi / 2), Real.sin y * Real.exp (κ * maxCoord x y) =
      (∫ u in φ x..(1 : ℝ), Real.exp (κ * u)) +
      (∫ y in Real.arctan (1 / Real.cos x)..(Real.pi / 2),
        Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) := by
    intro x hx
    set y₀ := Real.arctan (1 / Real.cos x)
    have hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := arctan_inv_cos_mem_Ioo hx
    have hcont : Continuous (fun y => Real.sin y * Real.exp (κ * maxCoord x y)) :=
      Real.continuous_sin.mul (Real.continuous_exp.comp (continuous_const.mul (continuous_maxCoord x)))
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := y₀)
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have hcx : 0 < Real.cos x := cos_pos_of_Icc hx
    have hsx : 0 ≤ Real.sin x := sin_nonneg_of_Icc hx
    have hlow : ∫ y in (0 : ℝ)..y₀, Real.sin y * Real.exp (κ * maxCoord x y) =
        ∫ y in (0 : ℝ)..y₀, Real.sin y * Real.exp (κ * Real.cos y) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hy₀.1.le] at hy
      have hsy : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi hy.1 (hy.2.trans (hy₀.2.le.trans (by linarith [Real.pi_pos])))
      have hcy : 0 ≤ Real.cos y :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans hy₀.2.le⟩
      have hcy_pos : 0 < Real.cos y :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans_lt hy₀.2⟩
      have htan : Real.tan y ≤ 1 / Real.cos x := by
        have h1 := Real.strictMonoOn_tan.monotoneOn
          ⟨by linarith [hy.1, Real.pi_pos], hy.2.trans_lt hy₀.2⟩
          (Real.arctan_mem_Ioo _) hy.2
        rwa [Real.tan_arctan] at h1
      have hle1 : Real.sin y * Real.cos x ≤ Real.cos y := by
        rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcy_pos hcx, one_mul] at htan
        exact htan
      have hM : maxCoord x y = Real.cos y := by
        unfold maxCoord
        rw [abs_of_pos hcx, abs_of_nonneg hsx, abs_of_nonneg hcy,
          max_eq_left (mul_le_mul_of_nonneg_left (sin_le_cos_of_Icc hx) hsy),
          max_eq_right hle1]
      rw [hM]
    have hhigh : ∫ y in y₀..(Real.pi / 2), Real.sin y * Real.exp (κ * maxCoord x y) =
        ∫ y in y₀..(Real.pi / 2), Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x)) := by
      refine intervalIntegral.integral_congr fun y hy => ?_
      rw [Set.uIcc_of_le hy₀.2.le] at hy
      have hsy : 0 ≤ Real.sin y :=
        Real.sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1) (hy.2.trans (by linarith [Real.pi_pos]))
      have hcy : 0 ≤ Real.cos y :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hy₀.1, hy.1, Real.pi_pos], hy.2⟩
      have hle2 : Real.cos y ≤ Real.sin y * Real.cos x := by
        rcases eq_or_lt_of_le hy.2 with rfl | hylt
        · simp [Real.cos_pi_div_two, Real.sin_pi_div_two, hcx.le]
        · have hcy_pos : 0 < Real.cos y :=
            Real.cos_pos_of_mem_Ioo ⟨by linarith [hy₀.1, hy.1, Real.pi_pos], hylt⟩
          have htan : 1 / Real.cos x ≤ Real.tan y := by
            have h1 := Real.strictMonoOn_tan.monotoneOn
              (Real.arctan_mem_Ioo _) ⟨by linarith [hy₀.1, hy.1, Real.pi_pos], hylt⟩ hy.1
            rwa [Real.tan_arctan] at h1
          rw [Real.tan_eq_sin_div_cos, div_le_div_iff₀ hcx hcy_pos, one_mul] at htan
          exact htan
      have hM : maxCoord x y = Real.sin y * Real.cos x := by
        unfold maxCoord
        rw [abs_of_pos hcx, abs_of_nonneg hsx, abs_of_nonneg hcy,
          max_eq_left (mul_le_mul_of_nonneg_left (sin_le_cos_of_Icc hx) hsy),
          max_eq_left hle2]
      rw [hM]
    rw [hlow, inner_pieceA_sub κ hx, hhigh]
  have hcongr : ∫ x in (0 : ℝ)..(Real.pi / 4),
      ∫ y in (0 : ℝ)..(Real.pi / 2), Real.sin y * Real.exp (κ * maxCoord x y) =
      ∫ x in (0 : ℝ)..(Real.pi / 4),
        ((∫ u in φ x..(1 : ℝ), Real.exp (κ * u)) +
        (∫ y in Real.arctan (1 / Real.cos x)..(Real.pi / 2),
          Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x)))) := by
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hx
    exact hsplit x hx
  rw [hcongr, intervalIntegral.integral_add
    ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc (by positivity))
    ((continuousOn_pieceB_integrand κ).intervalIntegrable_of_Icc (by positivity))]
  rfl

/-! ### Part 2 Step 2 & Part 3: Fubini `u`-slice for `pieceA` and `pieceB = 2 * pieceA` -/

private lemma phi_lt_iff {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4))
    (hu : u ∈ Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2)) :
    φ x < u ↔ Real.arccos (u / Real.sqrt (1 - u ^ 2)) < x := by
  have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hx.1.le, hx.2.le⟩
  have hcx : 0 < Real.cos x := cos_pos_of_Icc hx'
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu2 : u ^ 2 < 1 / 2 := by
    have : u ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  have h1u2 : 0 < 1 - u ^ 2 := by linarith
  have hratio_lt1 : u / Real.sqrt (1 - u ^ 2) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr h1u2)]
    have hsq : u ^ 2 < Real.sqrt (1 - u ^ 2) ^ 2 := by rw [Real.sq_sqrt h1u2.le]; linarith
    nlinarith [Real.sqrt_nonneg (1 - u ^ 2), hu0]
  have hratio_pos : 0 < u / Real.sqrt (1 - u ^ 2) := div_pos hu0 (Real.sqrt_pos.mpr h1u2)
  have h1 : φ x < u ↔ Real.cos x < u / Real.sqrt (1 - u ^ 2) := by
    rw [φ, div_lt_iff₀ (by positivity), lt_div_iff₀ (Real.sqrt_pos.mpr h1u2)]
    constructor
    · intro h
      have hsq : Real.cos x ^ 2 < (u * Real.sqrt (1 + Real.cos x ^ 2)) ^ 2 := by
        nlinarith [hcx, mul_pos hu0 (Real.sqrt_pos.mpr (by positivity : 0 < 1 + Real.cos x ^ 2))]
      rw [mul_pow, Real.sq_sqrt (by positivity)] at hsq
      have hsq' : (Real.cos x * Real.sqrt (1 - u ^ 2)) ^ 2 < u ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1u2.le]; linarith
      nlinarith [mul_pos hcx (Real.sqrt_pos.mpr h1u2), hu0]
    · intro h
      have hsq : (Real.cos x * Real.sqrt (1 - u ^ 2)) ^ 2 < u ^ 2 := by
        nlinarith [mul_pos hcx (Real.sqrt_pos.mpr h1u2), hu0]
      rw [mul_pow, Real.sq_sqrt h1u2.le] at hsq
      have hsq' : Real.cos x ^ 2 < (u * Real.sqrt (1 + Real.cos x ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity)]; linarith
      nlinarith [hcx, mul_pos hu0 (Real.sqrt_pos.mpr (by positivity : 0 < 1 + Real.cos x ^ 2))]
  rw [h1]
  have harccos : Real.arccos (Real.cos x) = x :=
    Real.arccos_cos hx.1.le (hx.2.le.trans (by linarith [Real.pi_pos]))
  constructor
  · intro h
    rw [← harccos]
    exact Real.arccos_lt_arccos (by linarith [hcx]) h hratio_lt1.le
  · intro h
    have hcos := Real.strictAntiOn_cos
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩
      ⟨hx.1.le, hx.2.le.trans (by linarith [Real.pi_pos])⟩ h
    rwa [Real.cos_arccos (by linarith) hratio_lt1.le] at hcos

private lemma u_lt_cos_iff {x u : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4))
    (hu : u ∈ Set.Ioo (1 / Real.sqrt 2) 1) :
    u < Real.cos x ↔ x < Real.arccos u := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have harccos : Real.arccos (Real.cos x) = x :=
    Real.arccos_cos hx.1.le (hx.2.le.trans (by linarith [Real.pi_pos]))
  constructor
  · intro h
    rw [← harccos]
    exact Real.arccos_lt_arccos (by linarith) h (Real.cos_le_one x)
  · intro h
    have hcos := Real.strictAntiOn_cos
      ⟨hx.1.le, hx.2.le.trans (by linarith [Real.pi_pos])⟩
      ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩ h
    rwa [Real.cos_arccos (by linarith) hu.2.le] at hcos

private lemma arccos_ratio_mem_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2)) :
    Real.arccos (u / Real.sqrt (1 - u ^ 2)) ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu2_hi : u ^ 2 < 1 / 2 := by
    have : u ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  have hu2_lo : 1 / 3 < u ^ 2 := by
    have : (1 / Real.sqrt 3) ^ 2 < u ^ 2 := by
      nlinarith [hu.1, show (0 : ℝ) < 1 / Real.sqrt 3 by positivity]
    linarith [inv_sqrt_three_sq]
  have h1u2 : 0 < 1 - u ^ 2 := by linarith
  have hlt1 : u / Real.sqrt (1 - u ^ 2) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr h1u2)]
    have hsq : u ^ 2 < Real.sqrt (1 - u ^ 2) ^ 2 := by rw [Real.sq_sqrt h1u2.le]; linarith
    nlinarith [Real.sqrt_nonneg (1 - u ^ 2), hu0]
  have hgt : 1 / Real.sqrt 2 < u / Real.sqrt (1 - u ^ 2) := by
    rw [div_lt_div_iff₀ (by positivity) (Real.sqrt_pos.mpr h1u2), one_mul]
    rw [← Real.sqrt_sq (mul_nonneg hu0.le (by positivity : (0 : ℝ) ≤ Real.sqrt 2)),
      mul_pow, Real.sq_sqrt (by norm_num)]
    exact Real.sqrt_lt_sqrt h1u2.le (by linarith)
  constructor
  · rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos
      (by linarith [div_pos hu0 (Real.sqrt_pos.mpr h1u2)]) hlt1 le_rfl
  · rw [← arccos_inv_sqrt_two]
    exact Real.arccos_lt_arccos (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) hgt hlt1.le

private lemma arccos_mem_Ioo_of_Ioo {u : ℝ} (hu : u ∈ Set.Ioo (1 / Real.sqrt 2) 1) :
    Real.arccos u ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  constructor
  · rw [← Real.arccos_one]
    exact Real.arccos_lt_arccos (by linarith) hu.2 le_rfl
  · rw [← arccos_inv_sqrt_two]
    exact Real.arccos_lt_arccos (by linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]) hu.1 hu.2.le

private lemma hasDerivAt_arcsin_slice {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 2)) (huc : u < Real.cos x) :
    HasDerivAt (fun t => Real.arcsin (u * Real.tan t / Real.sqrt (1 - u ^ 2)))
      (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))) x := by
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hcx : 0 < Real.cos x := Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos], hx.2⟩
  have hsx : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx.1 (hx.2.trans (by linarith [Real.pi_pos]))
  have hcu2 : 0 < Real.cos x ^ 2 - u ^ 2 := by nlinarith [hu.1, huc]
  let w : ℝ → ℝ := fun t => u * Real.tan t / Real.sqrt (1 - u ^ 2)
  have hw_deriv : HasDerivAt w (u / (Real.cos x ^ 2 * Real.sqrt (1 - u ^ 2))) x :=
    (((Real.hasDerivAt_tan hcx.ne').const_mul u).div_const (Real.sqrt (1 - u ^ 2))).congr_deriv
      (by ring)
  have hwx_pos : 0 < w x := by
    dsimp [w]
    have htan_pos : 0 < Real.tan x := by rw [Real.tan_eq_sin_div_cos]; exact div_pos hsx hcx
    exact div_pos (mul_pos hu.1 htan_pos) (Real.sqrt_pos.mpr h1u2)
  have h1mw2 : 1 - (w x) ^ 2 = (Real.cos x ^ 2 - u ^ 2) / ((1 - u ^ 2) * Real.cos x ^ 2) := by
    dsimp [w]
    rw [div_pow, mul_pow, Real.tan_eq_sin_div_cos, div_pow, Real.sq_sqrt h1u2.le]
    have hsc : Real.sin x ^ 2 = 1 - Real.cos x ^ 2 := by linarith [Real.sin_sq_add_cos_sq x]
    rw [hsc]
    field_simp [h1u2.ne', hcx.ne']
    ring
  have hwx_lt1 : w x < 1 := by
    have hpos : 0 < 1 - (w x) ^ 2 := by rw [h1mw2]; positivity
    nlinarith [hwx_pos]
  refine ((Real.hasDerivAt_arcsin (by linarith : w x ≠ -1) hwx_lt1.ne).comp x hw_deriv).congr_deriv ?_
  rw [h1mw2, Real.sqrt_div hcu2.le, Real.sqrt_mul h1u2.le, Real.sqrt_sq hcx.le]
  field_simp [hcx.ne', (Real.sqrt_pos.mpr h1u2).ne', (Real.sqrt_pos.mpr hcu2).ne']

private lemma lintegral_slice_high {u : ℝ} (hu : u ∈ Set.Ioo (1 / Real.sqrt 2) 1) :
    ∫⁻ x in Set.Ioo (0 : ℝ) (Real.arccos u),
      ENNReal.ofReal (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))) =
    ENNReal.ofReal (Real.pi / 2) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu0, hu.2]
  have hb : Real.arccos u ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := arccos_mem_Ioo_of_Ioo hu
  let F : ℝ → ℝ := fun t => Real.arcsin (u * Real.tan t / Real.sqrt (1 - u ^ 2))
  have hF_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.arccos u),
      HasDerivAt F (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨hx.1, hx.2.trans hb.2⟩
    have huc : u < Real.cos x := (u_lt_cos_iff hx' hu).mpr hx.2
    exact hasDerivAt_arcsin_slice ⟨hu0, hu.2⟩ ⟨hx.1, hx'.2.trans (by linarith [Real.pi_pos])⟩ huc
  have hF_cont : ContinuousOn F (Set.Icc 0 (Real.arccos u)) := by
    refine Real.continuous_arcsin.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).div_const _
    exact Real.continuousOn_tan.mono fun x hx =>
      (cos_pos_of_Icc ⟨hx.1, hx.2.trans hb.2.le⟩).ne'
  have hF_mono : StrictMonoOn F (Set.Icc 0 (Real.arccos u)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF_cont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hF_deriv x hx).deriv]
    have hx' : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨hx.1, hx.2.trans hb.2⟩
    have hcx : 0 < Real.cos x := cos_pos_of_Icc ⟨hx.1.le, hx'.2.le⟩
    have huc : u < Real.cos x := (u_lt_cos_iff hx' hu).mpr hx.2
    have hcu2 : 0 < Real.cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
    positivity
  have hF0 : F 0 = 0 := by simp [F]
  have hFb : F (Real.arccos u) = Real.pi / 2 := by
    dsimp [F]
    rw [Real.tan_eq_sin_div_cos, Real.sin_arccos, Real.cos_arccos (by linarith) hu.2.le]
    have h1 : u * (Real.sqrt (1 - u ^ 2) / u) / Real.sqrt (1 - u ^ 2) = 1 := by
      field_simp [hu0.ne', (Real.sqrt_pos.mpr h1u2).ne']
    rw [h1, Real.arcsin_one]
  have himg : F '' Set.Ioo 0 (Real.arccos u) = Set.Ioo 0 (Real.pi / 2) := by
    rw [hF_cont.image_Ioo_of_strictMonoOn hb.1.le hF_mono, hF0, hFb]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun x hx => (hF_deriv x hx).hasDerivWithinAt)
    (hF_mono.injOn.mono Set.Ioo_subset_Icc_self) (fun _ => 1)
  rw [himg, setLIntegral_one, Real.volume_Ioo, sub_zero] at hjac
  rw [hjac]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx' : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨hx.1, hx.2.trans hb.2⟩
  have hcx : 0 < Real.cos x := cos_pos_of_Icc ⟨hx.1.le, hx'.2.le⟩
  have huc : u < Real.cos x := (u_lt_cos_iff hx' hu).mpr hx.2
  have hcu2 : 0 < Real.cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
  rw [mul_one, abs_of_pos (by positivity)]

private lemma lintegral_slice_low {u : ℝ} (hu : u ∈ Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2)) :
    ∫⁻ x in Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4),
      ENNReal.ofReal (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))) =
    ENNReal.ofReal (2 * (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2)))) := by
  have hu0 : 0 < u := lt_trans (by positivity) hu.1
  have hu2 : u ^ 2 < 1 / 2 := by
    have : u ^ 2 < (1 / Real.sqrt 2) ^ 2 := by
      nlinarith [hu.2, show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]
    linarith [inv_sqrt_two_sq]
  have h1u2 : 0 < 1 - u ^ 2 := by linarith
  have hu1 : u < 1 := by nlinarith [hu0]
  have ha : Real.arccos (u / Real.sqrt (1 - u ^ 2)) ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) :=
    arccos_ratio_mem_Ioo hu
  set a := Real.arccos (u / Real.sqrt (1 - u ^ 2))
  let F : ℝ → ℝ := fun t => Real.arcsin (u * Real.tan t / Real.sqrt (1 - u ^ 2))
  have hF_deriv : ∀ x ∈ Set.Ioo a (Real.pi / 4),
      HasDerivAt F (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))) x := by
    intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨ha.1.trans hx.1, hx.2⟩
    have huc : u < Real.cos x := hu.2.trans (cos_gt_inv_sqrt_two hx')
    exact hasDerivAt_arcsin_slice ⟨hu0, hu1⟩ ⟨hx'.1, hx'.2.trans (by linarith [Real.pi_pos])⟩ huc
  have hF_cont : ContinuousOn F (Set.Icc a (Real.pi / 4)) := by
    refine Real.continuous_arcsin.comp_continuousOn ?_
    refine (continuousOn_const.mul ?_).div_const _
    exact Real.continuousOn_tan.mono fun x hx =>
      (cos_pos_of_Icc ⟨ha.1.le.trans hx.1, hx.2⟩).ne'
  have hF_mono : StrictMonoOn F (Set.Icc a (Real.pi / 4)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hF_cont ?_
    rw [interior_Icc]
    intro x hx
    rw [(hF_deriv x hx).deriv]
    have hx' : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨ha.1.trans hx.1, hx.2⟩
    have hcx : 0 < Real.cos x := cos_pos_of_Icc ⟨hx'.1.le, hx'.2.le⟩
    have huc : u < Real.cos x := hu.2.trans (cos_gt_inv_sqrt_two hx')
    have hcu2 : 0 < Real.cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
    positivity
  have hratio_lt1 : u / Real.sqrt (1 - u ^ 2) < 1 := by
    rw [div_lt_one (Real.sqrt_pos.mpr h1u2)]
    have hsq : u ^ 2 < Real.sqrt (1 - u ^ 2) ^ 2 := by rw [Real.sq_sqrt h1u2.le]; linarith
    nlinarith [Real.sqrt_nonneg (1 - u ^ 2), hu0]
  have hratio_pos : 0 < u / Real.sqrt (1 - u ^ 2) := div_pos hu0 (Real.sqrt_pos.mpr h1u2)
  have hFa : F a = a := by
    dsimp [F]
    rw [Real.tan_eq_sin_div_cos]
    have hca : Real.cos a = u / Real.sqrt (1 - u ^ 2) :=
      Real.cos_arccos (by linarith) hratio_lt1.le
    have hval : u * (Real.sin a / Real.cos a) / Real.sqrt (1 - u ^ 2) = Real.sin a := by
      rw [hca]
      field_simp [hu0.ne', (Real.sqrt_pos.mpr h1u2).ne']
    rw [hval, Real.arcsin_sin (by linarith [ha.1, Real.pi_pos]) (by linarith [ha.2, Real.pi_pos])]
  have hFpi4 : F (Real.pi / 4) = Real.pi / 2 - a := by
    dsimp [F, a]
    rw [Real.tan_pi_div_four, mul_one, Real.arcsin_eq_pi_div_two_sub_arccos]
  have himg : F '' Set.Ioo a (Real.pi / 4) = Set.Ioo a (Real.pi / 2 - a) := by
    rw [hF_cont.image_Ioo_of_strictMonoOn ha.2.le hF_mono, hFa, hFpi4]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun x hx => (hF_deriv x hx).hasDerivWithinAt)
    (hF_mono.injOn.mono Set.Ioo_subset_Icc_self) (fun _ => 1)
  rw [himg, setLIntegral_one, Real.volume_Ioo] at hjac
  have hdiff : Real.pi / 2 - a - a = 2 * (Real.pi / 4 - a) := by ring
  rw [hdiff] at hjac
  rw [hjac]
  refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
  have hx' : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4) := ⟨ha.1.trans hx.1, hx.2⟩
  have hcx : 0 < Real.cos x := cos_pos_of_Icc ⟨hx'.1.le, hx'.2.le⟩
  have huc : u < Real.cos x := hu.2.trans (cos_gt_inv_sqrt_two hx')
  have hcu2 : 0 < Real.cos x ^ 2 - u ^ 2 := by nlinarith [hu0, huc]
  rw [mul_one, abs_of_pos (by positivity)]

private lemma lintegral_pieceB_inner (κ : ℝ) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)) :
    ∫⁻ y in Set.Ioo (Real.arctan (1 / Real.cos x)) (Real.pi / 2),
      ENNReal.ofReal (Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) =
    ∫⁻ u in Set.Ioo (φ x) (Real.cos x),
      ENNReal.ofReal (Real.exp (κ * u) * (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2)))) := by
  have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hx.1.le, hx.2.le⟩
  have hcx : 0 < Real.cos x := cos_pos_of_Icc hx'
  set y₀ := Real.arctan (1 / Real.cos x)
  have hy₀ : y₀ ∈ Set.Ioo (0 : ℝ) (Real.pi / 2) := arctan_inv_cos_mem_Ioo hx'
  let f : ℝ → ℝ := fun y => Real.sin y * Real.cos x
  have hf_deriv : ∀ y ∈ Set.Ioo y₀ (Real.pi / 2), HasDerivAt f (Real.cos y * Real.cos x) y :=
    fun y _ => (Real.hasDerivAt_sin y).mul_const (Real.cos x)
  have hf_cont : ContinuousOn f (Set.Icc y₀ (Real.pi / 2)) := by
    unfold f; fun_prop
  have hf_mono : StrictMonoOn f (Set.Icc y₀ (Real.pi / 2)) := by
    intro y₁ hy₁ y₂ hy₂ hlt
    exact mul_lt_mul_of_pos_right
      (Real.strictMonoOn_sin ⟨by linarith [hy₀.1, hy₁.1, Real.pi_pos], hy₁.2⟩
        ⟨by linarith [hy₀.1, hy₂.1, Real.pi_pos], hy₂.2⟩ hlt) hcx
  have hf_y₀ : f y₀ = φ x := by
    dsimp [f, y₀]
    rw [sin_arctan_inv_cos hx', φ]
    ring
  have hf_pi2 : f (Real.pi / 2) = Real.cos x := by
    simp [f, Real.sin_pi_div_two]
  have himg : f '' Set.Ioo y₀ (Real.pi / 2) = Set.Ioo (φ x) (Real.cos x) := by
    rw [hf_cont.image_Ioo_of_strictMonoOn hy₀.2.le hf_mono, hf_y₀, hf_pi2]
  have hjac := MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul
    measurableSet_Ioo (fun y hy => (hf_deriv y hy).hasDerivWithinAt)
    (hf_mono.injOn.mono Set.Ioo_subset_Icc_self)
    (fun u => ENNReal.ofReal (Real.exp (κ * u) * (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2)))))
  rw [himg] at hjac
  rw [hjac]
  refine setLIntegral_congr_fun measurableSet_Ioo fun y hy => ?_
  have hcy : 0 < Real.cos y := Real.cos_pos_of_mem_Ioo ⟨by linarith [hy₀.1, hy.1, Real.pi_pos], hy.2⟩
  have hsq : Real.sqrt (Real.cos x ^ 2 - (f y) ^ 2) = Real.cos x * Real.cos y := by
    dsimp [f]
    have hcalc : Real.cos x ^ 2 - (Real.sin y * Real.cos x) ^ 2 = (Real.cos x * Real.cos y) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq y
      nlinarith
    rw [hcalc, Real.sqrt_sq (mul_pos hcx hcy).le]
  rw [abs_of_pos (mul_pos hcy hcx), ← ENNReal.ofReal_mul (mul_pos hcy hcx).le]
  congr 1
  rw [hsq]
  dsimp [f]
  field_simp [hcx.ne', hcy.ne']

private lemma lintegral_pieceA_eq_slice (κ : ℝ) :
    ENNReal.ofReal (pieceA κ) =
      ENNReal.ofReal ((Real.pi / 4) * ∫ u in (1 / Real.sqrt 2)..(1 : ℝ), Real.exp (κ * u)) +
      ENNReal.ofReal (∫ u in (1 / Real.sqrt 3)..(1 / Real.sqrt 2),
        (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u)) := by
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have h13_12 : 1 / Real.sqrt 3 ≤ 1 / Real.sqrt 2 := inv_sqrt_three_lt_inv_sqrt_two.le
  have h12_1 : 1 / Real.sqrt 2 ≤ (1 : ℝ) := inv_sqrt_two_lt_one.le
  have hA_nonneg : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      0 ≤ ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) := fun x hx =>
    intervalIntegral.integral_nonneg (phi_lt_one ⟨hx.1.le, hx.2.le⟩).le fun u _ => (Real.exp_pos _).le
  rw [pieceA, ofReal_intervalIntegral_eq_lintegral_Ioo hpi4 hA_nonneg
    ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc hpi4)]
  let G : ℝ → ℝ → ENNReal := fun x u =>
    if φ x < u then ENNReal.ofReal (Real.exp (κ * u)) else 0
  have hG_meas : Measurable (Function.uncurry G) := by
    have hset : MeasurableSet {p : ℝ × ℝ | φ p.1 < p.2} :=
      measurableSet_lt (continuous_phi.measurable.comp measurable_fst) measurable_snd
    refine Measurable.ite hset ?_ measurable_const
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_snd)).measurable.ennreal_ofReal
  have hstep1 : ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4),
      ENNReal.ofReal (∫ u in φ x..(1 : ℝ), Real.exp (κ * u)) =
      ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), ∫⁻ u in Set.Ioo (1 / Real.sqrt 3) 1, G x u := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
    have hφ_lt : φ x < 1 := phi_lt_one ⟨hx.1.le, hx.2.le⟩
    have hφ_gt : 1 / Real.sqrt 3 < φ x := phi_gt_inv_sqrt_three hx
    rw [ofReal_intervalIntegral_eq_lintegral_Ioo hφ_lt.le (fun u _ => (Real.exp_pos _).le)
      ((by fun_prop : Continuous (fun u => Real.exp (κ * u))).intervalIntegrable _ _)]
    rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
      ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
    congr 1
    ext u
    by_cases hu : u ∈ Set.Ioo (1 / Real.sqrt 3) 1
    · by_cases hlu : φ x < u
      · have hmem : u ∈ Set.Ioo (φ x) 1 := ⟨hlu, hu.2⟩
        simp only [Set.indicator, hu, hmem, hlu, G, ↓reduceIte]
      · have hnot : u ∉ Set.Ioo (φ x) 1 := fun h => hlu h.1
        simp only [Set.indicator, hu, hnot, hlu, G, ↓reduceIte]
    · have hnot : u ∉ Set.Ioo (φ x) 1 := fun h => hu ⟨hφ_gt.trans h.1, h.2⟩
      simp only [Set.indicator, hu, hnot, ↓reduceIte]
  rw [hstep1, MeasureTheory.lintegral_lintegral_swap hG_meas.aemeasurable]
  rw [MeasureTheory.setLIntegral_congr ae_eq_Ioo_split,
    MeasureTheory.lintegral_union measurableSet_Ioo
      (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2.le h2.1), add_comm]
  congr 1
  · have hhi : ∫⁻ u in Set.Ioo (1 / Real.sqrt 2) 1,
        ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), G x u =
        ∫⁻ u in Set.Ioo (1 / Real.sqrt 2) 1,
          ENNReal.ofReal ((Real.pi / 4) * Real.exp (κ * u)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), G x u =
          ∫⁻ _ in Set.Ioo (0 : ℝ) (Real.pi / 4), ENNReal.ofReal (Real.exp (κ * u)) :=
        setLIntegral_congr_fun measurableSet_Ioo fun x hx => by
          simp [G, (phi_lt_inv_sqrt_two hx).trans hu.1]
      rw [hinner, MeasureTheory.setLIntegral_const, Real.volume_Ioo, sub_zero,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    rw [hhi, ← intervalIntegral.integral_const_mul,
      ofReal_intervalIntegral_eq_lintegral_Ioo h12_1
        (fun u _ => mul_nonneg hpi4 (Real.exp_pos _).le)
        ((by fun_prop : Continuous (fun u => (Real.pi / 4) * Real.exp (κ * u))).intervalIntegrable _ _)]
  · have hlo : ∫⁻ u in Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2),
        ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), G x u =
        ∫⁻ u in Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2),
          ENNReal.ofReal ((Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have ha := arccos_ratio_mem_Ioo hu
      have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), G x u =
          ∫⁻ _ in Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4),
            ENNReal.ofReal (Real.exp (κ * u)) := by
        rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
          ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
        congr 1
        ext x
        by_cases hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)
        · by_cases hax : Real.arccos (u / Real.sqrt (1 - u ^ 2)) < x
          · have hφu : φ x < u := (phi_lt_iff hx hu).mpr hax
            have hmem : x ∈ Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4) :=
              ⟨hax, hx.2⟩
            simp [Set.indicator, hx, hmem, hφu, G]
          · have hφu : ¬ (φ x < u) := fun h => hax ((phi_lt_iff hx hu).mp h)
            have hnot : x ∉ Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4) :=
              fun h => hax h.1
            simp [Set.indicator, hx, hnot, hφu, G]
        · have hnot : x ∉ Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4) :=
            fun h => hx ⟨ha.1.trans h.1, h.2⟩
          simp [Set.indicator, hx, hnot]
      rw [hinner, MeasureTheory.setLIntegral_const, Real.volume_Ioo,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm]
    have hnonneg_lo : ∀ u ∈ Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2),
        0 ≤ (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u) :=
      fun u hu => mul_nonneg (sub_nonneg.mpr (arccos_ratio_mem_Ioo hu).2.le) (Real.exp_pos _).le
    rw [hlo, ofReal_intervalIntegral_eq_lintegral_Ioo h13_12 hnonneg_lo
      ((continuousOn_low_slice κ).intervalIntegrable_of_Icc h13_12)]

private lemma pieceB_eq_two_mul_pieceA (κ : ℝ) : pieceB κ = 2 * pieceA κ := by
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have h13_12 : 1 / Real.sqrt 3 ≤ 1 / Real.sqrt 2 := inv_sqrt_three_lt_inv_sqrt_two.le
  have h12_1 : 1 / Real.sqrt 2 ≤ (1 : ℝ) := inv_sqrt_two_lt_one.le
  have hB_nonneg_pt : ∀ x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4),
      0 ≤ ∫ y in Real.arctan (1 / Real.cos x)..(Real.pi / 2),
        Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x)) := by
    intro x hx
    have hy₀ := arctan_inv_cos_mem_Ioo ⟨hx.1.le, hx.2.le⟩
    refine intervalIntegral.integral_nonneg hy₀.2.le fun y hy => ?_
    exact mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1)
      (hy.2.trans (by linarith [Real.pi_pos]))) (Real.exp_pos _).le
  have hB_nonneg : 0 ≤ pieceB κ :=
    intervalIntegral.integral_nonneg hpi4 fun x hx => by
      have hy₀ := arctan_inv_cos_mem_Ioo hx
      exact intervalIntegral.integral_nonneg hy₀.2.le fun y hy =>
        mul_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1)
          (hy.2.trans (by linarith [Real.pi_pos]))) (Real.exp_pos _).le
  have hA_nonneg : 0 ≤ pieceA κ :=
    intervalIntegral.integral_nonneg hpi4 fun x hx =>
      intervalIntegral.integral_nonneg (phi_lt_one hx).le fun u _ => (Real.exp_pos _).le
  have heq_enn : ENNReal.ofReal (pieceB κ) = ENNReal.ofReal (2 * pieceA κ) := by
    rw [pieceB, ofReal_intervalIntegral_eq_lintegral_Ioo hpi4 hB_nonneg_pt
      ((continuousOn_pieceB_integrand κ).intervalIntegrable_of_Icc hpi4)]
    let K : ℝ → ℝ → ENNReal := fun x u =>
      if φ x < u ∧ u < Real.cos x then
        ENNReal.ofReal (Real.exp (κ * u) *
          (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))))
      else 0
    have hK_meas : Measurable (Function.uncurry K) := by
      have hset : MeasurableSet {p : ℝ × ℝ | φ p.1 < p.2 ∧ p.2 < Real.cos p.1} :=
        (measurableSet_lt (continuous_phi.measurable.comp measurable_fst) measurable_snd).inter
          (measurableSet_lt measurable_snd (Real.continuous_cos.measurable.comp measurable_fst))
      refine Measurable.ite hset ?_ measurable_const
      refine Measurable.ennreal_ofReal ?_
      have h1 : Measurable (fun p : ℝ × ℝ => Real.exp (κ * p.2)) := by fun_prop
      have h2 : Measurable (fun p : ℝ × ℝ =>
          p.2 / (Real.cos p.1 * Real.sqrt (Real.cos p.1 ^ 2 - p.2 ^ 2))) := by fun_prop
      exact h1.mul h2
    have hstep1 : ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4),
        ENNReal.ofReal (∫ y in Real.arctan (1 / Real.cos x)..(Real.pi / 2),
          Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x))) =
        ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), ∫⁻ u in Set.Ioo (1 / Real.sqrt 3) 1, K x u := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hx.1.le, hx.2.le⟩
      have hy₀ := arctan_inv_cos_mem_Ioo hx'
      rw [ofReal_intervalIntegral_eq_lintegral_Ioo hy₀.2.le
        (fun y hy => mul_nonneg
          (Real.sin_nonneg_of_nonneg_of_le_pi (hy₀.1.le.trans hy.1.le)
            (hy.2.le.trans (by linarith [Real.pi_pos])))
          (Real.exp_pos _).le)
        ((by fun_prop : Continuous (fun y => Real.sin y * Real.exp (κ * (Real.sin y * Real.cos x)))).intervalIntegrable _ _)]
      rw [lintegral_pieceB_inner κ hx]
      rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
        ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
      congr 1
      ext u
      have hφ_gt : 1 / Real.sqrt 3 < φ x := phi_gt_inv_sqrt_three hx
      have hc_lt1 : Real.cos x < 1 := cos_lt_one_of_Ioo hx
      by_cases hu : u ∈ Set.Ioo (1 / Real.sqrt 3) 1
      · by_cases hlu : φ x < u ∧ u < Real.cos x
        · have hmem : u ∈ Set.Ioo (φ x) (Real.cos x) := hlu
          simp only [Set.indicator, hu, hmem, hlu, K, and_self, ↓reduceIte]
        · have hnot : u ∉ Set.Ioo (φ x) (Real.cos x) := hlu
          simp only [Set.indicator, hu, hnot, hlu, K, ↓reduceIte]
      · have hnot : u ∉ Set.Ioo (φ x) (Real.cos x) :=
          fun h => hu ⟨hφ_gt.trans h.1, h.2.trans hc_lt1⟩
        simp only [Set.indicator, hu, hnot, ↓reduceIte]
    rw [hstep1, MeasureTheory.lintegral_lintegral_swap hK_meas.aemeasurable]
    rw [MeasureTheory.setLIntegral_congr ae_eq_Ioo_split,
      MeasureTheory.lintegral_union measurableSet_Ioo
        (Set.disjoint_left.mpr fun _ h1 h2 => not_lt.mpr h1.2.le h2.1)]
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), lintegral_pieceA_eq_slice κ, mul_add, add_comm]
    congr 1
    · have hhi : ∫⁻ u in Set.Ioo (1 / Real.sqrt 2) 1,
          ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), K x u =
          ∫⁻ u in Set.Ioo (1 / Real.sqrt 2) 1,
            ENNReal.ofReal (Real.exp (κ * u)) * ENNReal.ofReal (Real.pi / 2) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have hb := arccos_mem_Ioo_of_Ioo hu
        have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), K x u =
            ∫⁻ x in Set.Ioo (0 : ℝ) (Real.arccos u),
              ENNReal.ofReal (Real.exp (κ * u)) *
                ENNReal.ofReal (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))) := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
            ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
          congr 1
          ext x
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)
          · have hφu : φ x < u := (phi_lt_inv_sqrt_two hx).trans hu.1
            by_cases hxb : x < Real.arccos u
            · have huc : u < Real.cos x := (u_lt_cos_iff hx hu).mpr hxb
              have hmem : x ∈ Set.Ioo (0 : ℝ) (Real.arccos u) := ⟨hx.1, hxb⟩
              simp only [Set.indicator, hx, hmem, hφu, huc, K, and_self, ↓reduceIte]
              exact ENNReal.ofReal_mul (Real.exp_pos _).le
            · have huc : ¬ (u < Real.cos x) := fun h => hxb ((u_lt_cos_iff hx hu).mp h)
              have hnot : x ∉ Set.Ioo (0 : ℝ) (Real.arccos u) := fun h => hxb h.2
              simp [Set.indicator, hx, hnot, huc, K]
          · have hnot : x ∉ Set.Ioo (0 : ℝ) (Real.arccos u) := fun h => hx ⟨h.1, h.2.trans hb.2⟩
            simp [Set.indicator, hx, hnot]
        rw [hinner, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_slice_high hu]
      rw [hhi, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ofReal_intervalIntegral_eq_lintegral_Ioo h12_1
          (fun u _ => mul_nonneg (by positivity) (mul_nonneg hpi4 (Real.exp_pos _).le))
          ((by fun_prop : Continuous (fun u => 2 * (Real.pi / 4 * Real.exp (κ * u)))).intervalIntegrable _ _)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; ring
    · have hlo : ∫⁻ u in Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2),
          ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), K x u =
          ∫⁻ u in Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2),
            ENNReal.ofReal (Real.exp (κ * u)) *
              ENNReal.ofReal (2 * (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2)))) := by
        refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
        have ha := arccos_ratio_mem_Ioo hu
        have hinner : ∫⁻ x in Set.Ioo (0 : ℝ) (Real.pi / 4), K x u =
            ∫⁻ x in Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4),
              ENNReal.ofReal (Real.exp (κ * u)) *
                ENNReal.ofReal (u / (Real.cos x * Real.sqrt (Real.cos x ^ 2 - u ^ 2))) := by
          rw [← MeasureTheory.lintegral_indicator measurableSet_Ioo,
            ← MeasureTheory.lintegral_indicator measurableSet_Ioo]
          congr 1
          ext x
          by_cases hx : x ∈ Set.Ioo (0 : ℝ) (Real.pi / 4)
          · have huc : u < Real.cos x := hu.2.trans (cos_gt_inv_sqrt_two hx)
            by_cases hax : Real.arccos (u / Real.sqrt (1 - u ^ 2)) < x
            · have hφu : φ x < u := (phi_lt_iff hx hu).mpr hax
              have hmem : x ∈ Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4) :=
                ⟨hax, hx.2⟩
              simp only [Set.indicator, hx, hmem, hφu, huc, K, and_self, ↓reduceIte]
              exact ENNReal.ofReal_mul (Real.exp_pos _).le
            · have hφu : ¬ (φ x < u) := fun h => hax ((phi_lt_iff hx hu).mp h)
              have hnot : x ∉ Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4) :=
                fun h => hax h.1
              simp [Set.indicator, hx, hnot, hφu, K]
          · have hnot : x ∉ Set.Ioo (Real.arccos (u / Real.sqrt (1 - u ^ 2))) (Real.pi / 4) :=
              fun h => hx ⟨ha.1.trans h.1, h.2⟩
            simp [Set.indicator, hx, hnot]
        rw [hinner, MeasureTheory.lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_slice_low hu]
      have hnonneg_lo : ∀ u ∈ Set.Ioo (1 / Real.sqrt 3) (1 / Real.sqrt 2),
          0 ≤ 2 * ((Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u)) :=
        fun u hu => mul_nonneg (by norm_num)
          (mul_nonneg (sub_nonneg.mpr (arccos_ratio_mem_Ioo hu).2.le) (Real.exp_pos _).le)
      rw [hlo, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← intervalIntegral.integral_const_mul,
        ofReal_intervalIntegral_eq_lintegral_Ioo h13_12 hnonneg_lo
          ((continuousOn_const.mul (continuousOn_low_slice κ)).intervalIntegrable_of_Icc h13_12)]
      refine setLIntegral_congr_fun measurableSet_Ioo fun u _ => ?_
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
      congr 1; ring
  have hto := congrArg ENNReal.toReal heq_enn
  rw [ENNReal.toReal_ofReal hB_nonneg, ENNReal.toReal_ofReal (mul_nonneg (by norm_num) hA_nonneg)] at hto
  exact hto

private lemma part2a (κ : ℝ) :
    expTrigIntegral κ =
      48 * ∫ x in (0 : ℝ)..(Real.pi / 4),
        ∫ u in (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))..(1 : ℝ), Real.exp (κ * u) := by
  rw [expTrigIntegral_eq_sixteen_add, pieceB_eq_two_mul_pieceA]
  dsimp [pieceA, φ]
  ring

private lemma part2b (κ : ℝ) (hκ : κ ≠ 0) :
    expTrigIntegral κ =
      (48 / κ) * ∫ x in (0 : ℝ)..(Real.pi / 4),
        (Real.exp κ - Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))) ∧
    expTrigIntegral κ =
      (12 * Real.pi / κ) * Real.exp κ -
        (48 / κ) * ∫ x in (0 : ℝ)..(Real.pi / 4),
          Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2)) := by
  have hinner : ∀ x : ℝ,
      ∫ u in (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))..(1 : ℝ), Real.exp (κ * u) =
      (Real.exp κ - Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))) / κ := by
    intro x
    have hderiv : ∀ u ∈ Set.uIcc (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2)) 1,
        HasDerivAt (fun t => Real.exp (κ * t) / κ) (Real.exp (κ * u)) u := fun u _ =>
      (((hasDerivAt_id u).const_mul κ).exp.div_const κ).congr_deriv (by
        simp only [id_eq]; field_simp [hκ])
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous (fun u => Real.exp (κ * u))).intervalIntegrable _ _)
    rw [hftc, mul_one, mul_div_assoc', sub_div]
  have hfirst : expTrigIntegral κ =
      (48 / κ) * ∫ x in (0 : ℝ)..(Real.pi / 4),
        (Real.exp κ - Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))) := by
    rw [part2a κ]
    simp_rw [hinner, intervalIntegral.integral_div]
    ring
  refine ⟨hfirst, ?_⟩
  rw [hfirst]
  have hcont : Continuous (fun x => Real.exp (κ * Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))) :=
    Real.continuous_exp.comp ((continuous_const.mul Real.continuous_cos).div
      (Real.continuous_sqrt.comp (by fun_prop)) (fun x => (Real.sqrt_pos.mpr (by positivity)).ne'))
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  ring

private lemma part3 (κ : ℝ) :
    expTrigIntegral κ =
      12 * Real.pi * (∫ u in (1 / Real.sqrt 2)..(1 : ℝ), Real.exp (κ * u)) +
      48 * (∫ u in (1 / Real.sqrt 3)..(1 / Real.sqrt 2),
        (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u)) := by
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have h13_12 : 1 / Real.sqrt 3 ≤ 1 / Real.sqrt 2 := inv_sqrt_three_lt_inv_sqrt_two.le
  have h12_1 : 1 / Real.sqrt 2 ≤ (1 : ℝ) := inv_sqrt_two_lt_one.le
  have hA_nonneg : 0 ≤ pieceA κ :=
    intervalIntegral.integral_nonneg hpi4 fun x hx =>
      intervalIntegral.integral_nonneg (phi_lt_one hx).le fun u _ => (Real.exp_pos _).le
  have h1_nonneg : 0 ≤ (Real.pi / 4) * ∫ u in (1 / Real.sqrt 2)..(1 : ℝ), Real.exp (κ * u) :=
    mul_nonneg hpi4 (intervalIntegral.integral_nonneg h12_1 fun u _ => (Real.exp_pos _).le)
  have h2_nonneg : 0 ≤ ∫ u in (1 / Real.sqrt 3)..(1 / Real.sqrt 2),
      (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u) := by
    refine intervalIntegral.integral_nonneg h13_12 fun u hu => ?_
    refine mul_nonneg (sub_nonneg.mpr ?_) (Real.exp_pos _).le
    rcases eq_or_lt_of_le hu.1 with rfl | hgt
    · have hval : (1 / Real.sqrt 3) / Real.sqrt (1 - (1 / Real.sqrt 3) ^ 2) = 1 / Real.sqrt 2 := by
        rw [inv_sqrt_three_sq]
        have h23 : 1 - (1 : ℝ) / 3 = 2 / 3 := by norm_num
        rw [h23, Real.sqrt_div (by norm_num)]
        field_simp [(by positivity : (0 : ℝ) < Real.sqrt 3).ne',
          (by positivity : (0 : ℝ) < Real.sqrt 2).ne']
      rw [hval, arccos_inv_sqrt_two]
    · rcases eq_or_lt_of_le hu.2 with rfl | hlt
      · have hval : (1 / Real.sqrt 2) / Real.sqrt (1 - (1 / Real.sqrt 2) ^ 2) = 1 := by
          rw [inv_sqrt_two_sq]
          have hsub : 1 - (1 : ℝ) / 2 = 1 / 2 := by norm_num
          rw [hsub, Real.sqrt_div (by norm_num), Real.sqrt_one]
          exact div_self (by positivity)
        rw [hval, Real.arccos_one]; positivity
      · exact (arccos_ratio_mem_Ioo ⟨hgt, hlt⟩).2.le
  have heq := lintegral_pieceA_eq_slice κ
  rw [← ENNReal.ofReal_add h1_nonneg h2_nonneg] at heq
  have hA : pieceA κ =
      (Real.pi / 4) * (∫ u in (1 / Real.sqrt 2)..(1 : ℝ), Real.exp (κ * u)) +
      (∫ u in (1 / Real.sqrt 3)..(1 / Real.sqrt 2),
        (Real.pi / 4 - Real.arccos (u / Real.sqrt (1 - u ^ 2))) * Real.exp (κ * u)) := by
    have hto := congrArg ENNReal.toReal heq
    rw [ENNReal.toReal_ofReal hA_nonneg, ENNReal.toReal_ofReal (add_nonneg h1_nonneg h2_nonneg)] at hto
    exact hto
  rw [expTrigIntegral_eq_sixteen_add, pieceB_eq_two_mul_pieceA]
  have : 16 * (pieceA κ + 2 * pieceA κ) = 48 * pieceA κ := by ring
  rw [this, hA]
  ring

/-! ### Part 4: Power series and closed-form evaluations of `c₀, c₁, c₂` -/

private lemma hasSum_exp_real (t : ℝ) :
    HasSum (fun n : ℕ => t ^ n / (n.factorial : ℝ)) (Real.exp t) := by
  have h := NormedSpace.expSeries_div_hasSum_exp t
  rwa [← Real.exp_eq_exp_ℝ] at h

private lemma part4_hasSum (κ : ℝ) :
    HasSum (fun n : ℕ => seriesCoeff n / (n.factorial : ℝ) * κ ^ n) (expTrigIntegral κ) := by
  have hsum_abs : Summable (fun n : ℕ => |κ| ^ n / (n.factorial : ℝ)) :=
    (hasSum_exp_real |κ|).summable
  have hinner : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
      HasSum (fun n : ℕ => (κ ^ n / (n.factorial : ℝ)) * ((1 - φ x ^ (n + 1)) / ((n : ℝ) + 1)))
        (∫ u in φ x..(1 : ℝ), Real.exp (κ * u)) := by
    intro x hx
    have hφ0 : 0 ≤ φ x := (phi_pos hx).le
    have hφ1 : φ x ≤ 1 := (phi_lt_one hx).le
    have hdom : HasSum (fun n : ℕ => ∫ u in φ x..(1 : ℝ), (κ * u) ^ n / (n.factorial : ℝ))
        (∫ u in φ x..(1 : ℝ), Real.exp (κ * u)) := by
      refine intervalIntegral.hasSum_integral_of_dominated_convergence
        (fun n _ => |κ| ^ n / (n.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
      · intro n
        exact (((continuous_const.mul continuous_id).pow n).div_const _).aestronglyMeasurable
      · intro n
        refine Filter.Eventually.of_forall fun u hu => ?_
        rw [Set.uIoc_of_le hφ1] at hu
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_mul,
          abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _),
          abs_of_nonneg (a := u) (hφ0.trans hu.1.le)]
        gcongr
        · exact mul_nonneg (abs_nonneg κ) (hφ0.trans hu.1.le)
        · exact mul_le_of_le_one_right (abs_nonneg κ) hu.2
      · exact Filter.Eventually.of_forall fun _ _ => hsum_abs
      · exact intervalIntegrable_const
      · exact Filter.Eventually.of_forall fun u _ => hasSum_exp_real (κ * u)
    refine hdom.congr_fun fun n => ?_
    have heq : (fun u : ℝ => (κ * u) ^ n / (n.factorial : ℝ)) =
        fun u => (κ ^ n / (n.factorial : ℝ)) * u ^ n := by
      ext u; rw [mul_pow]; ring
    have hpow : ∫ u in φ x..(1 : ℝ), u ^ n = (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) := by
      have hderiv : ∀ u ∈ Set.uIcc (φ x) 1,
          HasDerivAt (fun t : ℝ => t ^ (n + 1) / ((n : ℝ) + 1)) (u ^ n) u := fun u _ =>
        ((hasDerivAt_pow (n + 1) u).div_const ((n : ℝ) + 1)).congr_deriv (by
          push_cast; field_simp [(by positivity : (0 : ℝ) < (n : ℝ) + 1).ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        ((continuous_id.pow n).intervalIntegrable _ _), one_pow, sub_div]
    rw [heq, intervalIntegral.integral_const_mul, hpow]
  have houter : HasSum
      (fun n : ℕ => ∫ x in (0 : ℝ)..(Real.pi / 4),
        (κ ^ n / (n.factorial : ℝ)) * ((1 - φ x ^ (n + 1)) / ((n : ℝ) + 1)))
      (∫ x in (0 : ℝ)..(Real.pi / 4), ∫ u in φ x..(1 : ℝ), Real.exp (κ * u)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun n _ => |κ| ^ n / (n.factorial : ℝ)) ?_ ?_ ?_ ?_ ?_
    · intro n
      exact (continuous_const.mul
        ((continuous_const.sub (continuous_phi.pow (n + 1))).div_const _)).aestronglyMeasurable
    · intro n
      refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hx
      have hx' : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4) := ⟨hx.1.le, hx.2⟩
      have hφ0 : 0 ≤ φ x := (phi_pos hx').le
      have hφ1 : φ x ≤ 1 := (phi_lt_one hx').le
      have hpow0 : 0 ≤ φ x ^ (n + 1) := pow_nonneg hφ0 _
      have hpow1 : φ x ^ (n + 1) ≤ 1 := pow_le_one₀ hφ0 hφ1
      have hfrac_le : (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have hfrac_nn : 0 ≤ (1 - φ x ^ (n + 1)) / ((n : ℝ) + 1) := div_nonneg (by linarith) (by positivity)
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow,
        abs_of_nonneg (a := (n.factorial : ℝ)) (Nat.cast_nonneg _),
        abs_of_nonneg hfrac_nn]
      exact mul_le_of_le_one_right (by positivity) hfrac_le
    · exact Filter.Eventually.of_forall fun _ _ => hsum_abs
    · exact intervalIntegrable_const
    · refine Filter.Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hx
      exact hinner x ⟨hx.1.le, hx.2⟩
  have hmul := houter.mul_left 48
  change HasSum _ (48 * ∫ x in (0 : ℝ)..(Real.pi / 4),
    ∫ u in (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2))..(1 : ℝ), Real.exp (κ * u)) at hmul
  rw [← part2a κ] at hmul
  refine hmul.congr_fun fun n => ?_
  simp only [seriesCoeff, φ]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_div]
  ring

private lemma hasDerivAt_arcsin_sin_div_sqrt2 {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (Real.pi / 4)) :
    HasDerivAt (fun t => Real.arcsin (Real.sin t / Real.sqrt 2)) (φ x) x := by
  have hsx : Real.sin x ≤ 1 / Real.sqrt 2 := by
    have h1 : Real.sin x ≤ Real.sin (Real.pi / 4) :=
      Real.strictMonoOn_sin.monotoneOn
        ⟨by linarith [hx.1, Real.pi_pos], hx.2.trans (by linarith [Real.pi_pos])⟩
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hx.2
    rw [Real.sin_pi_div_four] at h1
    linarith [inv_sqrt_two_eq]
  have hlt1 : Real.sin x / Real.sqrt 2 < 1 := by
    rw [div_lt_one (by positivity)]
    have h1 : 1 / Real.sqrt 2 < Real.sqrt 2 := by
      rw [div_lt_iff₀ (by positivity), Real.mul_self_sqrt (by norm_num)]; norm_num
    linarith
  have hgt : -1 < Real.sin x / Real.sqrt 2 := by
    have : 0 ≤ Real.sin x / Real.sqrt 2 := div_nonneg (sin_nonneg_of_Icc hx) (by positivity)
    linarith
  have hinner := (Real.hasDerivAt_sin x).div_const (Real.sqrt 2)
  refine ((Real.hasDerivAt_arcsin hgt.ne' hlt1.ne).comp x hinner).congr_deriv ?_
  have h1ms : 1 - (Real.sin x / Real.sqrt 2) ^ 2 = (1 + Real.cos x ^ 2) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    linarith [Real.sin_sq_add_cos_sq x]
  rw [h1ms, Real.sqrt_div (by positivity), φ]
  field_simp [(by positivity : (0 : ℝ) < Real.sqrt 2).ne',
    (by positivity : (0 : ℝ) < Real.sqrt (1 + Real.cos x ^ 2)).ne']

private lemma integral_phi :
    ∫ x in (0 : ℝ)..(Real.pi / 4), φ x = Real.pi / 6 := by
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun t => Real.arcsin (Real.sin t / Real.sqrt 2)) (φ x) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hx
    exact hasDerivAt_arcsin_sin_div_sqrt2 hx
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (continuous_phi.intervalIntegrable _ _)]
  rw [Real.sin_pi_div_four, Real.sin_zero, zero_div, Real.arcsin_zero, sub_zero]
  have hhalf : Real.sqrt 2 / 2 / Real.sqrt 2 = 1 / 2 := by
    field_simp [(by positivity : (0 : ℝ) < Real.sqrt 2).ne']
  rw [hhalf, arcsin_half]

private lemma seriesCoeff_zero : seriesCoeff 0 = 4 * Real.pi := by
  unfold seriesCoeff
  simp only [Nat.cast_zero, zero_add, div_one, pow_one]
  change 48 * ∫ x in (0 : ℝ)..(Real.pi / 4), (1 - φ x) = 4 * Real.pi
  rw [intervalIntegral.integral_sub intervalIntegrable_const (continuous_phi.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, integral_phi]
  ring

private lemma expTrigIntegral_zero : expTrigIntegral 0 = 4 * Real.pi := by
  rw [part2a 0]
  simp only [zero_mul, Real.exp_zero, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  have h := seriesCoeff_zero
  unfold seriesCoeff at h
  simpa using h

private lemma seriesCoeff_one :
    seriesCoeff 1 = 12 * Real.sqrt 2 * Real.arctan (1 / Real.sqrt 2) := by
  unfold seriesCoeff
  have hsimp : ∀ x : ℝ,
      1 - (Real.cos x / Real.sqrt (1 + Real.cos x ^ 2)) ^ 2 = 1 / (1 + Real.cos x ^ 2) := by
    intro x
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp [(by positivity : (0 : ℝ) < 1 + Real.cos x ^ 2).ne']
    ring
  simp only [Nat.cast_one, show (1 : ℕ) + 1 = 2 from rfl, hsimp]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun t => Real.arctan (Real.tan t / Real.sqrt 2) / Real.sqrt 2)
        (1 / (1 + Real.cos x ^ 2)) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hx
    have hcx : 0 < Real.cos x := cos_pos_of_Icc hx
    refine (((Real.hasDerivAt_tan hcx.ne').div_const (Real.sqrt 2)).arctan.div_const
      (Real.sqrt 2)).congr_deriv ?_
    rw [Real.tan_eq_sin_div_cos, div_pow, div_pow, Real.sq_sqrt (by norm_num)]
    have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [hcx.ne', (by positivity : (0 : ℝ) < Real.sqrt 2).ne',
      (by positivity : (0 : ℝ) < 1 + Real.cos x ^ 2).ne']
    nlinarith [hsc, hsq2]
  have hcont : Continuous (fun x => 1 / (1 + Real.cos x ^ 2)) :=
    continuous_const.div (by fun_prop) (fun x => (by positivity : (0 : ℝ) < 1 + Real.cos x ^ 2).ne')
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)]
  rw [Real.tan_pi_div_four, Real.tan_zero, zero_div, Real.arctan_zero, zero_div, sub_zero]
  have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  field_simp [(by positivity : (0 : ℝ) < Real.sqrt 2).ne']
  nlinarith [hsq2]

private lemma seriesCoeff_two :
    seriesCoeff 2 = 4 * Real.pi / 3 + 8 / Real.sqrt 3 := by
  have hcont_phi3 : Continuous (fun x => φ x ^ 3) := continuous_phi.pow 3
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (Real.pi / 4),
      HasDerivAt (fun t => Real.arcsin (Real.sin t / Real.sqrt 2) -
        Real.sin t / (2 * Real.sqrt (2 - Real.sin t ^ 2)))
        (φ x ^ 3) x := by
    intro x hx
    rw [Set.uIcc_of_le (by positivity : (0 : ℝ) ≤ Real.pi / 4)] at hx
    have hD_eq : 2 - Real.sin x ^ 2 = 1 + Real.cos x ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq x]
    have hD_pos : 0 < 2 - Real.sin x ^ 2 := by rw [hD_eq]; positivity
    have h1 : HasDerivAt (fun t => Real.arcsin (Real.sin t / Real.sqrt 2)) (φ x) x :=
      hasDerivAt_arcsin_sin_div_sqrt2 hx
    have h2 : HasDerivAt (fun t => Real.sin t / (2 * Real.sqrt (2 - Real.sin t ^ 2)))
        (Real.cos x / (Real.sqrt (1 + Real.cos x ^ 2)) ^ 3) x := by
      have hD_deriv : HasDerivAt (fun t => 2 - Real.sin t ^ 2) (-(2 * Real.sin x * Real.cos x)) x :=
        ((hasDerivAt_const x (2 : ℝ)).sub ((Real.hasDerivAt_sin x).pow 2)).congr_deriv (by ring)
      have hden_deriv := (hD_deriv.sqrt hD_pos.ne').const_mul 2
      refine ((Real.hasDerivAt_sin x).div hden_deriv (by positivity)).congr_deriv ?_
      rw [hD_eq]
      have hsqD : Real.sqrt (1 + Real.cos x ^ 2) ^ 2 = 1 + Real.cos x ^ 2 :=
        Real.sq_sqrt (by positivity)
      have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
      field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + Real.cos x ^ 2)).ne']
      rw [hsqD]
      linear_combination Real.cos x * hsc
    refine (h1.sub h2).congr_deriv ?_
    rw [φ, div_pow]
    have hsqD : Real.sqrt (1 + Real.cos x ^ 2) ^ 2 = 1 + Real.cos x ^ 2 :=
      Real.sq_sqrt (by positivity)
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 1 + Real.cos x ^ 2)).ne']
    rw [hsqD]
    ring
  have hint_phi3 : ∫ x in (0 : ℝ)..(Real.pi / 4), φ x ^ 3 =
      Real.pi / 6 - 1 / (2 * Real.sqrt 3) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_phi3.intervalIntegrable _ _)]
    rw [Real.sin_pi_div_four, Real.sin_zero, zero_div, Real.arcsin_zero, zero_div, sub_zero, sub_zero]
    have hhalf : Real.sqrt 2 / 2 / Real.sqrt 2 = 1 / 2 := by
      field_simp [(by positivity : (0 : ℝ) < Real.sqrt 2).ne']
    rw [hhalf, arcsin_half]
    congr 1
    have h2m : 2 - (Real.sqrt 2 / 2) ^ 2 = 3 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [h2m, Real.sqrt_div (by norm_num)]
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(by positivity : (0 : ℝ) < Real.sqrt 2).ne',
      (by positivity : (0 : ℝ) < Real.sqrt 3).ne']
    nlinarith [hsq2]
  unfold seriesCoeff
  change (48 / ((2 : ℝ) + 1)) * ∫ x in (0 : ℝ)..(Real.pi / 4), (1 - φ x ^ 3) = _
  rw [intervalIntegral.integral_sub intervalIntegrable_const (hcont_phi3.intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one, hint_phi3]
  ring

/-! ### Part 5: Sharp elementary two-sided bounds for `κ ≥ 0` -/

private lemma part5 (κ : ℝ) (hκ : 0 ≤ κ) :
    4 * Real.pi * Real.exp (κ / Real.sqrt 3) ≤ expTrigIntegral κ ∧
    expTrigIntegral κ ≤ 4 * Real.pi * Real.exp κ := by
  have hpi4 : (0 : ℝ) ≤ Real.pi / 4 := by positivity
  have hmass : 48 * ∫ x in (0 : ℝ)..(Real.pi / 4), (1 - φ x) = 4 * Real.pi := by
    have h := seriesCoeff_zero
    unfold seriesCoeff at h
    simpa [φ] using h
  rw [part2a κ]
  constructor
  · have hle : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
        Real.exp (κ / Real.sqrt 3) * (1 - φ x) ≤ ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) := by
      intro x hx
      have hφ1 : φ x ≤ 1 := (phi_lt_one hx).le
      have hφ3 : 1 / Real.sqrt 3 ≤ φ x := phi_ge_inv_sqrt_three hx
      have h1 : ∫ _ in φ x..(1 : ℝ), Real.exp (κ / Real.sqrt 3) ≤
          ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) := by
        refine intervalIntegral.integral_mono_on hφ1 intervalIntegrable_const
          ((by fun_prop : Continuous (fun u => Real.exp (κ * u))).intervalIntegrable _ _) ?_
        intro u hu
        refine Real.exp_le_exp.mpr ?_
        calc κ / Real.sqrt 3 = κ * (1 / Real.sqrt 3) := by ring
          _ ≤ κ * u := mul_le_mul_of_nonneg_left (hφ3.trans hu.1) hκ
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have hint : ∫ x in (0 : ℝ)..(Real.pi / 4), Real.exp (κ / Real.sqrt 3) * (1 - φ x) ≤
        ∫ x in (0 : ℝ)..(Real.pi / 4), ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) :=
      intervalIntegral.integral_mono_on hpi4
        ((continuous_const.mul (continuous_const.sub continuous_phi)).intervalIntegrable _ _)
        ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc hpi4) hle
    rw [intervalIntegral.integral_const_mul] at hint
    change 4 * Real.pi * Real.exp (κ / Real.sqrt 3) ≤ 48 * ∫ x in (0 : ℝ)..(Real.pi / 4),
      ∫ u in φ x..(1 : ℝ), Real.exp (κ * u)
    calc 4 * Real.pi * Real.exp (κ / Real.sqrt 3)
        = Real.exp (κ / Real.sqrt 3) * (48 * ∫ x in (0 : ℝ)..(Real.pi / 4), (1 - φ x)) := by
            rw [hmass]; ring
      _ = 48 * (Real.exp (κ / Real.sqrt 3) * ∫ x in (0 : ℝ)..(Real.pi / 4), (1 - φ x)) := by ring
      _ ≤ 48 * ∫ x in (0 : ℝ)..(Real.pi / 4), ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) :=
            mul_le_mul_of_nonneg_left hint (by norm_num)
  · have hle : ∀ x ∈ Set.Icc (0 : ℝ) (Real.pi / 4),
        ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) ≤ Real.exp κ * (1 - φ x) := by
      intro x hx
      have hφ1 : φ x ≤ 1 := (phi_lt_one hx).le
      have h1 : ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) ≤
          ∫ _ in φ x..(1 : ℝ), Real.exp κ := by
        refine intervalIntegral.integral_mono_on hφ1
          ((by fun_prop : Continuous (fun u => Real.exp (κ * u))).intervalIntegrable _ _)
          intervalIntegrable_const ?_
        intro u hu
        refine Real.exp_le_exp.mpr ?_
        calc κ * u ≤ κ * 1 := mul_le_mul_of_nonneg_left hu.2 hκ
          _ = κ := mul_one κ
      simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h1
    have hint : ∫ x in (0 : ℝ)..(Real.pi / 4), ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) ≤
        ∫ x in (0 : ℝ)..(Real.pi / 4), Real.exp κ * (1 - φ x) :=
      intervalIntegral.integral_mono_on hpi4
        ((continuousOn_pieceA_integrand κ).intervalIntegrable_of_Icc hpi4)
        ((continuous_const.mul (continuous_const.sub continuous_phi)).intervalIntegrable _ _) hle
    rw [intervalIntegral.integral_const_mul] at hint
    change 48 * ∫ x in (0 : ℝ)..(Real.pi / 4), ∫ u in φ x..(1 : ℝ), Real.exp (κ * u) ≤
      4 * Real.pi * Real.exp κ
    calc 48 * ∫ x in (0 : ℝ)..(Real.pi / 4), ∫ u in φ x..(1 : ℝ), Real.exp (κ * u)
        ≤ 48 * (Real.exp κ * ∫ x in (0 : ℝ)..(Real.pi / 4), (1 - φ x)) :=
            mul_le_mul_of_nonneg_left hint (by norm_num)
      _ = Real.exp κ * (48 * ∫ x in (0 : ℝ)..(Real.pi / 4), (1 - φ x)) := by ring
      _ = 4 * Real.pi * Real.exp κ := by rw [hmass]; ring

theorem OMA.solution : type_of% @OMA.S_mo_465964.main :=
  ⟨part1, part2a, part2b, part3, part4_hasSum,
    seriesCoeff_zero, expTrigIntegral_zero, seriesCoeff_one, seriesCoeff_two, part5⟩
