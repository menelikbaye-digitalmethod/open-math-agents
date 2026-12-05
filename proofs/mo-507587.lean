import OMAStatements.S_mo_507587
import Mathlib

namespace OMA.P_mo_507587

open MeasureTheory Filter Topology
open scoped FourierTransform ContDiff RealInnerProductSpace

abbrev Plane := OMA.S_mo_507587.Plane

/-- The 1D Fejér kernel `φ(t) = sinc(π t)²`. -/
noncomputable def φ (t : ℝ) : ℝ := (Real.sinc (Real.pi * t)) ^ 2

/-- Building block `g(u, v) = sin(2π (4/5) u) φ(u/10) φ(v/10)`. -/
noncomputable def g (u v : ℝ) : ℝ :=
  Real.sin (2 * Real.pi * (4 / 5) * u) * φ (u / 10) * φ (v / 10)

/-- The `D₄`-symmetric counterexample `f`. -/
noncomputable def f (p : Plane) : ℝ :=
  g (p 0 - 100) (p 1) + g (-p 0 - 100) (p 1) + g (p 1 - 100) (p 0) + g (-p 1 - 100) (p 0)

/-! ### Smoothness and basic properties of `φ` -/

lemma contDiff_sinc : ContDiff ℝ ∞ Real.sinc := by
  refine contDiff_iff_contDiffAt.mpr fun x => ?_
  by_cases hx : x = 0
  · subst hx
    obtain ⟨p, hp⟩ := Real.analyticAt_sin (x := 0)
    have h0 : AnalyticAt ℝ Real.sinc 0 :=
      ⟨p.fslope, by rw [Real.sinc_eq_dslope]; exact hp.has_fpower_series_dslope_fslope⟩
    exact h0.contDiffAt
  · have hEq : Real.sinc =ᶠ[𝓝 x] fun t => Real.sin t / t := by
      filter_upwards [eventually_ne_nhds hx] with t ht
      exact Real.sinc_of_ne_zero ht
    exact ((Real.contDiff_sin.contDiffAt.div contDiffAt_id hx).congr_of_eventuallyEq hEq)

lemma contDiff_φ : ContDiff ℝ ∞ φ :=
  (contDiff_sinc.comp (contDiff_const.mul contDiff_id)).pow 2

lemma φ_zero : φ 0 = 1 := by
  simp [φ]

lemma φ_neg (t : ℝ) : φ (-t) = φ t := by
  simp [φ, mul_neg, Real.sinc_neg]

lemma φ_nonneg (t : ℝ) : 0 ≤ φ t :=
  sq_nonneg _

lemma φ_le_one (t : ℝ) : φ t ≤ 1 := by
  unfold φ
  have h := Real.abs_sinc_le_one (Real.pi * t)
  nlinarith [sq_abs (Real.sinc (Real.pi * t)), abs_nonneg (Real.sinc (Real.pi * t))]

lemma φ_le_inv_sq {t : ℝ} (ht : t ≠ 0) : φ t ≤ 1 / (Real.pi * t) ^ 2 := by
  have hne : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
  rw [φ, Real.sinc_of_ne_zero hne, div_pow]
  exact div_le_div_of_nonneg_right (Real.sin_sq_le_one _) (sq_nonneg _)

lemma φ_int_eq_zero {n : ℤ} (hn : n ≠ 0) : φ (n : ℝ) = 0 := by
  have hne : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
  rw [φ, Real.sinc_of_ne_zero hne, mul_comm, Real.sin_int_mul_pi, zero_div, zero_pow two_ne_zero]

lemma hasDerivAt_φ_zero : HasDerivAt φ 0 0 := by
  have hd : HasDerivAt φ (deriv φ 0) 0 :=
    (contDiff_φ.differentiable (by simp) 0).hasDerivAt
  have hd0 : HasDerivAt φ (deriv φ 0) (-0) := by simpa using hd
  have hneg : HasDerivAt (φ ∘ Neg.neg) (-deriv φ 0) 0 :=
    (hd0.comp (0 : ℝ) (hasDerivAt_neg (0 : ℝ))).congr_deriv (by ring)
  have heq : (φ ∘ Neg.neg) = φ := funext φ_neg
  rw [heq] at hneg
  have h0 : deriv φ 0 = 0 := by linarith [hd.unique hneg]
  rwa [h0] at hd

lemma hasDerivAt_φ_int {n : ℤ} (hn : n ≠ 0) : HasDerivAt φ 0 (n : ℝ) := by
  let h : ℝ → ℝ := fun t => Real.sinc (Real.pi * t)
  have hd : DifferentiableAt ℝ h (n : ℝ) :=
    (contDiff_sinc.comp (contDiff_const.mul contDiff_id)).differentiable (by simp) (n : ℝ)
  have hval : h (n : ℝ) = 0 := by
    have hne : Real.pi * (n : ℝ) ≠ 0 := mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hn)
    show Real.sinc (Real.pi * (n : ℝ)) = 0
    rw [Real.sinc_of_ne_zero hne, mul_comm, Real.sin_int_mul_pi, zero_div]
  have hsq : HasDerivAt φ (2 * h (n : ℝ) ^ (2 - 1) * deriv h (n : ℝ)) (n : ℝ) :=
    hd.hasDerivAt.pow 2
  exact hsq.congr_deriv (by simp [hval])

/-! ### Smoothness, symmetry, and uniform bound for `f` -/

lemma contDiff_g_comp {u v : Plane → ℝ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) :
    ContDiff ℝ ∞ (fun p => g (u p) (v p)) := by
  unfold g
  exact ((Real.contDiff_sin.comp (contDiff_const.mul hu)).mul
    (contDiff_φ.comp (hu.div_const 10))).mul (contDiff_φ.comp (hv.div_const 10))

lemma contDiff_f : ContDiff ℝ ∞ f := by
  have h0 : ContDiff ℝ ∞ (fun p : Plane => p 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
  have h1 : ContDiff ℝ ∞ (fun p : Plane => p 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : Plane →L[ℝ] ℝ).contDiff
  unfold f
  exact (((contDiff_g_comp (h0.sub contDiff_const) h1).add
    (contDiff_g_comp (h0.neg.sub contDiff_const) h1)).add
    (contDiff_g_comp (h1.sub contDiff_const) h0)).add
    (contDiff_g_comp (h1.neg.sub contDiff_const) h0)

lemma g_neg_right (u v : ℝ) : g u (-v) = g u v := by
  simp [g, neg_div, φ_neg]

lemma squareSymmetric_f : OMA.S_mo_507587.squareSymmetric f := by
  constructor
  · intro x y
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one, neg_neg, g_neg_right]
    ring
  · intro x y
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring

lemma abs_g_le_one (u v : ℝ) : |g u v| ≤ 1 := by
  unfold g
  rw [abs_mul, abs_mul, abs_of_nonneg (φ_nonneg _), abs_of_nonneg (φ_nonneg _)]
  have h1 : |Real.sin (2 * Real.pi * (4 / 5) * u)| ≤ 1 := Real.abs_sin_le_one _
  have h2 : φ (u / 10) ≤ 1 := φ_le_one _
  have h3 : φ (v / 10) ≤ 1 := φ_le_one _
  have h20 : 0 ≤ φ (u / 10) := φ_nonneg _
  have h30 : 0 ≤ φ (v / 10) := φ_nonneg _
  calc |Real.sin (2 * Real.pi * (4 / 5) * u)| * φ (u / 10) * φ (v / 10)
      ≤ 1 * 1 * 1 := by gcongr
    _ = 1 := by norm_num

lemma φ_div_ten_le_inv_200 {w : ℝ} (hw : 50 ≤ |w|) : φ (w / 10) ≤ 1 / 200 := by
  have hw_ne : w / 10 ≠ 0 := by
    intro h
    have : w = 0 := by linarith
    simp [this] at hw
    linarith
  have hle := φ_le_inv_sq hw_ne
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have habs : (5 : ℝ) ≤ |w / 10| := by
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
    linarith
  have hsq : (200 : ℝ) ≤ (Real.pi * (w / 10)) ^ 2 := by
    have h1 : (15 : ℝ) ≤ Real.pi * |w / 10| := by nlinarith
    have h2 : (Real.pi * |w / 10|) ^ 2 = (Real.pi * (w / 10)) ^ 2 := by
      rw [mul_pow, mul_pow, sq_abs]
    nlinarith
  have hinv : 1 / (Real.pi * (w / 10)) ^ 2 ≤ 1 / 200 :=
    one_div_le_one_div_of_le (by norm_num) hsq
  exact hle.trans hinv

lemma abs_g_le_inv_200 {u v : ℝ} (h : 50 ≤ |u| ∨ 50 ≤ |v|) : |g u v| ≤ 1 / 200 := by
  unfold g
  rw [abs_mul, abs_mul, abs_of_nonneg (φ_nonneg _), abs_of_nonneg (φ_nonneg _)]
  have hsin : |Real.sin (2 * Real.pi * (4 / 5) * u)| ≤ 1 := Real.abs_sin_le_one _
  have hu0 : 0 ≤ φ (u / 10) := φ_nonneg _
  have hv0 : 0 ≤ φ (v / 10) := φ_nonneg _
  have hu1 : φ (u / 10) ≤ 1 := φ_le_one _
  have hv1 : φ (v / 10) ≤ 1 := φ_le_one _
  rcases h with hu | hv
  · have hu' := φ_div_ten_le_inv_200 hu
    calc |Real.sin (2 * Real.pi * (4 / 5) * u)| * φ (u / 10) * φ (v / 10)
        ≤ 1 * (1 / 200) * 1 := by gcongr
      _ = 1 / 200 := by norm_num
  · have hv' := φ_div_ten_le_inv_200 hv
    calc |Real.sin (2 * Real.pi * (4 / 5) * u)| * φ (u / 10) * φ (v / 10)
        ≤ 1 * 1 * (1 / 200) := by gcongr
      _ = 1 / 200 := by norm_num

lemma abs_f_le_bound (p : Plane) : |f p| ≤ 203 / 200 := by
  set x := p 0
  set y := p 1
  have htri : |f p| ≤ |g (x - 100) y| + |g (-x - 100) y| + |g (y - 100) x| + |g (-y - 100) x| := by
    unfold f
    calc |g (x - 100) y + g (-x - 100) y + g (y - 100) x + g (-y - 100) x|
        ≤ |g (x - 100) y + g (-x - 100) y + g (y - 100) x| + |g (-y - 100) x| := abs_add_le _ _
      _ ≤ |g (x - 100) y + g (-x - 100) y| + |g (y - 100) x| + |g (-y - 100) x| := by
            linarith [abs_add_le (g (x - 100) y + g (-x - 100) y) (g (y - 100) x)]
      _ ≤ |g (x - 100) y| + |g (-x - 100) y| + |g (y - 100) x| + |g (-y - 100) x| := by
            linarith [abs_add_le (g (x - 100) y) (g (-x - 100) y)]
  by_cases h1 : |x - 100| < 50 ∧ |y| < 50
  · rcases h1 with ⟨hx, hy⟩
    rw [abs_lt] at hx hy
    have h2 : |g (-x - 100) y| ≤ 1 / 200 := abs_g_le_inv_200 (Or.inl (by rw [le_abs]; right; linarith))
    have h3 : |g (y - 100) x| ≤ 1 / 200 := abs_g_le_inv_200 (Or.inr (by rw [le_abs]; left; linarith))
    have h4 : |g (-y - 100) x| ≤ 1 / 200 := abs_g_le_inv_200 (Or.inr (by rw [le_abs]; left; linarith))
    linarith [abs_g_le_one (x - 100) y]
  · have h1' : |g (x - 100) y| ≤ 1 / 200 := by
      apply abs_g_le_inv_200
      by_contra hnot
      push Not at hnot
      exact h1 hnot
    by_cases h2 : |-x - 100| < 50 ∧ |y| < 50
    · rcases h2 with ⟨hx, hy⟩
      rw [abs_lt] at hx hy
      have h3 : |g (y - 100) x| ≤ 1 / 200 := abs_g_le_inv_200 (Or.inr (by rw [le_abs]; right; linarith))
      have h4 : |g (-y - 100) x| ≤ 1 / 200 := abs_g_le_inv_200 (Or.inr (by rw [le_abs]; right; linarith))
      linarith [abs_g_le_one (-x - 100) y]
    · have h2' : |g (-x - 100) y| ≤ 1 / 200 := by
        apply abs_g_le_inv_200
        by_contra hnot
        push Not at hnot
        exact h2 hnot
      by_cases h3 : |y - 100| < 50 ∧ |x| < 50
      · rcases h3 with ⟨hy, _⟩
        rw [abs_lt] at hy
        have h4 : |g (-y - 100) x| ≤ 1 / 200 := abs_g_le_inv_200 (Or.inl (by rw [le_abs]; right; linarith))
        linarith [abs_g_le_one (y - 100) x]
      · have h3' : |g (y - 100) x| ≤ 1 / 200 := by
          apply abs_g_le_inv_200
          by_contra hnot
          push Not at hnot
          exact h3 hnot
        linarith [abs_g_le_one (-y - 100) x]

/-! ### Derivative at `(100, 0)` along axis `0` -/

lemma hasDerivAt_f_slice :
    HasDerivAt (fun t : ℝ => f !₂[t, 0]) ((8 / 5) * Real.pi) 100 := by
  have hslice : (fun t : ℝ => f !₂[t, 0]) =
      fun t => g (t - 100) 0 + g (-t - 100) 0 + g (-100) t + g (-100) t := by
    ext t
    simp [f]
  rw [hslice]
  -- Term 1: g (t - 100) 0 = sin(2π (4/5) (t - 100)) * φ((t - 100)/10) * φ 0
  have h1 : HasDerivAt (fun t : ℝ => g (t - 100) 0) ((8 / 5) * Real.pi) 100 := by
    have hlin : HasDerivAt (fun t : ℝ => t - 100) 1 100 := (hasDerivAt_id (100 : ℝ)).sub_const 100
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (4 / 5) * (t - 100)))
        (Real.cos (2 * Real.pi * (4 / 5) * (100 - 100)) * (2 * Real.pi * (4 / 5) * 1)) 100 := by
      have harg := hlin.const_mul (2 * Real.pi * (4 / 5))
      exact Real.hasDerivAt_sin _ |>.comp 100 harg
    have hφ : HasDerivAt (fun t : ℝ => φ ((t - 100) / 10)) (0 * (1 / 10)) 100 := by
      have harg : HasDerivAt (fun t : ℝ => (t - 100) / 10) (1 / 10) 100 := hlin.div_const 10
      have hφ0 : HasDerivAt φ 0 ((100 - 100 : ℝ) / 10) := by
        simpa [show ((100 - 100 : ℝ) / 10) = 0 by norm_num] using hasDerivAt_φ_zero
      exact hφ0.comp 100 harg
    have hprod : HasDerivAt (fun t : ℝ => g (t - 100) 0)
        ((Real.cos (2 * Real.pi * (4 / 5) * (100 - 100)) * (2 * Real.pi * (4 / 5) * 1) *
            φ ((100 - 100) / 10) +
          Real.sin (2 * Real.pi * (4 / 5) * (100 - 100)) * (0 * (1 / 10))) * φ (0 / 10)) 100 :=
      (hsin.mul hφ).mul_const (φ (0 / 10))
    refine hprod.congr_deriv ?_
    simp [φ_zero]
    ring
  -- Term 2: g (-t - 100) 0 at t = 100 has (-100 - 100)/10 = -20
  have h2 : HasDerivAt (fun t : ℝ => g (-t - 100) 0) 0 100 := by
    have hlin : HasDerivAt (fun t : ℝ => -t - 100) (-1) 100 :=
      (hasDerivAt_neg (100 : ℝ)).sub_const 100
    have hsin : HasDerivAt (fun t : ℝ => Real.sin (2 * Real.pi * (4 / 5) * (-t - 100)))
        (Real.cos (2 * Real.pi * (4 / 5) * (-100 - 100)) * (2 * Real.pi * (4 / 5) * (-1))) 100 :=
      (Real.hasDerivAt_sin _).comp 100 (hlin.const_mul (2 * Real.pi * (4 / 5)))
    have harg : HasDerivAt (fun t : ℝ => (-t - 100) / 10) (-1 / 10) 100 := hlin.div_const 10
    have h20 : (-100 - 100 : ℝ) / 10 = ((-20 : ℤ) : ℝ) := by norm_num
    have hφ20 : HasDerivAt φ 0 ((-100 - 100 : ℝ) / 10) := by
      rw [h20]; exact hasDerivAt_φ_int (by decide)
    have hφval : φ ((-100 - 100 : ℝ) / 10) = 0 := by
      rw [h20]; exact φ_int_eq_zero (by decide)
    have hφ := hφ20.comp 100 harg
    have hprod : HasDerivAt (fun t : ℝ => g (-t - 100) 0)
        ((Real.cos (2 * Real.pi * (4 / 5) * (-100 - 100)) * (2 * Real.pi * (4 / 5) * (-1)) *
            φ ((-100 - 100) / 10) +
          Real.sin (2 * Real.pi * (4 / 5) * (-100 - 100)) * (0 * (-1 / 10))) * φ (0 / 10)) 100 :=
      (hsin.mul hφ).mul_const (φ (0 / 10))
    refine hprod.congr_deriv ?_
    simp [hφval]
  -- Terms 3 and 4: g (-100) t = 0 identically since φ(-100/10) = φ(-10) = 0
  have h34 : (fun t : ℝ => g (-100) t) = fun _ => 0 := by
    ext t
    have h10 : φ ((-100 : ℝ) / 10) = 0 := by
      rw [show (-100 : ℝ) / 10 = ((-10 : ℤ) : ℝ) by norm_num]
      exact φ_int_eq_zero (n := -10) (by decide)
    simp [g, h10]
  have h3 : HasDerivAt (fun t : ℝ => g (-100) t) 0 100 := by
    rw [h34]; exact hasDerivAt_const 100 0
  have hsum : HasDerivAt
      (fun t => g (t - 100) 0 + g (-t - 100) 0 + g (-100) t + g (-100) t)
      (((8 / 5) * Real.pi + 0) + 0 + 0) 100 :=
    ((h1.add h2).add h3).add h3
  exact hsum.congr_deriv (by ring)

lemma fderiv_f_at_point :
    fderiv ℝ f !₂[100, 0] (EuclideanSpace.single (0 : Fin 2) 1) = (8 / 5) * Real.pi := by
  let γ : ℝ → Plane := fun t => !₂[t, 0]
  have hγ_eq : γ = fun t => t • EuclideanSpace.single (0 : Fin 2) 1 := by
    ext t i
    fin_cases i <;> simp [γ]
  have hγ_deriv : HasDerivAt γ (EuclideanSpace.single (0 : Fin 2) 1) 100 := by
    rw [hγ_eq]
    simpa using (hasDerivAt_id (100 : ℝ)).smul_const (EuclideanSpace.single (0 : Fin 2) 1)
  have hf_diff : DifferentiableAt ℝ f (γ 100) :=
    contDiff_f.differentiable (by simp) _
  have hcomp : HasDerivAt (f ∘ γ) (fderiv ℝ f !₂[100, 0] (EuclideanSpace.single (0 : Fin 2) 1)) 100 :=
    hf_diff.hasFDerivAt.comp_hasDerivAt 100 hγ_deriv
  exact hcomp.unique hasDerivAt_f_slice

/-! ### Integral representation of `φ` and `frequencyBall f 1` -/

lemma φ_eq_intervalIntegral (t : ℝ) :
    φ t = ∫ ξ in (-1 : ℝ)..1, (1 - |ξ|) * Real.cos (2 * Real.pi * ξ * t) := by
  let h : ℝ → ℝ := fun ξ => (1 - |ξ|) * Real.cos (2 * Real.pi * ξ * t)
  have hcont : Continuous h := by fun_prop
  have hsplit : ∫ ξ in (-1 : ℝ)..1, h ξ = (∫ ξ in (-1 : ℝ)..0, h ξ) + ∫ ξ in (0 : ℝ)..1, h ξ :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have heven : ∫ ξ in (-1 : ℝ)..0, h ξ = ∫ ξ in (0 : ℝ)..1, h ξ := by
    have hcomp := intervalIntegral.integral_comp_neg (f := h) (a := (-1 : ℝ)) (b := 0)
    simp only [neg_zero, neg_neg] at hcomp
    have hneg : ∀ ξ, h (-ξ) = h ξ := fun ξ => by
      simp only [h, abs_neg]
      rw [show 2 * Real.pi * -ξ * t = -(2 * Real.pi * ξ * t) by ring, Real.cos_neg]
    simp_rw [hneg] at hcomp
    exact hcomp
  have hcongr : ∫ ξ in (0 : ℝ)..1, h ξ =
      ∫ ξ in (0 : ℝ)..1, (1 - ξ) * Real.cos (2 * Real.pi * ξ * t) := by
    refine intervalIntegral.integral_congr fun ξ hξ => ?_
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hξ
    simp only [h, abs_of_nonneg hξ.1]
  rw [hsplit, heven, ← two_mul, hcongr]
  by_cases ht : t = 0
  · subst ht
    simp only [mul_zero, Real.cos_zero, mul_one, φ_zero]
    have hF : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ => x - x ^ 2 / 2) (1 - ξ) ξ := fun ξ _ => by
      have h1 : HasDerivAt (fun x : ℝ => x) 1 ξ := hasDerivAt_id ξ
      have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 2) ((2 * ξ ^ 1) / 2) ξ :=
        ((hasDerivAt_pow 2 ξ).div_const 2)
      exact (h1.sub h2).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
      ((continuous_const.sub continuous_id).intervalIntegrable _ _)]
    norm_num
  · set c : ℝ := 2 * Real.pi * t
    have hc : c ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) ht
    let F : ℝ → ℝ := fun ξ => (1 - ξ) * Real.sin (c * ξ) / c - Real.cos (c * ξ) / c ^ 2
    have hF : ∀ ξ ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt F ((1 - ξ) * Real.cos (2 * Real.pi * ξ * t)) ξ := fun ξ _ => by
      have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) ξ :=
        (hasDerivAt_const ξ (1 : ℝ)).sub (hasDerivAt_id ξ) |>.congr_deriv (by ring)
      have hcξ : HasDerivAt (fun x : ℝ => c * x) c ξ := by
        simpa using (hasDerivAt_id ξ).const_mul c
      have hsin : HasDerivAt (fun x : ℝ => Real.sin (c * x)) (Real.cos (c * ξ) * c) ξ :=
        (Real.hasDerivAt_sin (c * ξ)).comp ξ hcξ
      have hcos : HasDerivAt (fun x : ℝ => Real.cos (c * x)) (-Real.sin (c * ξ) * c) ξ :=
        (Real.hasDerivAt_cos (c * ξ)).comp ξ hcξ
      have htot : HasDerivAt F
          ((-1 * Real.sin (c * ξ) + (1 - ξ) * (Real.cos (c * ξ) * c)) / c -
            (-Real.sin (c * ξ) * c) / c ^ 2) ξ :=
        ((h1.mul hsin).div_const c).sub (hcos.div_const (c ^ 2))
      refine htot.congr_deriv ?_
      have harg : 2 * Real.pi * ξ * t = c * ξ := by simp only [c]; ring
      rw [harg]
      field_simp [hc]
      ring
    have hint : IntervalIntegrable (fun ξ => (1 - ξ) * Real.cos (2 * Real.pi * ξ * t)) volume 0 1 := by
      exact (Continuous.intervalIntegrable (by fun_prop) _ _)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint]
    have hpi_ne : Real.pi * t ≠ 0 := mul_ne_zero Real.pi_ne_zero ht
    have hcos2 : Real.cos (2 * (Real.pi * t)) = 1 - 2 * Real.sin (Real.pi * t) ^ 2 := by
      linarith [Real.cos_two_mul' (Real.pi * t), Real.sin_sq_add_cos_sq (Real.pi * t)]
    simp only [F, sub_self, zero_mul, zero_div, sub_zero, mul_one, mul_zero, Real.sin_zero,
      Real.cos_zero]
    rw [show c = 2 * (Real.pi * t) by simp only [c]; ring, hcos2, φ,
      Real.sinc_of_ne_zero hpi_ne]
    field_simp [hpi_ne]
    ring

lemma integral_sin_odd_eq_zero (t : ℝ) :
    ∫ ξ in (-1 : ℝ)..1, (1 - |ξ|) * Real.sin (2 * Real.pi * ξ * t) = 0 := by
  let h : ℝ → ℝ := fun ξ => (1 - |ξ|) * Real.sin (2 * Real.pi * ξ * t)
  have hcomp := intervalIntegral.integral_comp_neg (f := h) (a := (-1 : ℝ)) (b := 1)
  simp only [neg_neg] at hcomp
  have hodd : ∀ ξ, h (-ξ) = -h ξ := fun ξ => by
    simp only [h, abs_neg]
    rw [show 2 * Real.pi * -ξ * t = -(2 * Real.pi * ξ * t) by ring, Real.sin_neg]
    ring
  simp_rw [hodd, intervalIntegral.integral_neg] at hcomp
  linarith

lemma φ_complex_eq_setIntegral (t : ℝ) :
    (φ t : ℂ) = ∫ ξ in Set.Icc (-1 : ℝ) 1,
      ((1 - |ξ| : ℝ) : ℂ) * Complex.exp ((↑(2 * Real.pi * ξ * t) : ℂ) * Complex.I) := by
  have h1 : ∀ ξ : ℝ,
      ((1 - |ξ| : ℝ) : ℂ) * Complex.exp ((↑(2 * Real.pi * ξ * t) : ℂ) * Complex.I) =
      (((1 - |ξ|) * Real.cos (2 * Real.pi * ξ * t) : ℝ) : ℂ) +
      (((1 - |ξ|) * Real.sin (2 * Real.pi * ξ * t) : ℝ) : ℂ) * Complex.I := fun ξ => by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast
    ring
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]
  simp_rw [h1]
  have hint1 : IntervalIntegrable
      (fun ξ : ℝ => (((1 - |ξ|) * Real.cos (2 * Real.pi * ξ * t) : ℝ) : ℂ)) volume (-1) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  have hint2 : IntervalIntegrable
      (fun ξ : ℝ => (((1 - |ξ|) * Real.sin (2 * Real.pi * ξ * t) : ℝ) : ℂ) * Complex.I) volume (-1) 1 :=
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_add hint1 hint2, intervalIntegral.integral_mul_const,
    intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
    ← φ_eq_intervalIntegral, integral_sin_odd_eq_zero]
  simp

abbrev K : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1

lemma isCompact_K : IsCompact K :=
  isCompact_Icc.prod isCompact_Icc

lemma integral_fourier_plane_wave_avg
    (test : SchwartzMap Plane ℂ)
    (hdisj : Disjoint (tsupport (test : Plane → ℂ)) (Metric.closedBall (0 : Plane) 1))
    (w : ℝ × ℝ → ℂ) (hw : Continuous w)
    (q : ℝ × ℝ → Plane) (hq : Continuous q)
    (hq_norm : ∀ z ∈ K, ‖q z‖ ≤ 1) :
    (∫ p : Plane,
      (∫ z in K, w z * Complex.exp ((↑(2 * Real.pi * ⟪p, q z⟫) : ℂ) * Complex.I)) *
        (𝓕 test) p) = 0 := by
  have hpush : ∀ p : Plane,
      (∫ z in K, w z * Complex.exp ((↑(2 * Real.pi * ⟪p, q z⟫) : ℂ) * Complex.I)) * (𝓕 test) p =
      ∫ z in K, w z * Complex.exp ((↑(2 * Real.pi * ⟪p, q z⟫) : ℂ) * Complex.I) * (𝓕 test) p :=
    fun p => (MeasureTheory.integral_mul_const _ _).symm
  simp_rw [hpush]
  -- Fubini integrability
  obtain ⟨C, hC⟩ := isCompact_K.exists_bound_of_continuousOn hw.continuousOn
  have hfin : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact isCompact_K.measure_lt_top⟩
  have hdom : Integrable (fun pz : Plane × (ℝ × ℝ) => C * ‖(𝓕 test) pz.1‖ * (1 : ℝ))
      (volume.prod (volume.restrict K)) :=
    ((𝓕 test).integrable.norm.const_mul C).mul_prod (integrable_const (1 : ℝ))
  have hint : Integrable
      (Function.uncurry fun (p : Plane) (z : ℝ × ℝ) =>
        w z * Complex.exp ((↑(2 * Real.pi * ⟪p, q z⟫) : ℂ) * Complex.I) * (𝓕 test) p)
      (volume.prod (volume.restrict K)) := by
    refine hdom.mono' ?_ ?_
    · have hcont : Continuous fun pz : Plane × (ℝ × ℝ) =>
          w pz.2 * Complex.exp ((↑(2 * Real.pi * ⟪pz.1, q pz.2⟫) : ℂ) * Complex.I) *
            (𝓕 test) pz.1 := by
        have hinner : Continuous fun pz : Plane × (ℝ × ℝ) => ⟪pz.1, q pz.2⟫ :=
          continuous_fst.inner (hq.comp continuous_snd)
        have hexp : Continuous fun pz : Plane × (ℝ × ℝ) =>
            Complex.exp ((↑(2 * Real.pi * ⟪pz.1, q pz.2⟫) : ℂ) * Complex.I) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul hinner)).mul continuous_const)
        exact ((hw.comp continuous_snd).mul hexp).mul ((𝓕 test).continuous.comp continuous_fst)
      exact hcont.aestronglyMeasurable
    · have hae : ∀ᵐ pz : Plane × (ℝ × ℝ) ∂(volume.prod (volume.restrict K)), pz.2 ∈ K := by
        rw [Measure.ae_prod_iff_ae_ae (measurable_snd isCompact_K.measurableSet)]
        filter_upwards with _
        exact ae_restrict_mem isCompact_K.measurableSet
      filter_upwards [hae] with ⟨p, z⟩ hpz
      simp only [Function.uncurry_apply_pair, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
      exact mul_le_mul_of_nonneg_right (hC z hpz) (norm_nonneg _)
  rw [MeasureTheory.integral_integral_swap hint]
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun z hz => ?_
  have hmul : (fun p : Plane =>
      w z * Complex.exp ((↑(2 * Real.pi * ⟪p, q z⟫) : ℂ) * Complex.I) * (𝓕 test) p) =
      fun p => w z * (Complex.exp ((↑(2 * Real.pi * ⟪p, q z⟫) : ℂ) * Complex.I) * (𝓕 test) p) := by
    ext p; ring
  rw [hmul, MeasureTheory.integral_const_mul]
  have hinv : (∫ p : Plane,
      Complex.exp ((↑(2 * Real.pi * ⟪p, q z⟫) : ℂ) * Complex.I) * (𝓕 test) p) = test (q z) := by
    let ft : SchwartzMap Plane ℂ := 𝓕 test
    have h1 := Real.fourierInv_eq' (ft : Plane → ℂ) (q z)
    simp only [smul_eq_mul] at h1
    rw [← h1]
    have h2 : 𝓕⁻ (ft : Plane → ℂ) (q z) = (𝓕⁻ ft) (q z) :=
      congrFun (SchwartzMap.fourierInv_coe ft).symm (q z)
    rw [h2]
    exact congrFun (congrArg DFunLike.coe (FourierPair.fourierInv_fourier_eq test)) (q z)
  have hzero : test (q z) = 0 := by
    have hmem : q z ∈ Metric.closedBall (0 : Plane) 1 :=
      mem_closedBall_zero_iff.mpr (hq_norm z hz)
    exact image_eq_zero_of_notMem_tsupport (Set.disjoint_right.mp hdisj hmem)
  rw [hinv, hzero, mul_zero]

/-- An oriented term `g(⟪p, e₁⟫ - 100, ⟪p, e₂⟫)`. -/
noncomputable def gOrth (e₁ e₂ : Plane) (p : Plane) : ℝ :=
  g (⟪p, e₁⟫ - 100) ⟪p, e₂⟫

lemma integral_gOrth_fourier_eq_zero
    (e₁ e₂ : Plane) (horth : ∀ a b : ℝ, ‖a • e₁ + b • e₂‖ ^ 2 = a ^ 2 + b ^ 2)
    (test : SchwartzMap Plane ℂ)
    (hdisj : Disjoint (tsupport (test : Plane → ℂ)) (Metric.closedBall (0 : Plane) 1)) :
    (∫ p : Plane, (gOrth e₁ e₂ p : ℂ) * (𝓕 test) p) = 0 := by
  let w : ℝ → ℝ × ℝ → ℂ := fun s z =>
    (((1 - |z.1|) * (1 - |z.2|) : ℝ) : ℂ) / (2 * Complex.I) *
      Complex.exp ((↑(2 * Real.pi * (s * (4 / 5) + z.1 / 10) * (-100)) : ℂ) * Complex.I)
  let q : ℝ → ℝ × ℝ → Plane := fun s z =>
    (s * (4 / 5) + z.1 / 10) • e₁ + (z.2 / 10) • e₂
  let I : ℝ → Plane → ℂ := fun s p =>
    ∫ z in K, w s z * Complex.exp ((↑(2 * Real.pi * ⟪p, q s z⟫) : ℂ) * Complex.I)
  have hdecomp : ∀ p : Plane, (gOrth e₁ e₂ p : ℂ) = I 1 p - I (-1) p := fun p => by
    set u := ⟪p, e₁⟫ - 100
    set v := ⟪p, e₂⟫
    have hφu := φ_complex_eq_setIntegral (u / 10)
    have hφv := φ_complex_eq_setIntegral (v / 10)
    have hprod : (φ (u / 10) : ℂ) * (φ (v / 10) : ℂ) =
        ∫ z in K, (((1 - |z.1|) * (1 - |z.2|) : ℝ) : ℂ) *
          Complex.exp ((↑(2 * Real.pi * ((z.1 / 10) * u + (z.2 / 10) * v)) : ℂ) * Complex.I) := by
      rw [hφu, hφv, ← MeasureTheory.integral_prod_mul, Measure.prod_restrict, ← Measure.volume_eq_prod]
      refine MeasureTheory.setIntegral_congr_fun isCompact_K.measurableSet fun z _ => ?_
      have hexp : Complex.exp ((↑(2 * Real.pi * z.1 * (u / 10)) : ℂ) * Complex.I) *
          Complex.exp ((↑(2 * Real.pi * z.2 * (v / 10)) : ℂ) * Complex.I) =
          Complex.exp ((↑(2 * Real.pi * ((z.1 / 10) * u + (z.2 / 10) * v)) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      calc ((1 - |z.1| : ℝ) : ℂ) * Complex.exp ((↑(2 * Real.pi * z.1 * (u / 10)) : ℂ) * Complex.I) *
            (((1 - |z.2| : ℝ) : ℂ) * Complex.exp ((↑(2 * Real.pi * z.2 * (v / 10)) : ℂ) * Complex.I))
          = ((1 - |z.1| : ℝ) : ℂ) * ((1 - |z.2| : ℝ) : ℂ) *
            (Complex.exp ((↑(2 * Real.pi * z.1 * (u / 10)) : ℂ) * Complex.I) *
              Complex.exp ((↑(2 * Real.pi * z.2 * (v / 10)) : ℂ) * Complex.I)) := by ring
        _ = (((1 - |z.1|) * (1 - |z.2|) : ℝ) : ℂ) *
            Complex.exp ((↑(2 * Real.pi * ((z.1 / 10) * u + (z.2 / 10) * v)) : ℂ) * Complex.I) := by
            rw [hexp, ← Complex.ofReal_mul (1 - |z.1|) (1 - |z.2|)]
    have hsin : (Real.sin (2 * Real.pi * (4 / 5) * u) : ℂ) =
        Complex.exp ((↑(2 * Real.pi * (1 * (4 / 5)) * u) : ℂ) * Complex.I) / (2 * Complex.I) -
        Complex.exp ((↑(2 * Real.pi * ((-1) * (4 / 5)) * u) : ℂ) * Complex.I) / (2 * Complex.I) := by
      have hpos : (↑(2 * Real.pi * (1 * (4 / 5)) * u) : ℂ) * Complex.I =
          (↑(2 * Real.pi * (4 / 5) * u) : ℂ) * Complex.I := by push_cast; ring
      have hneg : (↑(2 * Real.pi * (-1 * (4 / 5)) * u) : ℂ) * Complex.I =
          -((↑(2 * Real.pi * (4 / 5) * u) : ℂ) * Complex.I) := by push_cast; ring
      rw [hpos, hneg]
      generalize (2 * Real.pi * (4 / 5) * u : ℝ) = θ
      rw [Complex.ofReal_sin, Complex.sin]
      have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
      field_simp [hI]
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination (Complex.exp (-(↑θ * Complex.I)) - Complex.exp (↑θ * Complex.I)) * hI2
    have hterm : ∀ s : ℝ,
        Complex.exp ((↑(2 * Real.pi * (s * (4 / 5)) * u) : ℂ) * Complex.I) / (2 * Complex.I) *
          ((φ (u / 10) : ℂ) * (φ (v / 10) : ℂ)) = I s p := fun s => by
      rw [hprod, ← MeasureTheory.integral_const_mul]
      refine MeasureTheory.setIntegral_congr_fun isCompact_K.measurableSet fun z _ => ?_
      simp only [w, q]
      have hinner : ⟪p, (s * (4 / 5) + z.1 / 10) • e₁ + (z.2 / 10) • e₂⟫ =
          (s * (4 / 5) + z.1 / 10) * ⟪p, e₁⟫ + (z.2 / 10) * ⟪p, e₂⟫ := by
        rw [inner_add_right, inner_smul_right, inner_smul_right]
      have hexp1 :
          Complex.exp ((↑(2 * Real.pi * (s * (4 / 5)) * u) : ℂ) * Complex.I) *
            Complex.exp ((↑(2 * Real.pi * ((z.1 / 10) * u + (z.2 / 10) * v)) : ℂ) * Complex.I) =
          Complex.exp ((↑(2 * Real.pi * (s * (4 / 5) + z.1 / 10) * (-100)) : ℂ) * Complex.I) *
            Complex.exp ((↑(2 * Real.pi * ⟪p, (s * (4 / 5) + z.1 / 10) • e₁ + (z.2 / 10) • e₂⟫) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add, ← Complex.exp_add, hinner]
        congr 1
        simp only [u, v]
        push_cast
        ring
      calc Complex.exp ((↑(2 * Real.pi * (s * (4 / 5)) * u) : ℂ) * Complex.I) / (2 * Complex.I) *
            ((((1 - |z.1|) * (1 - |z.2|) : ℝ) : ℂ) *
              Complex.exp ((↑(2 * Real.pi * ((z.1 / 10) * u + (z.2 / 10) * v)) : ℂ) * Complex.I))
          = (((1 - |z.1|) * (1 - |z.2|) : ℝ) : ℂ) / (2 * Complex.I) *
            (Complex.exp ((↑(2 * Real.pi * (s * (4 / 5)) * u) : ℂ) * Complex.I) *
              Complex.exp ((↑(2 * Real.pi * ((z.1 / 10) * u + (z.2 / 10) * v)) : ℂ) * Complex.I)) := by ring
        _ = _ := by rw [hexp1]; ring
    change ((Real.sin (2 * Real.pi * (4 / 5) * u) * φ (u / 10) * φ (v / 10) : ℝ) : ℂ) =
      I 1 p - I (-1) p
    rw [Complex.ofReal_mul, Complex.ofReal_mul, mul_assoc, hsin, sub_mul, hterm 1, hterm (-1)]
  have hw_cont : ∀ s : ℝ, Continuous (w s) := fun s => by
    unfold w
    fun_prop
  have hq_cont : ∀ s : ℝ, Continuous (q s) := fun s => by
    unfold q
    fun_prop
  have hq_norm : ∀ s : ℝ, |s| = 1 → ∀ z ∈ K, ‖q s z‖ ≤ 1 := fun s hs z hz => by
    have hz1 : |z.1| ≤ 1 := abs_le.mpr hz.1
    have hz2 : |z.2| ≤ 1 := abs_le.mpr hz.2
    have ha : |s * (4 / 5) + z.1 / 10| ≤ 9 / 10 := by
      calc |s * (4 / 5) + z.1 / 10| ≤ |s * (4 / 5)| + |z.1 / 10| := abs_add_le _ _
        _ = |s| * (4 / 5) + |z.1| / 10 := by
              rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 / 5), abs_div,
                abs_of_pos (by norm_num : (0 : ℝ) < 10)]
        _ ≤ 9 / 10 := by rw [hs]; linarith
    have hb : |z.2 / 10| ≤ 1 / 10 := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 10)]
      linarith
    have hsq : ‖q s z‖ ^ 2 ≤ 1 := by
      rw [horth]
      have ha2 : (s * (4 / 5) + z.1 / 10) ^ 2 ≤ (9 / 10) ^ 2 := by
        nlinarith [sq_abs (s * (4 / 5) + z.1 / 10), abs_nonneg (s * (4 / 5) + z.1 / 10)]
      have hb2 : (z.2 / 10) ^ 2 ≤ (1 / 10) ^ 2 := by
        nlinarith [sq_abs (z.2 / 10), abs_nonneg (z.2 / 10)]
      linarith
    nlinarith [norm_nonneg (q s z)]
  have hI_int : ∀ s : ℝ, Integrable (fun p : Plane => I s p * (𝓕 test) p) := fun s => by
    obtain ⟨C, hC⟩ := isCompact_K.exists_bound_of_continuousOn (hw_cont s).continuousOn
    have hfin : volume K ≠ ⊤ := isCompact_K.measure_lt_top.ne
    have hbound : ∀ p : Plane, ‖I s p‖ ≤ C * (volume K).toReal := fun p => by
      have h1 := MeasureTheory.norm_integral_le_integral_norm (μ := volume.restrict K)
        (fun z => w s z * Complex.exp ((↑(2 * Real.pi * ⟪p, q s z⟫) : ℂ) * Complex.I))
      have hcont_norm : Continuous fun z : ℝ × ℝ =>
          ‖w s z * Complex.exp ((↑(2 * Real.pi * ⟪p, q s z⟫) : ℂ) * Complex.I)‖ := by
        have hinner : Continuous fun z : ℝ × ℝ => ⟪p, q s z⟫ := continuous_const.inner (hq_cont s)
        have hexp : Continuous fun z : ℝ × ℝ =>
            Complex.exp ((↑(2 * Real.pi * ⟪p, q s z⟫) : ℂ) * Complex.I) :=
          Complex.continuous_exp.comp
            ((Complex.continuous_ofReal.comp (continuous_const.mul hinner)).mul continuous_const)
        exact ((hw_cont s).mul hexp).norm
      have h2 : (∫ z in K, ‖w s z * Complex.exp ((↑(2 * Real.pi * ⟪p, q s z⟫) : ℂ) * Complex.I)‖) ≤
          ∫ _ in K, C := by
        refine MeasureTheory.setIntegral_mono_on (hcont_norm.continuousOn.integrableOn_compact isCompact_K)
          (integrableOn_const hfin) isCompact_K.measurableSet fun z hz => ?_
        simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
        exact hC z hz
      calc ‖I s p‖ ≤ ∫ _ in K, C := h1.trans h2
        _ = (volume K).toReal * C := by rw [MeasureTheory.setIntegral_const, smul_eq_mul, Measure.real_def]
        _ = C * (volume K).toReal := mul_comm _ _
    have hcontI : Continuous (I s) := by
      refine continuous_iff_continuousAt.mpr fun p₀ => ?_
      refine MeasureTheory.continuousAt_of_dominated (bound := fun _ => C) ?_ ?_ ?_ ?_
      · exact Eventually.of_forall fun p => (Continuous.aestronglyMeasurable (by fun_prop))
      · exact Eventually.of_forall fun p => by
          filter_upwards [ae_restrict_mem isCompact_K.measurableSet] with z hz
          simp only [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]
          exact hC z hz
      · exact integrableOn_const hfin
      · filter_upwards with z
        exact (Continuous.continuousAt (by fun_prop))
    refine ((𝓕 test).integrable.norm.const_mul (C * (volume K).toReal)).mono'
      (hcontI.mul (𝓕 test).continuous).aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hbound p) (norm_nonneg _)
  have h1 := integral_fourier_plane_wave_avg test hdisj (w 1) (hw_cont 1) (q 1) (hq_cont 1)
    (hq_norm 1 (by norm_num))
  have h2 := integral_fourier_plane_wave_avg test hdisj (w (-1)) (hw_cont (-1)) (q (-1))
    (hq_cont (-1)) (hq_norm (-1) (by norm_num))
  have hsub : (fun p : Plane => (gOrth e₁ e₂ p : ℂ) * (𝓕 test) p) =
      fun p => I 1 p * (𝓕 test) p - I (-1) p * (𝓕 test) p := by
    ext p; rw [hdecomp p, sub_mul]
  rw [hsub, MeasureTheory.integral_sub (hI_int 1) (hI_int (-1)), h1, h2, sub_self]

lemma inner_plane_basis (p : Plane) :
    ⟪p, !₂[(1 : ℝ), 0]⟫ = p 0 ∧
    ⟪p, !₂[(-1 : ℝ), 0]⟫ = -p 0 ∧
    ⟪p, !₂[(0 : ℝ), 1]⟫ = p 1 ∧
    ⟪p, !₂[(0 : ℝ), -1]⟫ = -p 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]

lemma norm_sq_orth_10_01 (a b : ℝ) :
    ‖a • !₂[(1 : ℝ), 0] + b • !₂[(0 : ℝ), 1]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma norm_sq_orth_neg10_01 (a b : ℝ) :
    ‖a • !₂[(-1 : ℝ), 0] + b • !₂[(0 : ℝ), 1]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

lemma norm_sq_orth_01_10 (a b : ℝ) :
    ‖a • !₂[(0 : ℝ), 1] + b • !₂[(1 : ℝ), 0]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]
  ring

lemma norm_sq_orth_0neg1_10 (a b : ℝ) :
    ‖a • !₂[(0 : ℝ), -1] + b • !₂[(1 : ℝ), 0]‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]
  ring

lemma integrable_gOrth_mul_fourier (e₁ e₂ : Plane) (test : SchwartzMap Plane ℂ) :
    Integrable (fun p : Plane => (gOrth e₁ e₂ p : ℂ) * (𝓕 test) p) := by
  have hcont : Continuous (fun p : Plane => (gOrth e₁ e₂ p : ℂ) * (𝓕 test) p) := by
    have hg : Continuous (gOrth e₁ e₂) := by
      have h1 : Continuous (fun p : Plane => ⟪p, e₁⟫ - 100) :=
        (continuous_id.inner continuous_const).sub continuous_const
      have h2 : Continuous (fun p : Plane => ⟪p, e₂⟫) :=
        continuous_id.inner continuous_const
      exact ((Real.continuous_sin.comp (continuous_const.mul h1)).mul
        (contDiff_φ.continuous.comp (h1.div_const 10))).mul
        (contDiff_φ.continuous.comp (h2.div_const 10))
    exact (Complex.continuous_ofReal.comp hg).mul (𝓕 test).continuous
  refine ((𝓕 test).integrable.norm).mono' hcont.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc |gOrth e₁ e₂ p| * ‖(𝓕 test) p‖ ≤ 1 * ‖(𝓕 test) p‖ :=
        mul_le_mul_of_nonneg_right (abs_g_le_one _ _) (norm_nonneg _)
    _ = ‖(𝓕 test) p‖ := one_mul _

lemma frequencyBall_f : OMA.S_mo_507587.frequencyBall f 1 := by
  intro test _ hdisj
  have hf_eq : ∀ p : Plane, (f p : ℂ) * (𝓕 test) p =
      (gOrth !₂[1, 0] !₂[0, 1] p : ℂ) * (𝓕 test) p +
      (gOrth !₂[-1, 0] !₂[0, 1] p : ℂ) * (𝓕 test) p +
      (gOrth !₂[0, 1] !₂[1, 0] p : ℂ) * (𝓕 test) p +
      (gOrth !₂[0, -1] !₂[1, 0] p : ℂ) * (𝓕 test) p := fun p => by
    have ⟨h1, h2, h3, h4⟩ := inner_plane_basis p
    simp only [f, gOrth, h1, h2, h3, h4, Complex.ofReal_add]
    ring
  simp_rw [hf_eq]
  have hi1 := integrable_gOrth_mul_fourier !₂[1, 0] !₂[0, 1] test
  have hi2 := integrable_gOrth_mul_fourier !₂[-1, 0] !₂[0, 1] test
  have hi3 := integrable_gOrth_mul_fourier !₂[0, 1] !₂[1, 0] test
  have hi4 := integrable_gOrth_mul_fourier !₂[0, -1] !₂[1, 0] test
  have hi12 : Integrable (fun p : Plane =>
      (gOrth !₂[1, 0] !₂[0, 1] p : ℂ) * (𝓕 test) p +
      (gOrth !₂[-1, 0] !₂[0, 1] p : ℂ) * (𝓕 test) p) := hi1.add hi2
  have hi123 : Integrable (fun p : Plane =>
      (gOrth !₂[1, 0] !₂[0, 1] p : ℂ) * (𝓕 test) p +
      (gOrth !₂[-1, 0] !₂[0, 1] p : ℂ) * (𝓕 test) p +
      (gOrth !₂[0, 1] !₂[1, 0] p : ℂ) * (𝓕 test) p) := hi12.add hi3
  rw [MeasureTheory.integral_add hi123 hi4,
    MeasureTheory.integral_add hi12 hi3,
    MeasureTheory.integral_add hi1 hi2,
    integral_gOrth_fourier_eq_zero _ _ norm_sq_orth_10_01 test hdisj,
    integral_gOrth_fourier_eq_zero _ _ norm_sq_orth_neg10_01 test hdisj,
    integral_gOrth_fourier_eq_zero _ _ norm_sq_orth_01_10 test hdisj,
    integral_gOrth_fourier_eq_zero _ _ norm_sq_orth_0neg1_10 test hdisj]
  ring

end OMA.P_mo_507587

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_507587.main) := by
  intro h
  have hineq := h 1 (203 / 200) OMA.P_mo_507587.f (by norm_num) (by norm_num)
    OMA.P_mo_507587.contDiff_f OMA.P_mo_507587.squareSymmetric_f
    OMA.P_mo_507587.frequencyBall_f OMA.P_mo_507587.abs_f_le_bound
    !₂[100, 0] 0
  rw [OMA.P_mo_507587.fderiv_f_at_point] at hineq
  have hpi : 0 < Real.pi := Real.pi_pos
  have habs : |(8 / 5 : ℝ) * Real.pi| = (8 / 5 : ℝ) * Real.pi :=
    abs_of_pos (by positivity)
  rw [habs] at hineq
  have hsqrt : Real.sqrt 2 < 3 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  nlinarith
