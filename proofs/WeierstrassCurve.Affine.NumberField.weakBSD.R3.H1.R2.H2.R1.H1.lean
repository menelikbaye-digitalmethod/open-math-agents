import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1
import Mathlib

-- Step WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.NumberField.weakBSD.R3.H1.R2.H2.R1
-- Credit: @goncalomsdias
-- H1 := ∀ (K : Type) [Field K] [NumberField K] [DecidableEq K]     (E : WeierstrassCurve.Affine K) [E.IsElliptic] (F G : ℂ → ℂ) (n : ℕ),     AnalyticOnNhd ℂ F {s | 1 / 2 < s.re} →     (∀ s : ℂ, 3 / 2 < s.re → F s * ((Complex.Gammaℂ s)⁻¹) ^ Module.finrank ℚ K = E.LSeries s) →     AnalyticAt ℂ G 1 → G 1 ≠ 0 →     (F =ᶠ[𝓝 (1 : ℂ)] fun z ↦ (z-1)^n * G z) → (logDeriv G 1).im = 0

/-!
The Dirichlet coefficients of `E` are integers, so `E.LSeries (conj s) = conj (E.LSeries s)`,
and `Gammaℂ` has the same symmetry. Hence `s ↦ conj (F (conj s))` is another analytic function
on `Re s > 1/2` with the same values as `F` on `Re s > 3/2`, so it equals `F` (identity
theorem on the half-plane). Then `F`, and with it `G`, is real on the real axis near `1`, so
`G 1` and `deriv G 1` are real and `logDeriv G 1` has zero imaginary part.
-/

namespace BSDReality

open Complex Filter Topology
open scoped ComplexConjugate

theorem natCast_cpow_conj (n : ℕ) (s : ℂ) : (n : ℂ) ^ (conj s) = conj ((n : ℂ) ^ s) := by
  have h := Complex.cpow_conj (n : ℂ) s (by rw [Complex.natCast_arg]; exact Real.pi_ne_zero.symm)
  rw [h, Complex.conj_natCast]

theorem LSeries_conj_of_int (a : ℕ → ℤ) (s : ℂ) :
    LSeries (fun n ↦ (a n : ℂ)) (conj s) = conj (LSeries (fun n ↦ (a n : ℂ)) s) := by
  unfold LSeries
  rw [Complex.conj_tsum]
  refine tsum_congr fun n ↦ ?_
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [LSeries.term_of_ne_zero hn.ne', LSeries.term_of_ne_zero hn.ne', map_div₀,
      natCast_cpow_conj, map_intCast]

theorem Gammaℂ_conj (s : ℂ) : Complex.Gammaℂ (conj s) = conj (Complex.Gammaℂ s) := by
  have hbase : (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; ring
  have harg : (2 * (Real.pi : ℂ)).arg ≠ Real.pi := by
    rw [hbase, Complex.arg_ofReal_of_nonneg (by positivity)]; exact Real.pi_ne_zero.symm
  have h : (2 * (Real.pi : ℂ)) ^ (-(conj s)) = conj ((2 * (Real.pi : ℂ)) ^ (-s)) := by
    have h' := Complex.cpow_conj (2 * (Real.pi : ℂ)) (-s) harg
    rw [map_neg] at h'
    rw [h']
    congr 2
    rw [hbase, Complex.conj_ofReal]
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := Complex.conj_ofNat 2
  rw [Complex.Gammaℂ_def, Complex.Gammaℂ_def, map_mul, map_mul, Complex.Gamma_conj, h, h2]

theorem Gammaℂ_ne_zero' (s : ℂ) (hs : 0 < s.re) : Complex.Gammaℂ s ≠ 0 := by
  rw [Complex.Gammaℂ_def]
  refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) (Complex.Gamma_ne_zero_of_re_pos hs)
  have hb : (2 * (Real.pi : ℂ)) ≠ 0 := by
    simp [Real.pi_ne_zero]
  simp [Complex.cpow_eq_zero_iff, hb]

end BSDReality

open Complex Filter Topology in
open scoped ComplexConjugate in
theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R3_H1_R2_H2_R1.H1 := by
  intro K _ _ _ E _ F G n hF hFL hG hG1 hFG
  set d := Module.finrank ℚ K with hd
  -- the reflected function
  set Fc : ℂ → ℂ := fun s ↦ conj (F (conj s)) with hFc
  have hU : IsOpen {s : ℂ | 1 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hFcA : AnalyticOnNhd ℂ Fc {s | 1 / 2 < s.re} := by
    apply DifferentiableOn.analyticOnNhd _ hU
    intro s hs
    have hs' : conj s ∈ {s : ℂ | 1 / 2 < s.re} := by simpa using hs
    have hdiff : DifferentiableAt ℂ F (conj s) := (hF _ hs').differentiableAt
    have h2 := DifferentiableAt.conj_conj hdiff
    rw [Complex.conj_conj] at h2
    exact h2.differentiableWithinAt
  have hΓne : ∀ s : ℂ, 3 / 2 < s.re → Complex.Gammaℂ s ≠ 0 := fun s hs ↦
    BSDReality.Gammaℂ_ne_zero' s (by linarith)
  have hLc : ∀ s : ℂ, E.LSeries (conj s) = conj (E.LSeries s) := fun s ↦
    BSDReality.LSeries_conj_of_int (fun n ↦ E.LFunction n) s
  have hEq32 : ∀ s : ℂ, 3 / 2 < s.re → Fc s = F s := by
    intro s hs
    have hs' : 3 / 2 < (conj s).re := by simpa using hs
    have h1 := hFL s hs
    have h2 := hFL (conj s) hs'
    rw [hLc, BSDReality.Gammaℂ_conj] at h2
    have h3 : Fc s * ((Complex.Gammaℂ s)⁻¹) ^ d = E.LSeries s := by
      have := congrArg conj h2
      simpa [hFc, map_mul, map_pow, map_inv₀] using this
    have hne : ((Complex.Gammaℂ s)⁻¹) ^ d ≠ 0 := pow_ne_zero _ (inv_ne_zero (hΓne s hs))
    exact mul_right_cancel₀ hne (h3.trans h1.symm)
  have hpre : IsPreconnected {s : ℂ | 1 / 2 < s.re} := (convex_halfSpace_re_gt _).isPreconnected
  have h2mem : (2 : ℂ) ∈ {s : ℂ | 1 / 2 < s.re} := by norm_num
  have hev : Fc =ᶠ[𝓝 (2 : ℂ)] F := by
    have hopen : IsOpen {s : ℂ | 3 / 2 < s.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by norm_num : (3 / 2 : ℝ) < (2 : ℂ).re)] with s hs
    exact hEq32 s hs
  have hEqOn := hFcA.eqOn_of_preconnected_of_eventuallyEq hF hpre h2mem hev
  -- F is real at real points of the half-plane
  have hFreal : ∀ x : ℝ, 1 / 2 < x → (F x).im = 0 := by
    intro x hx
    have h := hEqOn (show ((x : ℂ)) ∈ {s : ℂ | 1 / 2 < s.re} by simpa using hx)
    have h' : conj (F x) = F x := by simpa [hFc] using h
    exact Complex.conj_eq_iff_im.mp h'
  -- G is real at real points near 1
  have hGreal : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), (G x).im = 0 := by
    have hcont : ContinuousAt (fun x : ℝ ↦ (x : ℂ)) 1 := Complex.continuous_ofReal.continuousAt
    have h1 : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), F x = ((x : ℂ) - 1) ^ n * G x :=
      hcont.eventually (show ∀ᶠ y : ℂ in 𝓝 (((1 : ℝ)) : ℂ), F y = (y - 1) ^ n * G y by
        rw [Complex.ofReal_one]; exact hFG)
    have h2 : ∀ᶠ x : ℝ in 𝓝 (1 : ℝ), (1 / 2 : ℝ) < x := lt_mem_nhds (by norm_num)
    have hpunct : ∀ᶠ x : ℝ in 𝓝[≠] (1 : ℝ), (G x).im = 0 := by
      filter_upwards [nhdsWithin_le_nhds h1, nhdsWithin_le_nhds h2, self_mem_nhdsWithin]
        with x hx1 hx2 hx3
      have hne : ((x : ℂ) - 1) ^ n ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr (by exact_mod_cast hx3))
      have hG : G x = F x / ((x : ℂ) - 1) ^ n := by rw [hx1]; field_simp
      have hreal : ((x : ℂ) - 1) ^ n = (((x - 1) ^ n : ℝ) : ℂ) := by push_cast; ring
      rw [hG, hreal, Complex.div_ofReal_im, hFreal x hx2, zero_div]
    -- extend to the point 1 by continuity
    have hGat : ContinuousAt G (((1 : ℝ)) : ℂ) := by
      rw [Complex.ofReal_one]; exact hG.continuousAt
    have hGim : ContinuousAt (fun z : ℂ ↦ (G z).im) (((1 : ℝ)) : ℂ) :=
      Complex.continuous_im.continuousAt.comp hGat
    have hGc : ContinuousAt (fun x : ℝ ↦ (G x).im) 1 :=
      ContinuousAt.comp (g := fun z : ℂ ↦ (G z).im) (f := fun x : ℝ ↦ (x : ℂ)) hGim hcont
    have h0 : (G ((1 : ℝ) : ℂ)).im = 0 := by
      have ht : Tendsto (fun x : ℝ ↦ (G x).im) (𝓝[≠] (1 : ℝ)) (𝓝 ((G ((1 : ℝ) : ℂ)).im)) :=
        hGc.tendsto.mono_left nhdsWithin_le_nhds
      exact tendsto_nhds_unique (ht.congr' hpunct) tendsto_const_nhds
    have := (eventually_nhdsWithin_iff.mp hpunct)
    filter_upwards [this] with x hx
    by_cases hx1 : x = 1
    · rw [hx1]; exact h0
    · exact hx hx1
  have hG1im : (G 1).im = 0 := by simpa using hGreal.self_of_nhds
  -- the derivative of G at 1 is real
  have hderiv : HasDerivAt G (deriv G 1) 1 := hG.differentiableAt.hasDerivAt
  have hderivR : HasDerivAt (fun x : ℝ ↦ G x) (deriv G 1) (1 : ℝ) := by
    have : HasDerivAt G (deriv G 1) ((1 : ℝ) : ℂ) := by simpa using hderiv
    exact this.comp_ofReal
  have him : HasDerivAt (fun x : ℝ ↦ (G x).im) (deriv G 1).im (1 : ℝ) :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt (1 : ℝ) hderivR)
  have hzero : HasDerivAt (fun x : ℝ ↦ (G x).im) 0 (1 : ℝ) :=
    (hasDerivAt_const (1 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hGreal
  have hdim : (deriv G 1).im = 0 := him.unique hzero
  rw [logDeriv_apply, Complex.div_im, hdim, hG1im]
  simp
