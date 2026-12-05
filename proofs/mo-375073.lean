import OMAStatements.S_mo_375073
import Mathlib

namespace OMA.P_mo_375073

open OMA.S_mo_375073

theorem key (a : ℝ) (ha : 0 < a) (α : ℝ → ℂ)
    (hd : ∀ s ∈ Set.Ioo (-a) a, DifferentiableAt ℝ α s ∧ DifferentiableAt ℝ (deriv α) s)
    (hn : ∀ s ∈ Set.Ioo (-a) a, ‖deriv α s‖ = 1)
    (hk : ∀ s ∈ Set.Ioo (-a) a, signedCurvature α s = signedCurvature α (-s)) :
    ∀ s ∈ Set.Ioo (-a) a, α s = normalReflection α (α (-s)) := by
  set T : ℝ → ℂ := deriv α with hT
  set T' : ℝ → ℂ := deriv T with hT'
  set u : ℂ := T 0 with hu
  have hneg : ∀ s ∈ Set.Ioo (-a) a, -s ∈ Set.Ioo (-a) a := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h0 : (0 : ℝ) ∈ Set.Ioo (-a) a := ⟨by linarith, ha⟩
  have hα : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt α (T s) s := fun s hs => (hd s hs).1.hasDerivAt
  have hTd : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt T (T' s) s := fun s hs => (hd s hs).2.hasDerivAt
  have hunit : ∀ s ∈ Set.Ioo (-a) a, star (T s) * T s = 1 := by
    intro s hs
    have := hn s hs
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, this]
    simp
  have frenet : ∀ s ∈ Set.Ioo (-a) a,
      T' s = Complex.I * ((signedCurvature α s : ℝ) : ℂ) * T s := by
    intro s hs
    have h1 : HasDerivAt (fun t => star (T t) * T t)
        (star (T' s) * T s + star (T s) * T' s) s := (hTd s hs).star.mul (hTd s hs)
    have h2 : HasDerivAt (fun t => star (T t) * T t) 0 s := by
      apply (hasDerivAt_const s (1 : ℂ)).congr_of_eventuallyEq
      filter_upwards [Ioo_mem_nhds hs.1 hs.2] with t ht using hunit t ht
    have h3 := h1.unique h2
    have hw' : star (star (T s) * T' s) = star (T' s) * T s := by
      rw [star_mul', star_star]
      ring
    have hsum : star (star (T s) * T' s) + star (T s) * T' s = 0 := by
      rw [hw']
      exact h3
    have hre : (star (T s) * T' s).re = 0 := by
      have := congrArg Complex.re hsum
      simp only [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.zero_re] at this ⊢
      linarith
    have hwI : star (T s) * T' s = Complex.I * (((star (T s) * T' s).im : ℝ) : ℂ) := by
      apply Complex.ext
      · rw [hre]
        simp
      · simp
    have hsc : signedCurvature α s = (star (T s) * T' s).im := rfl
    have e : T' s = T s * (star (T s) * T' s) := by
      linear_combination (-(T' s)) * hunit s hs
    rw [hsc]
    calc T' s = T s * (star (T s) * T' s) := e
      _ = T s * (Complex.I * (((star (T s) * T' s).im : ℝ) : ℂ)) := by rw [← hwI]
      _ = _ := by ring
  have hTneg : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt (fun t => T (-t)) (-(T' (-s))) s := by
    intro s hs
    have h := HasDerivAt.scomp s (hTd (-s) (hneg s hs)) (hasDerivAt_neg' s)
    have e : ((-1 : ℝ) • T' (-s)) = -(T' (-s)) := by simp
    rw [e] at h
    exact h
  have hαneg : ∀ s ∈ Set.Ioo (-a) a, HasDerivAt (fun t => α (-t)) (-(T (-s))) s := by
    intro s hs
    have h := HasDerivAt.scomp s (hα (-s) (hneg s hs)) (hasDerivAt_neg' s)
    have e : ((-1 : ℝ) • T (-s)) = -(T (-s)) := by simp
    rw [e] at h
    exact h
  have hstar : ∀ s ∈ Set.Ioo (-a) a,
      star (T' s) = -(Complex.I * ((signedCurvature α s : ℝ) : ℂ) * star (T s)) := by
    intro s hs
    rw [frenet s hs]
    simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring
  have hh : ∀ s ∈ Set.Ioo (-a) a,
      HasDerivAt (fun t => u ^ 2 * (star (T (-t)) * star (T t))) 0 s := by
    intro s hs
    have A := (hTneg s hs).star
    have B := (hTd s hs).star
    have C := (A.mul B).const_mul (u ^ 2)
    refine C.congr_deriv ?_
    rw [star_neg, hstar s hs, hstar (-s) (hneg s hs), ← hk s hs]
    ring
  have hconst : ∀ s ∈ Set.Ioo (-a) a, u ^ 2 * (star (T (-s)) * star (T s)) = 1 := by
    intro s hs
    have h1 := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
      (f := fun t => u ^ 2 * (star (T (-t)) * star (T t)))
      (fun t ht => (hh t ht).differentiableAt.differentiableWithinAt)
      (fun t ht => (hh t ht).deriv) hs h0
    simp only [neg_zero] at h1
    rw [h1]
    linear_combination (star u * u + 1) * hunit 0 h0
  have hTeq : ∀ s ∈ Set.Ioo (-a) a, u ^ 2 * star (T (-s)) = T s := by
    intro s hs
    linear_combination (T s) * hconst s hs - (u ^ 2 * star (T (-s))) * hunit s hs
  have hg : ∀ s ∈ Set.Ioo (-a) a,
      HasDerivAt (fun t => α 0 - u ^ 2 * star (α (-t) - α 0) - α t) 0 s := by
    intro s hs
    have A := ((hαneg s hs).sub_const (α 0)).star
    have B := ((A.const_mul (u ^ 2)).const_sub (α 0)).sub (hα s hs)
    refine B.congr_deriv ?_
    rw [star_neg]
    linear_combination (hTeq s hs)
  intro s hs
  have h1 := IsOpen.is_const_of_deriv_eq_zero isOpen_Ioo isPreconnected_Ioo
    (f := fun t => α 0 - u ^ 2 * star (α (-t) - α 0) - α t)
    (fun t ht => (hg t ht).differentiableAt.differentiableWithinAt)
    (fun t ht => (hg t ht).deriv) hs h0
  simp only [neg_zero, sub_self, star_zero, mul_zero] at h1
  have h2 : normalReflection α (α (-s)) = α 0 - u ^ 2 * star (α (-s) - α 0) := rfl
  rw [h2]
  linear_combination -h1

end OMA.P_mo_375073

open OMA.P_mo_375073 OMA.S_mo_375073 in
theorem OMA.solution : type_of% @OMA.S_mo_375073.main := by
  intro a ha α hd hn hk
  have hkey := key a ha α hd hn hk
  have hneg : ∀ s ∈ Set.Ioo (-a) a, -s ∈ Set.Ioo (-a) a := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  ext z
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    refine ⟨-t, hneg t ht, ?_⟩
    have := hkey (-t) (hneg t ht)
    rw [neg_neg] at this
    exact this
  · rintro ⟨s, hs, rfl⟩
    exact ⟨α (-s), ⟨-s, hneg s hs, rfl⟩, (hkey s hs).symm⟩
