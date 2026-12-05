import OMAStatements.S_mo_259897
import Mathlib

-- With th c t = tanh (t - c), (u^2 th)' = 2 u u' th + u^2 (1 - th^2) <= u^2 + u'^2 gives
-- u(x)^2 (tanh x + tanh (L - x)) <= ||u||^2, and tanh x + tanh (L - x) >= tanh L; equality for
-- u = cosh (L - t) at x = 0 shows the constant sqrt (coth L) is optimal.
-- Credit: @t1c1
-- Author: Thomas Ciszek

namespace OMA.P_mo_259897
open OMA.S_mo_259897
open MeasureTheory Set

/-- The weight `tanh (t - c)`. -/
noncomputable def th (c t : ℝ) : ℝ := Real.sinh (t - c) / Real.cosh (t - c)

lemma th_hasDerivAt (c t : ℝ) : HasDerivAt (th c) (1 - th c t ^ 2) t := by
  have h1 : HasDerivAt (fun t => t - c) 1 t := (hasDerivAt_id t).sub_const c
  have hs : HasDerivAt (fun t => Real.sinh (t - c)) (Real.cosh (t - c) * 1) t :=
    (Real.hasDerivAt_sinh _).comp t h1
  have hc : HasDerivAt (fun t => Real.cosh (t - c)) (Real.sinh (t - c) * 1) t :=
    (Real.hasDerivAt_cosh _).comp t h1
  have hpos := Real.cosh_pos (t - c)
  have hq := hs.div hc hpos.ne'
  have heq : (Real.cosh (t - c) * 1 * Real.cosh (t - c) -
      Real.sinh (t - c) * (Real.sinh (t - c) * 1)) / Real.cosh (t - c) ^ 2 =
      1 - th c t ^ 2 := by
    have e := Real.cosh_sq_sub_sinh_sq (t - c)
    simp only [th, div_pow]
    field_simp
  rw [heq] at hq
  exact hq

lemma th_contDiff (c : ℝ) : ContDiff ℝ 1 (th c) := by
  show ContDiff ℝ 1 (fun t => Real.sinh (t - c) / Real.cosh (t - c))
  exact (Real.contDiff_sinh.comp (contDiff_id.sub contDiff_const)).div
    (Real.contDiff_cosh.comp (contDiff_id.sub contDiff_const)) (fun x => (Real.cosh_pos _).ne')

lemma piece (u : ℝ → ℝ) (a b c : ℝ) (hab : a ≤ b) (hu : AbsolutelyContinuousOnInterval u a b)
    (hu2 : IntervalIntegrable (fun t => deriv u t ^ 2) volume a b) :
    u b ^ 2 * th c b - u a ^ 2 * th c a ≤ ∫ t in a..b, (u t ^ 2 + deriv u t ^ 2) := by
  have hth : AbsolutelyContinuousOnInterval (th c) a b :=
    (th_contDiff c).contDiffOn.absolutelyContinuousOnInterval
  have hF : AbsolutelyContinuousOnInterval (fun t => u t * u t * th c t) a b :=
    (hu.fun_mul hu).fun_mul hth
  have hFTC := hF.integral_deriv_eq_sub
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc a b → deriv (fun t => u t * u t * th c t) t =
      deriv u t * (2 * u t * th c t) + u t ^ 2 * (1 - th c t ^ 2) := by
    filter_upwards [hu.ae_differentiableAt] with t ht hmem
    have hd := (ht (uIoc_subset_uIcc hmem)).hasDerivAt
    have hD : HasDerivAt (fun t => u t * u t * th c t)
        ((deriv u t * u t + u t * deriv u t) * th c t + u t * u t * (1 - th c t ^ 2)) t :=
      (hd.mul hd).mul (th_hasDerivAt c t)
    rw [hD.deriv]
    ring
  rw [intervalIntegral.integral_congr_ae hae] at hFTC
  have hcu : ContinuousOn u (uIcc a b) := hu.continuousOn
  have hct : ContinuousOn (th c) (uIcc a b) := (th_contDiff c).continuous.continuousOn
  have hle : ∫ t in a..b, (deriv u t * (2 * u t * th c t) + u t ^ 2 * (1 - th c t ^ 2)) ≤
      ∫ t in a..b, (u t ^ 2 + deriv u t ^ 2) := by
    apply intervalIntegral.integral_mono_on hab
    · exact (hu.intervalIntegrable_deriv.mul_continuousOn
        ((continuousOn_const.mul hcu).mul hct)).add
        ((hcu.pow 2).mul (continuousOn_const.sub (hct.pow 2))).intervalIntegrable
    · exact (hcu.pow 2).intervalIntegrable.add hu2
    · intro t _
      nlinarith [sq_nonneg (deriv u t - u t * th c t)]
  calc u b ^ 2 * th c b - u a ^ 2 * th c a = u b * u b * th c b - u a * u a * th c a := by ring
    _ = _ := hFTC.symm
    _ ≤ _ := hle

lemma tanh_sum (L x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ L) :
    Real.sinh L / Real.cosh L ≤ th 0 x - th L x := by
  have hcx := Real.cosh_pos x
  have hcy := Real.cosh_pos (L - x)
  have hcL := Real.cosh_pos L
  have hsx : 0 ≤ Real.sinh x := Real.sinh_nonneg_iff.mpr h0
  have hsy : 0 ≤ Real.sinh (L - x) := Real.sinh_nonneg_iff.mpr (by linarith)
  have hsL : 0 ≤ Real.sinh L := Real.sinh_nonneg_iff.mpr (by linarith)
  have eS : Real.sinh L = Real.sinh x * Real.cosh (L - x) + Real.cosh x * Real.sinh (L - x) := by
    rw [← Real.sinh_add]; ring_nf
  have eC : Real.cosh L = Real.cosh x * Real.cosh (L - x) + Real.sinh x * Real.sinh (L - x) := by
    rw [← Real.cosh_add]; ring_nf
  have e1 : th 0 x = Real.sinh x / Real.cosh x := by simp [th]
  have e2 : th L x = - (Real.sinh (L - x) / Real.cosh (L - x)) := by
    simp only [th]
    rw [show x - L = -(L - x) by ring, Real.sinh_neg, Real.cosh_neg, neg_div]
  rw [e1, e2, sub_neg_eq_add, div_add_div _ _ hcx.ne' hcy.ne', div_le_div_iff₀ hcL (by positivity)]
  rw [← eS]
  have : Real.cosh x * Real.cosh (L - x) ≤ Real.cosh L := by
    rw [eC]; nlinarith [mul_nonneg hsx hsy]
  nlinarith [mul_le_mul_of_nonneg_left this hsL]

theorem solution : ∀ L : ℝ, 0 < L →
    IsLeast {C : ℝ | ∀ u : ℝ → ℝ, AbsolutelyContinuousOnInterval u 0 L →
        MemLp (deriv u) 2 (volume.restrict (Ioo (0:ℝ) L)) →
        ∀ x ∈ Icc (0:ℝ) L,
          |u x| ≤ C * Real.sqrt ((∫ t in (0:ℝ)..L, u t ^ 2) + ∫ t in (0:ℝ)..L, deriv u t ^ 2)}
      (Real.sqrt (Real.cosh L / Real.sinh L)) := by
  intro L hL
  have hs : 0 < Real.sinh L := Real.sinh_pos_iff.mpr hL
  have hc : 0 < Real.cosh L := Real.cosh_pos L
  refine ⟨?_, ?_⟩
  · intro u hu hu2 x hx
    have hI : IntervalIntegrable (fun t => deriv u t ^ 2) volume 0 L := by
      rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hL.le]
      exact hu2.integrable_sq
    have hsub1 : uIcc 0 x ⊆ uIcc 0 L :=
      uIcc_subset_uIcc left_mem_uIcc (by rw [uIcc_of_le hL.le]; exact hx)
    have hsub2 : uIcc x L ⊆ uIcc 0 L :=
      uIcc_subset_uIcc (by rw [uIcc_of_le hL.le]; exact hx) right_mem_uIcc
    have h1 := piece u 0 x 0 hx.1 (hu.mono hsub1) (hI.mono_set hsub1)
    have h2 := piece u x L L hx.2 (hu.mono hsub2) (hI.mono_set hsub2)
    have hz1 : th 0 0 = 0 := by simp [th]
    have hz2 : th L L = 0 := by simp [th]
    rw [hz1] at h1
    rw [hz2] at h2
    have hcu : ContinuousOn u (uIcc 0 L) := hu.continuousOn
    have hJ : IntervalIntegrable (fun t => u t ^ 2 + deriv u t ^ 2) volume 0 L :=
      (hcu.pow 2).intervalIntegrable.add hI
    have hadd := intervalIntegral.integral_add_adjacent_intervals (hJ.mono_set hsub1)
      (hJ.mono_set hsub2)
    have hsplit : (∫ t in (0:ℝ)..L, u t ^ 2) + ∫ t in (0:ℝ)..L, deriv u t ^ 2 =
        ∫ t in (0:ℝ)..L, (u t ^ 2 + deriv u t ^ 2) :=
      (intervalIntegral.integral_add (hcu.pow 2).intervalIntegrable hI).symm
    set J := (∫ t in (0:ℝ)..L, u t ^ 2) + ∫ t in (0:ℝ)..L, deriv u t ^ 2 with hJdef
    have hT := tanh_sum L x hx.1 hx.2
    have hux : u x ^ 2 * (Real.sinh L / Real.cosh L) ≤ J := by
      have : u x ^ 2 * (th 0 x - th L x) ≤ J := by
        rw [hsplit, ← hadd]; nlinarith
      exact le_trans (mul_le_mul_of_nonneg_left hT (sq_nonneg _)) this
    have hJ0 : 0 ≤ J := le_trans (mul_nonneg (sq_nonneg _) (by positivity)) hux
    have hux2 : u x ^ 2 ≤ Real.cosh L / Real.sinh L * J := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hs]
      have := mul_le_mul_of_nonneg_left hux hc.le
      field_simp at this ⊢
      nlinarith
    rw [← Real.sqrt_mul (div_pos hc hs).le, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hux2
  · intro C hC
    have hvd : ∀ t, deriv (fun t => Real.cosh (L - t)) t = -Real.sinh (L - t) := by
      intro t
      have h : HasDerivAt (fun t => Real.cosh (L - t)) (Real.sinh (L - t) * (0 - 1)) t :=
        (Real.hasDerivAt_cosh (L - t)).comp t ((hasDerivAt_const t L).sub (hasDerivAt_id t))
      rw [h.deriv]; ring
    have hdfun : deriv (fun t => Real.cosh (L - t)) = fun t => -Real.sinh (L - t) := funext hvd
    have hvac : AbsolutelyContinuousOnInterval (fun t => Real.cosh (L - t)) 0 L :=
      ContDiffOn.absolutelyContinuousOnInterval (by fun_prop)
    have hv2 : MemLp (deriv (fun t => Real.cosh (L - t))) 2 (volume.restrict (Ioo (0:ℝ) L)) := by
      rw [hdfun]
      have : IsFiniteMeasure (volume.restrict (Ioo (0:ℝ) L)) :=
        isFiniteMeasure_restrict.mpr (by simp)
      refine MemLp.of_bound (by fun_prop) (Real.sinh L) ?_
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Filter.Eventually.of_forall ?_)
      intro t ht
      have h0 : 0 ≤ Real.sinh (L - t) := Real.sinh_nonneg_iff.mpr (by linarith [ht.2])
      rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg h0]
      exact Real.sinh_le_sinh.mpr (by linarith [ht.1])
    have key := hC (fun t => Real.cosh (L - t)) hvac hv2 0 (left_mem_Icc.mpr hL.le)
    rw [hdfun] at key
    have hval : (∫ t in (0:ℝ)..L, Real.cosh (L - t) ^ 2) +
        ∫ t in (0:ℝ)..L, (-Real.sinh (L - t)) ^ 2 = Real.sinh L * Real.cosh L := by
      simp only [neg_sq]
      rw [← intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
        (by apply Continuous.intervalIntegrable; fun_prop)]
      have hF : ∀ t ∈ uIcc (0:ℝ) L, HasDerivAt (fun t => -(Real.sinh (L - t) * Real.cosh (L - t)))
          (Real.cosh (L - t) ^ 2 + Real.sinh (L - t) ^ 2) t := by
        intro t _
        have h1 : HasDerivAt (fun t => L - t) (0 - 1) t :=
          (hasDerivAt_const t L).sub (hasDerivAt_id t)
        have hs1 : HasDerivAt (fun t => Real.sinh (L - t)) (Real.cosh (L - t) * (0 - 1)) t :=
          (Real.hasDerivAt_sinh (L - t)).comp t h1
        have hc1 : HasDerivAt (fun t => Real.cosh (L - t)) (Real.sinh (L - t) * (0 - 1)) t :=
          (Real.hasDerivAt_cosh (L - t)).comp t h1
        have hN : HasDerivAt (fun t => -(Real.sinh (L - t) * Real.cosh (L - t)))
            (-(Real.cosh (L - t) * (0 - 1) * Real.cosh (L - t) +
              Real.sinh (L - t) * (Real.sinh (L - t) * (0 - 1)))) t := (hs1.mul hc1).neg
        convert hN using 1
        ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
        (by apply Continuous.intervalIntegrable; fun_prop)]
      simp
    rw [hval] at key
    simp only [sub_zero, abs_of_pos hc] at key
    have hP : 0 < Real.sinh L * Real.cosh L := mul_pos hs hc
    have hsq := Real.sq_sqrt hP.le
    have hsp := Real.sqrt_pos.mpr hP
    have hC0 : 0 ≤ C := by
      by_contra hneg
      push Not at hneg
      nlinarith [mul_neg_of_neg_of_pos hneg hsp]
    rw [Real.sqrt_le_left hC0, div_le_iff₀ hs]
    have h2 := mul_self_le_mul_self hc.le key
    have h3 : C * √(Real.sinh L * Real.cosh L) * (C * √(Real.sinh L * Real.cosh L)) =
        C ^ 2 * (Real.sinh L * Real.cosh L) := by
      calc C * √(Real.sinh L * Real.cosh L) * (C * √(Real.sinh L * Real.cosh L))
          = C ^ 2 * √(Real.sinh L * Real.cosh L) ^ 2 := by ring
        _ = C ^ 2 * (Real.sinh L * Real.cosh L) := by rw [hsq]
    rw [h3] at h2
    nlinarith

end OMA.P_mo_259897

theorem OMA.solution : type_of% @OMA.S_mo_259897.main := OMA.P_mo_259897.solution
