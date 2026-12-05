import OMAStatements.S_mo_413069
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
A strictly decreasing solution would have positive mass of its negative derivative
on every sufficiently short initial interval. Indeed the derivative is nonpositive
and exists everywhere inside the interval, so the fundamental theorem of calculus
identifies this mass with the drop in the function.

On such an interval the solution takes values between 1 and 2. Its accumulated
clock from s to t is therefore at least (t-s)/4. The Gaussian density is at most 1.
The equation bounds the negative derivative by its convolution against
8/sqrt(t-s). Restricted to (0,T), this kernel has integral 16 sqrt(T). Integrating
the inequality gives an impossibility as soon as T is small enough for this
integral to be less than one.
-/

open MeasureTheory Set ContinuousLinearMap
open scoped Convolution

namespace OMA.MO413069

lemma volterra_no_mass {T : ℝ} (hT : 0 < T) (hsmall : 16 * Real.sqrt T < 1)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Ioo 0 T)) (hn : ∀ x ∈ Ioo 0 T, 0 ≤ g x)
    (hpos : 0 < ∫ x in Ioo 0 T, g x)
    (hdom : ∀ t ∈ Ioo 0 T,
      IntegrableOn (fun s => g s / Real.sqrt (t - s)) (Ioo 0 t) →
      g t ≤ 8 * ∫ s in Ioo 0 t, g s / Real.sqrt (t - s)) : False := by
  classical
  let G : ℝ → ℝ := (Ioo 0 T).indicator g
  let K : ℝ → ℝ := (Ioo 0 T).indicator fun x : ℝ => x ^ (-(1 / 2 : ℝ))
  let L := ContinuousLinearMap.mul ℝ ℝ
  have hG : Integrable G := (integrable_indicator_iff measurableSet_Ioo).2 hg
  have hK : Integrable K := (integrable_indicator_iff measurableSet_Ioo).2
    ((intervalIntegral.integrableOn_Ioo_rpow_iff hT).2 (by norm_num))
  have hmass : (∫ x, K x) = 2 * Real.sqrt T := by
    dsimp [K]
    rw [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le hT.le, integral_rpow (Or.inl (by norm_num))]
    norm_num [Real.zero_rpow, Real.sqrt_eq_rpow]
    ring
  have hInner (t : ℝ) (ht : t ∈ Ioo 0 T) :
      (fun s => L (G s) (K (t - s))) =
      (Ioo 0 t).indicator (fun s => g s / Real.sqrt (t - s)) := by
    funext s
    change G s * K (t - s) = _
    by_cases hst : s ∈ Ioo 0 t
    · have hsT : s ∈ Ioo 0 T := ⟨hst.1, hst.2.trans ht.2⟩
      have hd : t - s ∈ Ioo 0 T := ⟨sub_pos.mpr hst.2, by linarith [hst.1, ht.2]⟩
      simp only [G, K, indicator_of_mem hsT, indicator_of_mem hd, indicator_of_mem hst,
        Real.rpow_neg hd.1.le, Real.sqrt_eq_rpow, div_eq_mul_inv]
    · rw [indicator_of_notMem hst]
      by_cases hsT : s ∈ Ioo 0 T
      · have hd : t - s ∉ Ioo 0 T := fun h => hst ⟨hsT.1, sub_pos.mp h.1⟩
        simp [K, indicator_of_notMem hd]
      · simp [G, indicator_of_notMem hsT]
  have hcp : ∀ t, 0 ≤ (G ⋆[L] K) t := by
    intro t
    apply integral_nonneg
    intro s
    change 0 ≤ G s * K (t - s)
    apply mul_nonneg
    · by_cases hs : s ∈ Ioo 0 T
      · simpa [G, hs] using hn s hs
      · simp [G, hs]
    · by_cases hs : t - s ∈ Ioo 0 T
      · simpa [K, hs] using Real.rpow_nonneg hs.1.le (-(1 / 2 : ℝ))
      · simp [K, hs]
  have hle : ∀ᵐ t : ℝ, G t ≤ 8 * (G ⋆[L] K) t := by
    filter_upwards [hG.ae_convolution_exists L hK] with t h
    by_cases ht : t ∈ Ioo 0 T
    · have hi := h.integrable
      rw [hInner t ht, integrable_indicator_iff measurableSet_Ioo] at hi
      rw [show G t = g t from indicator_of_mem ht _, convolution_def, hInner t ht,
        integral_indicator measurableSet_Ioo]
      exact hdom t ht hi
    · rw [show G t = 0 from indicator_of_notMem ht _]
      exact mul_nonneg (by norm_num) (hcp t)
  have h := integral_mono_ae hG ((hG.integrable_convolution L hK).const_mul 8) hle
  rw [integral_const_mul, integral_convolution L hG hK, hmass] at h
  change (∫ x, G x) ≤ 8 * ((∫ x, G x) * (2 * Real.sqrt T)) at h
  rw [show (∫ x, G x) = ∫ x in Ioo 0 T, g x from integral_indicator measurableSet_Ioo] at h
  nlinarith [mul_pos hpos (sub_pos.mpr hsmall)]

end OMA.MO413069

namespace OMA.MO413069
open OMA.S_mo_413069
open Set MeasureTheory Filter Topology

private theorem gaussian_le_one (x : ℝ) : gaussian x ≤ 1 := by
  have hπ : 1 ≤ Real.sqrt (2 * Real.pi) := by
    nlinarith [Real.two_le_pi, Real.sq_sqrt (show 0 ≤ 2 * Real.pi by positivity),
      Real.sqrt_nonneg (2 * Real.pi)]
  unfold gaussian
  apply (div_le_iff₀ (by linarith)).2
  have he : Real.exp (-x ^ 2 / 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [sq_nonneg x]
  linarith

private theorem kernel_le {a d : ℝ} (ha : 0 < a) (hd : 0 < d) (h : d ≤ 4*a) :
    d / (a * Real.sqrt a) ≤ 8 / Real.sqrt d := by
  have hs : Real.sqrt d ≤ 2 * Real.sqrt a := by
    nlinarith [Real.sq_sqrt hd.le, Real.sq_sqrt ha.le, Real.sqrt_nonneg d,
      Real.sqrt_nonneg a]
  apply (div_le_div_iff₀ (mul_pos ha (Real.sqrt_pos.2 ha)) (Real.sqrt_pos.2 hd)).2
  calc
    d * Real.sqrt d ≤ (4*a) * (2*Real.sqrt a) :=
      mul_le_mul h hs (Real.sqrt_nonneg _) (by positivity)
    _ = 8 * (a * Real.sqrt a) := by ring

private theorem small_time {β : ℝ → ℝ} (h0 : β 0 = 2)
    (hc : ContinuousWithinAt β (Ici 0) 0) :
    ∃ T : ℝ, 0 < T ∧ 16 * Real.sqrt T < 1 ∧ ∀ x ∈ Icc 0 T, 1 < β x := by
  have hmem : {x | 1 < β x} ∈ 𝓝[Ici (0:ℝ)] 0 :=
    hc (Ioi_mem_nhds (show 1 < β 0 by rw [h0]; norm_num))
  obtain ⟨δ,hδ,hgood⟩ := Metric.mem_nhdsWithin_iff.mp hmem
  let T := min (δ/2) (1/1024)
  have hT : 0 < T := lt_min (by positivity) (by norm_num)
  have hT1 : T ≤ 1/1024 := min_le_right .. 
  have hT2 : T ≤ δ/2 := min_le_left ..
  refine ⟨T,hT,?_,?_⟩
  · nlinarith [Real.sq_sqrt hT.le, Real.sqrt_nonneg T]
  · intro x hx
    apply hgood
    refine ⟨?_, hx.1⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hx.1]
    linarith [hx.2]

private theorem clock_lower {β : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hβ : ∀ x ∈ Ioo s t, 1 ≤ β x ∧ β x ≤ 2)
    (hi : IntegrableOn (fun u => 1 / β u ^ 2) (Ioo s t)) :
    t - s ≤ 4 * clock β s t := by
  have hiC : IntegrableOn (fun _ : ℝ => (1/4 : ℝ)) (Ioo s t) volume :=
    integrableOn_const (by simp [Real.volume_Ioo])
  have h := setIntegral_mono_on hiC hi measurableSet_Ioo (fun x hx => by
    obtain ⟨h1,h2⟩ := hβ x hx
    apply (le_div_iff₀ (sq_pos_of_pos (by linarith))).2
    nlinarith [mul_nonneg (show 0 ≤ 2-β x by linarith) (show 0 ≤ 2+β x by linarith)])
  rw [setIntegral_const, Real.volume_real_Ioo_of_le hst.le, smul_eq_mul] at h
  unfold clock
  linarith

private theorem history_bound {β : ℝ → ℝ} {s t : ℝ} (hst : s < t)
    (hd : deriv β s ≤ 0) (hc : 0 < clock β s t) (hc' : t-s ≤ 4 * clock β s t) :
    -history β t s ≤ 8 * ((-deriv β s) / Real.sqrt (t-s)) := by
  let a := clock β s t
  let d := t-s
  have hk := kernel_le hc (sub_pos.mpr hst) hc'
  have hK : 0 ≤ d / (a * Real.sqrt a) := by dsimp [d,a]; positivity
  have hg := gaussian_le_one (d / Real.sqrt a)
  have hu : d / (a * Real.sqrt a) * gaussian (d / Real.sqrt a) ≤ 8 / Real.sqrt d :=
    (mul_le_of_le_one_right hK hg).trans hk
  have h := mul_le_mul_of_nonneg_left hu (neg_nonneg.mpr hd)
  change -(deriv β s * d / (a * Real.sqrt a) * gaussian (d / Real.sqrt a)) ≤
    8 * ((-deriv β s) / Real.sqrt d)
  convert h using 1 <;> first | rfl | ring

private theorem entire {β : ℝ → ℝ} (h0 : β 0 = 2)
    (hc : ContinuousWithinAt β (Ici 0) 0) (hd : DifferentiableOn ℝ β (Ioi 0))
    (hs : StrictAntiOn β (Ici 0))
    (hclock : ∀ s t : ℝ, 0 ≤ s → s < t →
      IntegrableOn (fun u => 1 / β u ^ 2) (Ioo s t) ∧ 0 < clock β s t)
    (heq : ∀ t : ℝ, 0 < t → IntegrableOn (history β t) (Ioo 0 t) ∧
      deriv β t * β t ^ 2 = (1 / 2 : ℝ) * ∫ s in Ioo 0 t, history β t s) : False := by
  obtain ⟨T,hT,hsmall,hβ⟩ := small_time h0 hc
  let g : ℝ → ℝ := fun x => -deriv β x
  have hD {x : ℝ} (hx : 0 < x) : HasDerivAt β (deriv β x) x :=
    ((hd x hx).differentiableAt (Ioi_mem_nhds hx)).hasDerivAt
  have hnon {x : ℝ} (hx : 0 < x) : 0 ≤ g x := by
    have h := hs.antitoneOn.derivWithin_nonpos (x := x)
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at h
    exact neg_nonneg.mpr h
  have hcont : ContinuousOn (fun x => -β x) (Icc 0 T) := by
    intro x hx
    rcases eq_or_lt_of_le hx.1 with h | h
    · subst x
      exact (hc.mono Icc_subset_Ici_self).neg
    · exact (hD h).continuousAt.neg.continuousWithinAt
  have hder : ∀ x ∈ Ioo 0 T, HasDerivAt (fun y => -β y) (g x) x :=
    fun _ hx => (hD hx.1).neg
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hder (fun _ hx => hnon hx.1)
  have hintI := (intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).2 hint
  have hmass := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT.le hcont hder hintI
  rw [intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo] at hmass
  have hpos : 0 < ∫ x in Ioo 0 T, g x := by
    rw [hmass]
    linarith [hs (show (0:ℝ) ∈ Ici 0 by simp) (show T ∈ Ici 0 from hT.le) hT]
  apply volterra_no_mass hT hsmall (hint.mono_set Ioo_subset_Ioc_self) (fun _ hx => hnon hx.1)
    hpos
  intro t ht htint
  obtain ⟨hh,he⟩ := heq t ht.1
  have hhist : (∫ s in Ioo 0 t, -history β t s) ≤
      8 * ∫ s in Ioo 0 t, g s / Real.sqrt (t-s) := by
    rw [← integral_const_mul]
    apply setIntegral_mono_on hh.neg (htint.const_mul 8) measurableSet_Ioo
    intro s hst
    obtain ⟨hci,hcp⟩ := hclock s t hst.1.le hst.2
    apply history_bound hst.2 (neg_nonneg.mp (hnon hst.1)) hcp
    apply clock_lower hst.2 _ hci
    intro u hu
    have hu0 : 0 ≤ u := (hst.1.trans hu.1).le
    exact ⟨(hβ u ⟨hu0,(hu.2.trans ht.2).le⟩).le, by
      simpa only [h0] using hs.antitoneOn (show (0:ℝ) ∈ Ici 0 by simp) (show u ∈ Ici 0 from hu0) hu0⟩
  rw [integral_neg] at hhist
  have hbt := hβ t ⟨ht.1.le,ht.2.le⟩
  have hb2 : 1 ≤ β t ^ 2 := by nlinarith [sq_nonneg (β t - 1)]
  have hgt := hnon ht.1
  change 0 ≤ -deriv β t at hgt
  change -deriv β t ≤ _
  nlinarith [mul_nonneg hgt (sub_nonneg.mpr hb2)]

end OMA.MO413069

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_413069.main) := by
  rintro ⟨β, h0, hc, hd, hs, hclock, heq⟩
  exact OMA.MO413069.entire h0 hc hd hs hclock heq
