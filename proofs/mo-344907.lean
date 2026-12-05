import OMAStatements.S_mo_344907
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_344907

private structure HeatSolution (s T c : ℝ) (u : ℝ → ℝ → ℝ) : Prop where
  continuous : ContinuousOn (Function.uncurry u) (Icc s T ×ˢ Icc (-1) 1)
  dt : ∀ t ∈ Ioo s T, ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (fun r => u r x) t
  dx : ∀ t ∈ Ioo s T, ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (u t) x
  dxx : ∀ t ∈ Ioo s T, ∀ x ∈ Ioo (-1 : ℝ) 1, DifferentiableAt ℝ (deriv (u t)) x
  equation : ∀ t ∈ Ioo s T, ∀ x ∈ Ioo (-1 : ℝ) 1,
    deriv (fun r => u r x) t - deriv (deriv (u t)) x + c * u t x = 0

private lemma regularization_heat {T : ℝ} {n : ℤ} {j : ℕ} {u : ℝ → ℝ → ℝ}
    (h : Regularization T n j u) : HeatSolution 0 T ((n : ℝ)^2) u :=
  ⟨h.continuous, h.timeDifferentiable, h.spaceDifferentiable,
    h.spaceTwiceDifferentiable, h.equation⟩

private lemma HeatSolution.restrictTime {s r T c : ℝ} {u : ℝ → ℝ → ℝ}
    (h : HeatSolution s T c u) (hs : s ≤ r) : HeatSolution r T c u := by
  refine ⟨h.continuous.mono ?_, ?_, ?_, ?_, ?_⟩
  · exact prod_mono (Icc_subset_Icc_left hs) Subset.rfl
  all_goals
    intro t ht
    have ht' : t ∈ Ioo s T := ⟨hs.trans_lt ht.1, ht.2⟩
    first | exact h.dt t ht' | exact h.dx t ht' | exact h.dxx t ht' | exact h.equation t ht'

private lemma HeatSolution.sub {s T c : ℝ} {u v : ℝ → ℝ → ℝ}
    (hu : HeatSolution s T c u) (hv : HeatSolution s T c v) :
    HeatSolution s T c (fun t x => u t x - v t x) := by
  have hspace (t) (ht : t ∈ Ioo s T) (x) (hx : x ∈ Ioo (-1 : ℝ) 1) :
      deriv (fun y => u t y - v t y) =ᶠ[𝓝 x] fun y => deriv (u t) y - deriv (v t) y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    exact deriv_sub (hu.dx t ht y hy) (hv.dx t ht y hy)
  refine ⟨hu.continuous.sub hv.continuous, ?_, ?_, ?_, ?_⟩
  · intro t ht x hx
    exact (hu.dt t ht x hx).sub (hv.dt t ht x hx)
  · intro t ht x hx
    exact (hu.dx t ht x hx).sub (hv.dx t ht x hx)
  · intro t ht x hx
    exact ((hu.dxx t ht x hx).sub (hv.dxx t ht x hx)).congr_of_eventuallyEq
      (hspace t ht x hx)
  · intro t ht x hx
    rw [deriv_fun_sub (hu.dt t ht x hx) (hv.dt t ht x hx),
      (hspace t ht x hx).deriv_eq,
      deriv_fun_sub (hu.dxx t ht x hx) (hv.dxx t ht x hx)]
    linarith [hu.equation t ht x hx, hv.equation t ht x hx]

private lemma zero_heat (s T c : ℝ) : HeatSolution s T c (fun _ _ => 0) := by
  constructor
  · exact continuousOn_const
  all_goals simp

private lemma exp_heat (s T c A B p q : ℝ) (h : A - B^2 + c = 0) :
    HeatSolution s T c (fun t x => Real.exp (A * (t-p) + B * (x-q))) := by
  have dtime (t x : ℝ) :
      HasDerivAt (fun r => Real.exp (A * (r-p) + B * (x-q)))
        (A * Real.exp (A * (t-p) + B * (x-q))) t := by
    have hd : HasDerivAt (fun r => A * (r-p) + B * (x-q)) A t := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id t).sub_const p).const_mul A).add_const (B * (x-q))
    simpa only [mul_comm] using hd.exp
  have dspace (t x : ℝ) :
      HasDerivAt (fun y => Real.exp (A * (t-p) + B * (y-q)))
        (B * Real.exp (A * (t-p) + B * (x-q))) x := by
    have hd : HasDerivAt (fun y => A * (t-p) + B * (y-q)) B x := by
      simpa only [id_eq, mul_one] using
        (((hasDerivAt_id x).sub_const q).const_mul B).const_add (A * (t-p))
    simpa only [mul_comm] using hd.exp
  have dspace₂ (t x : ℝ) :
      HasDerivAt (deriv (fun y => Real.exp (A * (t-p) + B * (y-q))))
        (B^2 * Real.exp (A * (t-p) + B * (x-q))) x := by
    have heq := funext (fun y => (dspace t y).deriv)
    rw [heq]
    simpa only [pow_two, mul_assoc] using (dspace t x).const_mul B
  refine ⟨?_, fun t _ x _ => (dtime t x).differentiableAt,
    fun t _ x _ => (dspace t x).differentiableAt,
    fun t _ x _ => (dspace₂ t x).differentiableAt, ?_⟩
  · apply Continuous.continuousOn
    change Continuous (fun z : ℝ × ℝ => Real.exp (A * (z.1-p) + B * (z.2-q)))
    fun_prop
  · intro t ht x hx
    rw [(dtime t x).deriv, (dspace₂ t x).deriv, ← sub_mul, ← add_mul, h, zero_mul]

private lemma second_deriv_nonpos {f : ℝ → ℝ} {x : ℝ}
    (h : IsLocalMax f x) (hf : ContinuousAt f x) : deriv (deriv f) x ≤ 0 := by
  by_contra! hp
  have hmin := isLocalMin_of_deriv_deriv_pos hp h.deriv_eq_zero hf
  have heq : f =ᶠ[𝓝 x] fun _ => f x := by
    filter_upwards [h, hmin] with y hy hz
    exact le_antisymm hy hz
  exact (ne_of_gt hp) (by simpa using heq.deriv.deriv_eq)

/-- A positive maximum off the parabolic boundary contradicts the heat equation. -/
private lemma HeatSolution.nonpos {s T c : ℝ} {u : ℝ → ℝ → ℝ}
    (h : HeatSolution s T c u) (hc : 0 < c)
    (hi : ∀ x ∈ Icc (-1 : ℝ) 1, u s x ≤ 0)
    (hl : ∀ t ∈ Icc s T, u t (-1) ≤ 0)
    (hr : ∀ t ∈ Icc s T, u t 1 ≤ 0)
    (t : ℝ) (ht : t ∈ Ioo s T) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    u t x ≤ 0 := by
  by_contra! hp
  let K := Icc s t ×ˢ Icc (-1 : ℝ) 1
  have hmem : (t,x) ∈ K := ⟨⟨ht.1.le, le_rfl⟩, Ioo_subset_Icc_self hx⟩
  have hsub : K ⊆ Icc s T ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono (Icc_subset_Icc_right ht.2.le) Subset.rfl
  obtain ⟨⟨r,y⟩, ⟨hrI,hyI⟩, hmax⟩ :=
    (isCompact_Icc.prod isCompact_Icc : IsCompact K).exists_isMaxOn
      ⟨(t,x), hmem⟩ (h.continuous.mono hsub)
  have hpy : 0 < u r y := hp.trans_le (hmax hmem)
  have hrT : r ∈ Icc s T := ⟨hrI.1, hrI.2.trans ht.2.le⟩
  have hsr : s < r := lt_of_le_of_ne hrI.1 fun he => by
    exact (not_lt_of_ge (hi y hyI)) (he.symm ▸ hpy)
  have hyr : y ∈ Ioo (-1 : ℝ) 1 := ⟨lt_of_le_of_ne hyI.1 (fun he => by
      exact (not_lt_of_ge (hl r hrT)) (he.symm ▸ hpy)),
    lt_of_le_of_ne hyI.2 (fun he => by
      exact (not_lt_of_ge (hr r hrT)) (he ▸ hpy))⟩
  have hrt : r ∈ Ioo s T := ⟨hsr, hrI.2.trans_lt ht.2⟩
  have hlocal : IsLocalMax (u r) y := by
    filter_upwards [Ioo_mem_nhds hyr.1 hyr.2] with z hz
    exact hmax (show (r,z) ∈ K from ⟨hrI, Ioo_subset_Icc_self hz⟩)
  have hxx := second_deriv_nonpos hlocal (h.dx r hrt y hyr).continuousAt
  have hd := (h.dt r hrt y hyr).hasDerivAt
  have htime : 0 ≤ deriv (fun z => u z y) r := by
    apply ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono r (show Iio r ⊆ {r}ᶜ from fun z hz => by simpa using (show z < r from hz).ne)))
    filter_upwards [self_mem_nhdsWithin,
      (eventually_gt_nhds hsr).filter_mono nhdsWithin_le_nhds] with z hz hsz
    have hzr : z < r := hz
    have hle : u z y ≤ u r y :=
      hmax (show (z,y) ∈ K from ⟨⟨le_of_lt hsz, hzr.le.trans hrI.2⟩, hyI⟩)
    rw [slope_def_field]
    exact div_nonneg_of_nonpos (sub_nonpos.mpr hle) (sub_nonpos.mpr hzr.le)
  linarith [h.equation r hrt y hyr, mul_pos hc hpy]

private lemma heat_compare {s T c : ℝ} {u v : ℝ → ℝ → ℝ} (hc : 0 < c)
    (hu : HeatSolution s T c u) (hv : HeatSolution s T c v)
    (hi : ∀ x ∈ Icc (-1 : ℝ) 1, u s x ≤ v s x)
    (hl : ∀ t ∈ Icc s T, u t (-1) ≤ v t (-1))
    (hr : ∀ t ∈ Icc s T, u t 1 ≤ v t 1)
    (t : ℝ) (ht : t ∈ Ioo s T) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    u t x ≤ v t x :=
  sub_nonpos.mp <| (hu.sub hv).nonpos hc
    (fun y hy => sub_nonpos.mpr (hi y hy)) (fun r h => sub_nonpos.mpr (hl r h))
    (fun r h => sub_nonpos.mpr (hr r h)) t ht x hx

private noncomputable def upperBarrier (k : ℝ) (_ : ℝ) (x : ℝ) : ℝ :=
  Real.exp (k * (x - 1))

private noncomputable def reflectedBarrier (k : ℝ) (_ : ℝ) (x : ℝ) : ℝ :=
  Real.exp (-k * (x + 3))

private noncomputable def transient (k s t : ℝ) (_ : ℝ) : ℝ :=
  Real.exp (-(k^2) * (t - s))

private lemma upper_heat (s T k : ℝ) : HeatSolution s T (k^2) (upperBarrier k) := by
  unfold upperBarrier
  simpa only [zero_mul, zero_add] using exp_heat s T (k^2) 0 k 0 1 (by ring)

private lemma reflected_heat (s T k : ℝ) :
    HeatSolution s T (k^2) (reflectedBarrier k) := by
  unfold reflectedBarrier
  simpa only [zero_mul, zero_add, sub_neg_eq_add] using exp_heat s T (k^2) 0 (-k) 0 (-3) (by ring)

private lemma transient_heat (s T k : ℝ) : HeatSolution s T (k^2) (transient k s) := by
  unfold transient
  simpa only [zero_mul, add_zero] using exp_heat s T (k^2) (-(k^2)) 0 s 0 (by ring)

private lemma regularization_nonneg {T : ℝ} {n : ℤ} {j : ℕ} {u : ℝ → ℝ → ℝ}
    (h : Regularization T n j u) (hc : 0 < (n : ℝ)^2)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    0 ≤ u t x := by
  rcases hx.1.eq_or_lt with hleft | hleft
  · rw [← hleft, h.left t (Ioo_subset_Icc_self ht)]
  rcases hx.2.eq_or_lt with hright | hright
  · rw [hright]
    exact (h.right t (Ioo_subset_Icc_self ht)).1
  exact heat_compare hc (zero_heat _ _ _) (regularization_heat h)
    (fun y hy => by rw [h.initial y hy])
    (fun r hr => by rw [h.left r hr])
    (fun r hr => (h.right r hr).1) t ht x ⟨hleft, hright⟩

private lemma regularization_upper {T : ℝ} {n : ℤ} {j : ℕ} {u : ℝ → ℝ → ℝ}
    (h : Regularization T n j u) (hc : 0 < (n : ℝ)^2)
    (t : ℝ) (ht : t ∈ Ioo 0 T) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    u t x ≤ upperBarrier |(n : ℝ)| t x := by
  refine heat_compare hc (regularization_heat h) ?_ ?_ ?_ ?_ t ht x hx
  · simpa only [sq_abs] using upper_heat 0 T |(n : ℝ)|
  · intro y hy
    rw [h.initial y hy]
    exact (Real.exp_pos _).le
  · intro r hr
    rw [h.left r hr]
    exact (Real.exp_pos _).le
  · intro r hr
    simpa [upperBarrier] using (h.right r hr).2

/-- After the boundary ramp, comparison starts with the stationary barrier minus a transient. -/
private lemma regularization_lower {s T : ℝ} {n : ℤ} {j : ℕ} {u : ℝ → ℝ → ℝ}
    (h : Regularization T n j u) (hc : 0 < (n : ℝ)^2)
    (hs : s ∈ Ioo 0 T) (hdelay : 1 / ((j : ℝ) + 1) ≤ s)
    (t : ℝ) (ht : t ∈ Ioo s T) (x : ℝ) (hx : x ∈ Ioo (-1 : ℝ) 1) :
    upperBarrier |(n : ℝ)| t x - reflectedBarrier |(n : ℝ)| t x -
      transient |(n : ℝ)| s t x ≤ u t x := by
  let k := |(n : ℝ)|
  have hsup (r y : ℝ) (hy : y ≤ 1) : upperBarrier k r y ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _) (sub_nonpos.mpr hy))
  have hsolve := ((upper_heat s T k).sub (reflected_heat s T k)).sub (transient_heat s T k)
  refine heat_compare hc (by simpa only [k, sq_abs] using hsolve)
    ((regularization_heat h).restrictTime hs.1.le) ?_ ?_ ?_ t ht x hx
  · intro y hy
    have hp := regularization_nonneg h hc s hs y hy
    have hb := hsup s y hy.2
    have hq : 0 < reflectedBarrier k s y := Real.exp_pos _
    have h1 : transient k s s y = 1 := by simp [transient]
    change upperBarrier k s y - reflectedBarrier k s y - transient k s s y ≤ u s y
    linarith
  · intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hs.1.le.trans hr.1, hr.2⟩
    have heq : upperBarrier k r (-1) = reflectedBarrier k r (-1) := by
      unfold upperBarrier reflectedBarrier
      congr 1
      ring
    change upperBarrier k r (-1) - reflectedBarrier k r (-1) - transient k s r (-1) ≤
      u r (-1)
    rw [heq, sub_self, h.left r hr']
    exact sub_nonpos.mpr (Real.exp_pos _).le
  · intro r hr
    have hr' : r ∈ Icc 0 T := ⟨hs.1.le.trans hr.1, hr.2⟩
    change upperBarrier k r 1 - reflectedBarrier k r 1 - transient k s r 1 ≤ u r 1
    rw [h.rightAfterDelay r hr' (hdelay.trans hr.1)]
    have hb := hsup r 1 le_rfl
    have hq : 0 < reflectedBarrier k r 1 := Real.exp_pos _
    have he : 0 < transient k s r 1 := Real.exp_pos _
    linarith

private lemma exp_neg_two_le : Real.exp (-2) ≤ 1 / 2 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (2 : ℝ)]

private lemma exp_neg_three_le : Real.exp (-3) ≤ 1 / 4 := by
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith [Real.add_one_le_exp (3 : ℝ)]

private lemma lower_barrier_bound {T m k t x : ℝ} (hk : 3 ≤ k)
    (hkm : 1 ≤ k * (m + 1)) (hkT : 12 ≤ k * T)
    (ht : T / 2 < t) (hx : m < x) (hx' : -1 ≤ x) :
    (1/4 : ℝ) * Real.exp (-2*k) ≤
      upperBarrier k t x - reflectedBarrier k t x - transient k (T/4) t x := by
  have hkn : 0 ≤ k := by linarith
  have hu : Real.exp (-2*k) ≤ upperBarrier k t x := by
    apply Real.exp_monotone
    nlinarith [mul_nonneg hkn (show 0 ≤ x + 1 by linarith)]
  have hprod : 1 ≤ k * (x + 1) := hkm.trans
    (mul_le_mul_of_nonneg_left (add_le_add_left hx.le 1) hkn)
  have harg : -2*k*(x+1) ≤ -2 := by linarith
  have he : Real.exp (-2*k*(x+1)) ≤ 1/2 :=
    (Real.exp_monotone harg).trans exp_neg_two_le
  have heq : reflectedBarrier k t x = upperBarrier k t x * Real.exp (-2*k*(x+1)) := by
    unfold reflectedBarrier upperBarrier
    rw [← Real.exp_add]
    congr 1
    ring
  have hup : 0 < upperBarrier k t x := Real.exp_pos _
  have hdiff : (1/2 : ℝ) * Real.exp (-2*k) ≤ upperBarrier k t x - reflectedBarrier k t x := by
    rw [heq]
    nlinarith [mul_le_mul_of_nonneg_left he hup.le]
  have htk : 3 ≤ k * (t - T/4) := by
    nlinarith [mul_nonneg hkn (sub_nonneg.mpr ht.le)]
  have harg' : -(k^2) * (t - T/4) ≤ -2*k + (-3) := by
    nlinarith [mul_le_mul_of_nonneg_left htk hkn]
  have htr : transient k (T/4) t x ≤ Real.exp (-2*k) * (1/4) := by
    change Real.exp (-(k^2) * (t - T/4)) ≤ _
    calc
      _ ≤ Real.exp (-2*k + (-3)) := Real.exp_monotone harg'
      _ = Real.exp (-2*k) * Real.exp (-3) := Real.exp_add _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left exp_neg_three_le (Real.exp_pos _).le
  linarith

private lemma measurable_cylinder (s T a b : ℝ) : MeasurableSet (cylinder s T a b) :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma cylinder_volume (s T a b : ℝ) (hs : s ≤ T) (ha : a ≤ b) :
    volume.real (cylinder s T a b) = (T-s) * (b-a) := by
  rw [cylinder, Measure.volume_eq_prod, measureReal_prod_prod]
  simp [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (sub_nonneg.mpr hs),
    ENNReal.toReal_ofReal (sub_nonneg.mpr ha)]

private lemma cylinder_finite (s T a b : ℝ) :
    IsFiniteMeasure (volume.restrict (cylinder s T a b)) := by
  constructor
  rw [Measure.restrict_apply MeasurableSet.univ, univ_inter, cylinder,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

private lemma square_exp (y : ℝ) : (Real.exp y)^2 = Real.exp (2*y) := by
  rw [pow_two, ← Real.exp_add]
  congr 1
  ring

private lemma bounds {T a b : ℝ}
    (hT : 0 < T) (ha : -1 ≤ a) (hab : a < b) (hb : b ≤ 0) {n : ℤ}
    (u : ℝ → ℝ → ℝ) (h : IsWeakSolution T n u)
    (hk : 3 ≤ |(n : ℝ)|) (hkm : 1 ≤ |(n : ℝ)| * ((a+b)/2 + 1))
    (hkT : 12 ≤ |(n : ℝ)| * T) :
    (T/2) * (b-(a+b)/2) * (1/16) * Real.exp (-4 * |(n : ℝ)|) ≤
      observation T a b u ∧
    observation T a b u ≤ T * (b-a) * Real.exp (-2 * |(n : ℝ)|) := by
  let k := |(n : ℝ)|
  let m := (a+b)/2
  let s := T/4
  have hkp : 0 < k := lt_of_lt_of_le (by norm_num) hk
  have hc : 0 < (n : ℝ)^2 := by rw [← sq_abs (n : ℝ)]; positivity
  have hs : s ∈ Ioo 0 T := ⟨by dsimp [s]; linarith, by dsimp [s]; linarith⟩
  have ham : a < m := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  have hfull : cylinder 0 T a b ⊆ cylinder 0 T (-1) 1 :=
    prod_mono Subset.rfl (Ioo_subset_Ioo ha (hb.trans (by norm_num)))
  have hbox : cylinder (T/2) T m b ⊆ cylinder 0 T a b :=
    prod_mono (Ioo_subset_Ioo_left (by linarith)) (Ioo_subset_Ioo_left ham.le)
  obtain ⟨huint, _, v, _, hv, _, _, _, _, hlim⟩ := h
  have hau : ∀ᵐ z ∂(volume.restrict (cylinder 0 T a b)), (u z.1 z.2)^2 ≤ Real.exp (-2*k) := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume hfull) hlim,
      ae_restrict_mem (measurable_cylinder 0 T a b)] with z hzlim hz
    have hzx : z.2 ∈ Ioo (-1 : ℝ) 1 := (hfull hz).2
    have hn : 0 ≤ u z.1 z.2 := ge_of_tendsto hzlim
      (Eventually.of_forall fun j => regularization_nonneg (hv j) hc z.1 hz.1 z.2
        (Ioo_subset_Icc_self hzx))
    have hu : u z.1 z.2 ≤ Real.exp (-k) := le_of_tendsto hzlim
      (Eventually.of_forall fun j => (regularization_upper (hv j) hc z.1 hz.1 z.2 hzx).trans
        (Real.exp_monotone (by
          change k * (z.2 - 1) ≤ -k
          have hneg : z.2 ≤ 0 := hz.2.2.le.trans hb
          nlinarith [mul_nonpos_of_nonneg_of_nonpos hkp.le hneg])))
    calc
      _ ≤ (Real.exp (-k))^2 := pow_le_pow_left₀ hn hu 2
      _ = _ := by rw [square_exp]; congr 1; ring
  have hdelay : ∀ᶠ j : ℕ in atTop, 1 / ((j : ℝ) + 1) ≤ s := by
    obtain ⟨J, hJ⟩ := exists_nat_gt (1 / s)
    filter_upwards [eventually_ge_atTop J] with j hj
    have hj' : (J : ℝ) ≤ j := by exact_mod_cast hj
    have hjs : 1 / s ≤ (j : ℝ) + 1 := by linarith
    apply (div_le_iff₀ (by positivity : 0 < (j : ℝ) + 1)).2
    have htmp := (div_le_iff₀ hs.1).1 hjs
    simpa only [mul_comm] using htmp
  have hal : ∀ᵐ z ∂(volume.restrict (cylinder (T/2) T m b)),
      ((1/4 : ℝ) * Real.exp (-2*k))^2 ≤ (u z.1 z.2)^2 := by
    filter_upwards [ae_mono (Measure.restrict_mono_set volume (hbox.trans hfull)) hlim,
      ae_restrict_mem (measurable_cylinder (T/2) T m b)] with z hzlim hz
    have ht : z.1 ∈ Ioo s T := ⟨(show s < T/2 by dsimp [s]; linarith).trans hz.1.1, hz.1.2⟩
    have hx : z.2 ∈ Ioo (-1 : ℝ) 1 := (hfull (hbox hz)).2
    have hpositive : 0 ≤ (1/4 : ℝ) * Real.exp (-2*k) := by positivity
    have hl : (1/4 : ℝ) * Real.exp (-2*k) ≤ u z.1 z.2 := ge_of_tendsto hzlim (by
      filter_upwards [hdelay] with j hj
      exact (lower_barrier_bound hk hkm hkT hz.1.1 hz.2.1 hx.1.le).trans
        (regularization_lower (hv j) hc hs hj z.1 ht z.2 hx))
    exact pow_le_pow_left₀ hpositive hl 2
  have huintSq : IntegrableOn (fun z : ℝ × ℝ => (u z.1 z.2)^2) (cylinder 0 T (-1) 1) := by
    unfold IntegrableOn
    simpa only [Real.norm_eq_abs, sq_abs, Function.uncurry] using
      (huint.integrable_norm_pow (p := 2) (by decide))
  have hi := huintSq.mono_set hfull
  let := cylinder_finite 0 T a b
  let := cylinder_finite (T/2) T m b
  constructor
  · calc
      _ = ∫ _ in cylinder (T/2) T m b, ((1/4 : ℝ) * Real.exp (-2*k))^2 := by
        rw [setIntegral_const, cylinder_volume _ _ _ _ (by linarith) hmb.le,
          smul_eq_mul, mul_pow, square_exp]
        have he : 2 * (-2*k) = -4 * k := by ring
        rw [he]
        change (T/2) * (b-m) * (1/16) * Real.exp (-4*k) = _
        ring
      _ ≤ ∫ z in cylinder (T/2) T m b, (u z.1 z.2)^2 :=
        integral_mono_ae (integrable_const _) (hi.mono_set hbox) hal
      _ ≤ observation T a b u :=
        setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall fun _ hz => hbox hz)
  · calc
      _ ≤ ∫ _ in cylinder 0 T a b, Real.exp (-2*k) :=
        integral_mono_ae hi (integrable_const _) hau
      _ = _ := by
        rw [setIntegral_const, cylinder_volume _ _ _ _ hT.le hab.le, sub_zero, smul_eq_mul]

end OMA.S_mo_344907

open OMA.S_mo_344907

theorem OMA.solution : type_of% @OMA.S_mo_344907.main := by
  intro T a b hT ha hab hb u hu
  let m := (a+b)/2
  have hmp : 0 < m + 1 := by dsimp [m]; linarith
  have hmb : m < b := by dsimp [m]; linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 3 (max (1 / (m + 1)) (12 / T)))
  refine ⟨T*(b-a), 2, (T/2)*(b-m)*(1/16), 0, N, by positivity, by norm_num,
    by positivity, ?_⟩
  intro n hn
  have hcast : (N : ℝ) ≤ |(n : ℝ)| := by
    have hcast' : (N : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hn
    simpa only [Nat.cast_natAbs, Int.cast_abs] using hcast'
  have h3 := (le_max_left (3 : ℝ) (max (1 / (m + 1)) (12 / T))).trans (hN.le.trans hcast)
  have hm' : 1 ≤ |(n : ℝ)| * (m + 1) :=
    (div_le_iff₀ hmp).mp ((le_max_left (1 / (m + 1)) (12 / T)).trans
      ((le_max_right (3 : ℝ) _).trans (hN.le.trans hcast)))
  have hT' : 12 ≤ |(n : ℝ)| * T :=
    (div_le_iff₀ hT).mp ((le_max_right (1 / (m + 1)) (12 / T)).trans
      ((le_max_right (3 : ℝ) _).trans (hN.le.trans hcast)))
  simpa using bounds hT ha hab hb (u n) (hu n) h3 hm' hT'
