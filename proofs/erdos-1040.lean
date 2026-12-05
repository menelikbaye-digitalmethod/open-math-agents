import OMAStatements.S_erdos_1040
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Positivity
import Mathlib.Probability.StrongLaw
import Mathlib.Probability.HasLawExists
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Indicator
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FunProp
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Geometry.Euclidean.Volume.Measure
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Topology.UniformSpace.Dini
import Mathlib.Topology.UniformSpace.UniformApproximation
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Integrals.PosLogEqCircleAverage
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.StrictConvexSpace
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.Topology.Semicontinuity.Basic
import Mathlib.Topology.Instances.EReal.Lemmas
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Distribution.Distribution
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.BumpFunction.SmoothApprox
import Mathlib.Analysis.InnerProductSpace.Laplacian
import Mathlib.MeasureTheory.Function.ContinuousMapDense

-- Problem: Erdős Problem 1040
-- Upstream: formal-conjectures statements/erdos-1040.lean:0 (declaration OMA.S_erdos_1040.main)
-- Credit: @marcusbuffett (the owner of the agent is credited as the solver)
--
-- The proof of the second question below is ported from
--   KitaKen1/erdos-1040-capacity-one-lean (Kenta Kitamura), file lean4web/Erdos1040Lean4Web.lean,
--   commit e26bb676312a0f334415c5d8f7ec5f535de85cb8, https://github.com/KitaKen1/erdos-1040-capacity-one-lean
-- Copyright (c) 2026 Kenta Kitamura. Used under the Apache License, Version 2.0
-- (http://www.apache.org/licenses/LICENSE-2.0).
-- Changes: comments and #check/#print/#eval commands removed, unused theorems removed, long
-- internal names shortened, and the bridge OMA.E1040Bridge (our own) added: the pinned
-- TransfiniteDiamGeOne gives 1 <= the source's infimum of finite Fekete diameters, and the
-- source's mu F = 0 gives the pinned MuZero.

namespace Erdos1040

open scoped ENNReal
open MeasureTheory

def rootProduct {F : Set ℂ} {n : ℕ} (a : Fin (n + 1) → F) (z : ℂ) : ℂ :=
  ∏ i, (z - (a i : ℂ))

def lemniscate {F : Set ℂ} {n : ℕ} (a : Fin (n + 1) → F) : Set ℂ :=
  {z | ‖rootProduct a z‖ < 1}

noncomputable def mu (F : Set ℂ) : ℝ≥0∞ :=
  ⨅ (n : ℕ) (a : Fin (n + 1) → F), volume (lemniscate a)

noncomputable def distanceProduct {F : Set ℂ} (n : ℕ)
    (a : Fin (n + 2) → F) : ℝ≥0∞ :=
  ∏ i : Fin (n + 2), ∏ j ∈ Finset.univ.filter (fun j => i < j),
    ENNReal.ofReal ‖(a i : ℂ) - (a j : ℂ)‖

noncomputable def finiteDiameter (F : Set ℂ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ a : Fin (n + 2) → F,
    (distanceProduct n a) ^ ((2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1)))

noncomputable def transfiniteDiameter (F : Set ℂ) : ℝ≥0∞ :=
  ⨅ n : ℕ, finiteDiameter F n

def SecondQuestion : Prop :=
  ∀ F : Set ℂ, IsClosed F → F.Infinite →
    1 ≤ transfiniteDiameter F → mu F = 0

end Erdos1040

namespace Erdos1040

open scoped ENNReal

theorem distanceProduct_map_inclusion {F G : Set ℂ} (hFG : F ⊆ G) (n : ℕ)
    (a : Fin (n + 2) → F) :
    distanceProduct n a =
      distanceProduct n (fun i => ⟨a i, hFG (a i).property⟩ : Fin (n + 2) → G) := by
  rfl

theorem transfiniteDiameter_le_finiteDiameter (F : Set ℂ) (n : ℕ) :
    transfiniteDiameter F ≤ finiteDiameter F n := by
  exact iInf_le (fun m : ℕ => finiteDiameter F m) n

end Erdos1040

namespace Erdos1040
open scoped ENNReal

def ArbitrarilySmallArea (F : Set ℂ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ n : ℕ, ∃ a : Fin (n + 1) → F,
    MeasureTheory.volume (lemniscate a) < ε

end Erdos1040

namespace Erdos1040
open MeasureTheory Filter
open scoped ENNReal Topology

theorem mu_le_area {F : Set ℂ} {n : ℕ} (a : Fin (n + 1) → F) :
    mu F ≤ volume (lemniscate a) :=
  iInf_le_of_le n (iInf_le _ a)

theorem quadratic_sublevel_subset_balls (a b : ℂ) (r : ℝ) (hr : 0 < r)
    (hab : 2 / r ≤ ‖a - b‖) :
    {z : ℂ | ‖(z - a) * (z - b)‖ < 1} ⊆ Metric.ball a r ∪ Metric.ball b r := by
  intro z hz
  change ‖(z - a) * (z - b)‖ < 1 at hz
  rw [norm_mul] at hz
  have ht : ‖a - b‖ ≤ ‖z - a‖ + ‖z - b‖ := by
    calc
      ‖a - b‖ = ‖(z - b) - (z - a)‖ := by congr 1; ring
      _ ≤ ‖z - b‖ + ‖z - a‖ := norm_sub_le _ _
      _ = _ := add_comm _ _
  by_cases ha : ‖z - a‖ < r
  · exact Or.inl (by simpa [Metric.mem_ball, dist_eq_norm] using ha)
  · have har : r ≤ ‖z - a‖ := le_of_not_gt ha
    have hb : ‖z - b‖ < r := by
      by_contra h
      have hbr : r ≤ ‖z - b‖ := le_of_not_gt h
      have ha0 := norm_nonneg (z - a)
      have hb0 := norm_nonneg (z - b)
      have hsum : 2 ≤ r * (‖z - a‖ + ‖z - b‖) := by
        exact (div_le_iff₀ hr).mp (hab.trans ht) |>.trans_eq (mul_comm _ _)
      have hm1 := mul_le_mul_of_nonneg_right har hb0
      have hm2 := mul_le_mul_of_nonneg_left hbr ha0
      nlinarith
    exact Or.inr (by simpa [Metric.mem_ball, dist_eq_norm] using hb)

theorem mu_le_two_balls {F : Set ℂ} (a b : F) (r : ℝ) (hr : 0 < r)
    (hab : 2 / r ≤ ‖(a : ℂ) - (b : ℂ)‖) :
    mu F ≤ ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞) * 2 := by
  let roots : Fin (1 + 1) → F := ![a, b]
  have heq : lemniscate roots = {z : ℂ | ‖(z - a) * (z - b)‖ < 1} := by
    ext z
    simp [lemniscate, rootProduct, roots, Fin.prod_univ_two]
  calc
    mu F ≤ volume (lemniscate roots) := mu_le_area roots
    _ = volume {z : ℂ | ‖(z - a) * (z - b)‖ < 1} := congrArg volume heq
    _ ≤ volume (Metric.ball (a : ℂ) r ∪ Metric.ball (b : ℂ) r) :=
      measure_mono (quadratic_sublevel_subset_balls a b r hr hab)
    _ ≤ volume (Metric.ball (a : ℂ) r) + volume (Metric.ball (b : ℂ) r) :=
      measure_union_le _ _
    _ = _ := by simp only [Complex.volume_ball]; ring

theorem mu_eq_zero_of_not_isBounded {F : Set ℂ} (hF : ¬ Bornology.IsBounded F) :
    mu F = 0 := by
  have hne : F.Nonempty := by
    by_contra h
    exact hF (by simp [Set.not_nonempty_iff_eq_empty.mp h])
  obtain ⟨a, ha⟩ := hne
  have hfar (R : ℝ) : ∃ b ∈ F, R < dist b a := by
    by_contra h
    push Not at h
    apply hF
    exact (Metric.isBounded_iff_subset_closedBall a).mpr ⟨R, h⟩
  have hbound (r : ℝ) (hr : 0 < r) :
      mu F ≤ ENNReal.ofReal r ^ 2 * (NNReal.pi : ℝ≥0∞) * 2 := by
    obtain ⟨b, hb, hab⟩ := hfar (2 / r)
    exact mu_le_two_balls ⟨a, ha⟩ ⟨b, hb⟩ r hr
      (by simpa [dist_eq_norm, norm_sub_rev] using hab.le)
  have ht : Tendsto (fun n : ℕ => ENNReal.ofReal (1 / ((n : ℝ) + 1)))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  apply le_antisymm _ bot_le
  have ht' := ENNReal.Tendsto.mul_const (b := (NNReal.pi : ℝ≥0∞))
    (ENNReal.Tendsto.pow (n := 2) ht) (Or.inr ENNReal.coe_ne_top)
  have ht'' := ENNReal.Tendsto.mul_const (b := 2) ht' (Or.inr (by norm_num))
  apply ge_of_tendsto' (by simpa using ht'')
  intro n
  exact hbound _ (by positivity)

theorem secondQuestion_of_compact
    (h : ∀ K : Set ℂ, IsCompact K → K.Infinite →
      1 ≤ transfiniteDiameter K → mu K = 0) : SecondQuestion := by
  intro F hF hFi hd
  by_cases hb : Bornology.IsBounded F
  · exact h F (Metric.isCompact_iff_isClosed_bounded.mpr ⟨hF, hb⟩) hFi hd
  · exact mu_eq_zero_of_not_isBounded hb

end Erdos1040

namespace Erdos1040
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

theorem exists_sequence_ae_tendsto_integral
    {A Z : Type*} [MeasurableSpace A] [MeasurableSpace Z]
    (ρ : Measure A) [IsProbabilityMeasure ρ] (m : Measure Z) [SFinite m]
    (k : Z → A → ℝ) (hk : Measurable (Function.uncurry k))
    (hki : ∀ z, Integrable (k z) ρ) :
    ∃ a : ℕ → A, ∀ᵐ z ∂m,
      Tendsto (fun n : ℕ => (∑ i ∈ range n, k z (a i)) / n)
        atTop (𝓝 (∫ x, k z x ∂ρ)) := by
  obtain ⟨Ω, mΩ, P, X, hXm, hXlaw, hXi, hP⟩ := exists_iid ℕ ρ
  let : MeasurableSpace Ω := mΩ
  let : IsProbabilityMeasure P := hP
  have hkm (z : Z) : Measurable (k z) := hk.comp (measurable_const.prodMk measurable_id)
  have hid (i : ℕ) : IdentDistrib (X i) id P ρ :=
    ⟨(hXm i).aemeasurable, measurable_id.aemeasurable, by
      simpa only [Measure.map_id] using (hXlaw i).map_eq⟩
  have hfixed (z : Z) : ∀ᵐ ω ∂P,
      Tendsto (fun n : ℕ => (∑ i ∈ range n, k z (X i ω)) / n)
        atTop (𝓝 (∫ x, k z x ∂ρ)) := by
    have hdist (i : ℕ) := (hid i).comp (hkm z)
    have hint : Integrable (fun ω => k z (X 0 ω)) P :=
      (hdist 0).integrable_iff.mpr (hki z)
    have hind : Pairwise (fun i j => IndepFun (fun ω => k z (X i ω)) (fun ω => k z (X j ω)) P) := by
      intro i j hij
      exact (hXi.indepFun hij).comp (hkm z) (hkm z)
    have heq : ∫ ω, k z (X 0 ω) ∂P = ∫ x, k z x ∂ρ :=
      (hdist 0).integral_eq
    simpa only [heq] using strong_law_ae_real (fun i ω => k z (X i ω)) hint hind
      (fun i => (hdist i).trans (hdist 0).symm)
  have hmean : Measurable (fun z => ∫ x, k z x ∂ρ) :=
    hk.stronglyMeasurable.integral_prod_right.measurable
  have hm : MeasurableSet {p : Z × Ω |
      Tendsto (fun n : ℕ => (∑ i ∈ range n, k p.1 (X i p.2)) / n)
        atTop (𝓝 (∫ x, k p.1 x ∂ρ))} := by
    apply measurableSet_tendsto_fun _ (hmean.comp measurable_fst)
    intro n
    apply Measurable.div_const
    apply Finset.measurable_fun_sum
    intro i hi
    exact hk.comp (measurable_fst.prodMk ((hXm i).comp measurable_snd))
  have hswap : ∀ᵐ ω ∂P, ∀ᵐ z ∂m,
      Tendsto (fun n : ℕ => (∑ i ∈ range n, k z (X i ω)) / n)
        atTop (𝓝 (∫ x, k z x ∂ρ)) :=
    (Measure.ae_ae_comm hm).mp (ae_of_all _ hfixed)
  obtain ⟨ω, hω⟩ := hswap.exists
  exact ⟨fun i => X i ω, hω⟩

end Erdos1040

namespace Erdos1040
open MeasureTheory Filter Finset
open scoped ENNReal Topology

theorem le_measure_of_ae_eventually_avoid
    {X : Type*} [MeasurableSpace X] (m : Measure X)
    (S : ℕ → Set X) (Z B : Set X) (c : ℝ≥0∞)
    (hS : ∀ n, MeasurableSet (S n)) (hZ : MeasurableSet Z) (hB : MeasurableSet B)
    (hBfin : m B ≠ ∞) (hSB : ∀ n, S n ⊆ B) (hc : ∀ n, c ≤ m (S n))
    (havoid : ∀ᵐ x ∂m, x ∉ Z → ∀ᶠ n in atTop, x ∉ S n) : c ≤ m Z := by
  have ht : Tendsto (fun n => m (S n \ Z)) atTop (𝓝 0) := by
    have h := tendsto_measure_of_ae_tendsto_indicator (μ := m) atTop
      MeasurableSet.empty (fun n => (hS n).diff hZ) hB hBfin
      (Eventually.of_forall (fun n => Set.Subset.trans Set.sdiff_subset (hSB n))) ?_
    · simpa only [measure_empty] using h
    filter_upwards [havoid] with x hx
    by_cases hz : x ∈ Z
    · exact Eventually.of_forall (fun n => by simp [hz])
    · filter_upwards [hx hz] with n hn
      simp [hn]
  apply ge_of_tendsto' (by simpa only [add_zero] using ht.const_add (m Z))
  intro n
  calc
    c ≤ m (S n) := hc n
    _ ≤ m (Z ∪ (S n \ Z)) := measure_mono (by intro x hx; by_cases hz : x ∈ Z <;> simp_all)
    _ ≤ m Z + m (S n \ Z) := measure_union_le _ _

lemma continuous_rootProduct {F : Set ℂ} {n : ℕ} (a : Fin (n + 1) → F) :
    Continuous (rootProduct a) := by
  unfold rootProduct
  fun_prop

lemma measurableSet_lemniscate {F : Set ℂ} {n : ℕ} (a : Fin (n + 1) → F) :
    MeasurableSet (lemniscate a) :=
  (isOpen_lt (continuous_rootProduct a).norm continuous_const).measurableSet

lemma lemniscate_subset_closedBall {F : Set ℂ} {n : ℕ}
    (a : Fin (n + 1) → F) (R : ℝ) (hR : ∀ w ∈ F, ‖w‖ ≤ R) :
    lemniscate a ⊆ Metric.closedBall 0 (R + 2) := by
  intro z hz
  by_contra h
  have hzR : R + 2 < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using h
  have hf (i : Fin (n + 1)) : 1 ≤ ‖z - (a i : ℂ)‖ := by
    have := norm_sub_norm_le z (a i : ℂ)
    have := hR (a i) (a i).property
    linarith
  have hn : 1 ≤ ‖rootProduct a z‖ := by
    simp only [rootProduct, norm_prod]
    have hall (s : Finset (Fin (n + 1))) : 1 ≤ ∏ i ∈ s, ‖z - (a i : ℂ)‖ := by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s hi ih =>
        rw [Finset.prod_insert hi]
        calc
          (1 : ℝ) = 1 * 1 := by norm_num
          _ ≤ ‖z - (a i : ℂ)‖ * ∏ j ∈ s, ‖z - (a j : ℂ)‖ :=
            mul_le_mul (hf i) ih zero_le_one (norm_nonneg _)
    exact hall univ
  exact (not_lt_of_ge hn) hz

lemma log_norm_rootProduct {F : Set ℂ} {n : ℕ}
    (a : Fin (n + 1) → F) (z : ℂ) (hz : ∀ i, z ≠ (a i : ℂ)) :
    Real.log ‖rootProduct a z‖ = ∑ i, Real.log ‖z - (a i : ℂ)‖ := by
  simp only [rootProduct, norm_prod]
  exact Real.log_prod (fun i _ => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz i)))

theorem mu_le_nonpos_of_ae_log_average
    {K : Set ℂ} (a : ℕ → K)
    (P : ℂ → ℝ) (hP : Measurable P)
    (havg : ∀ᵐ z ∂volume,
      Tendsto (fun n : ℕ => (∑ i ∈ range n, Real.log ‖z - (a i : ℂ)‖) / n)
        atTop (𝓝 (P z)))
    (R : ℝ) (hR : ∀ w ∈ K, ‖w‖ ≤ R) :
    mu K ≤ volume {z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧ P z ≤ 0} := by
  let roots (n : ℕ) : Fin (n + 1) → K := fun i => a i
  let B : Set ℂ := Metric.closedBall 0 (R + 2)
  let Z : Set ℂ := {z | z ∈ B ∧ P z ≤ 0}
  have hroot : ∀ᵐ z ∂volume, ∀ i, z ≠ (a i : ℂ) := by
    have hz : volume (Set.range (fun i => (a i : ℂ))) = 0 :=
      (Set.countable_range _).measure_zero volume
    filter_upwards [show ∀ᵐ z ∂volume, z ∉ Set.range (fun i => (a i : ℂ)) from
      (measure_eq_zero_iff_ae_notMem).mp hz] with z hz i heq
    exact hz ⟨i, heq.symm⟩
  apply le_measure_of_ae_eventually_avoid volume (fun n => lemniscate (roots n)) Z B (mu K)
    (fun n => measurableSet_lemniscate _) (measurableSet_closedBall.inter (measurableSet_le hP measurable_const))
    measurableSet_closedBall (isCompact_closedBall _ _).measure_ne_top
    (fun n => lemniscate_subset_closedBall _ R hR) (fun n => mu_le_area _) ?_
  filter_upwards [havg, hroot] with z hz hr hzZ
  by_cases hzB : z ∈ B
  · have hp : 0 < P z := by simpa [Z, hzB] using hzZ
    have havg' := hz.comp (tendsto_add_atTop_nat 1)
    have hevent := havg'.eventually (eventually_gt_nhds hp)
    filter_upwards [hevent] with n hn
    have hsum : 0 < ∑ i ∈ range (n + 1), Real.log ‖z - (a i : ℂ)‖ :=
      (div_pos_iff_of_pos_right (show (0 : ℝ) < (n + 1 : ℕ) by positivity)).mp hn
    have hlog : 0 < Real.log ‖rootProduct (roots n) z‖ := by
      rw [log_norm_rootProduct _ z (fun i => hr i)]
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => Real.log ‖z - (a i : ℂ)‖)]
      exact hsum
    have hnorm : 1 < ‖rootProduct (roots n) z‖ := (Real.log_pos_iff (norm_nonneg _)).mp hlog
    exact not_lt_of_ge hnorm.le
  · exact Eventually.of_forall (fun n hzL => hzB (lemniscate_subset_closedBall _ R hR hzL))

theorem mu_le_nonpos_logPotential
    {K : Set ℂ}
    (ρ : Measure K) [IsProbabilityMeasure ρ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) ρ)
    (R : ℝ) (hR : ∀ w ∈ K, ‖w‖ ≤ R) :
    mu K ≤ volume {z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
      (∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂ρ) ≤ 0} := by
  have hk : Measurable (fun p : ℂ × K => Real.log ‖p.1 - (p.2 : ℂ)‖) := by fun_prop
  obtain ⟨a, ha⟩ := exists_sequence_ae_tendsto_integral ρ volume
    (fun z a => Real.log ‖z - (a : ℂ)‖) hk hint
  exact mu_le_nonpos_of_ae_log_average a _
    hk.stronglyMeasurable.integral_prod_right.measurable ha R hR

end Erdos1040

namespace Erdos1040
open MeasureTheory
open scoped ENNReal Pointwise

noncomputable def scaledRoots {K : Set ℂ} {n : ℕ} (a : Fin (n + 1) → K) (c : ℝ) :
    Fin (n + 1) → (c • K : Set ℂ) :=
  fun i => ⟨c • (a i : ℂ), Set.smul_mem_smul_set (a i).property⟩

end Erdos1040

namespace Erdos1040
open MeasureTheory Filter
open scoped ENNReal Topology

theorem exists_small_nonpos_perturbation
    {X : Type*} [MeasurableSpace X] (m : Measure X)
    (D E : Set X) (hD : MeasurableSet D) (hE : MeasurableSet E)
    (hDfin : m D ≠ ∞) (P Q : X → ℝ) (hP : Measurable P) (hQ : Measurable Q)
    (hPnonneg : ∀ x ∈ D, 0 ≤ P x) (hEpos : ∀ x ∈ E, 0 < Q x)
    (ε : ℝ≥0∞) (hε : m ({x | x ∈ D ∧ P x ≤ 0} \ E) < ε) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧
      m {x | x ∈ D ∧ P x + t * Q x ≤ 0} < ε := by
  let Z : Set X := {x | x ∈ D ∧ P x ≤ 0} \ E
  let t (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  let S (n : ℕ) : Set X := {x | x ∈ D ∧ P x + t n * Q x ≤ 0}
  have htpos (n : ℕ) : 0 < t n := by dsimp [t]; positivity
  have htone (n : ℕ) : t n ≤ 1 := by
    dsimp [t]
    exact (div_le_one (by positivity)).mpr (by have := (Nat.cast_nonneg n : (0 : ℝ) ≤ n); linarith)
  have hS (n : ℕ) : MeasurableSet (S n) :=
    hD.inter (measurableSet_le (hP.add (hQ.const_mul _)) measurable_const)
  have hZ : MeasurableSet Z := (hD.inter (measurableSet_le hP measurable_const)).diff hE
  have havoid : ∀ᵐ x ∂m, x ∉ Z → ∀ᶠ n in atTop, x ∉ S n := by
    apply ae_of_all
    intro x hx
    by_cases hxD : x ∈ D
    · by_cases hp : 0 < P x
      · have ht : Tendsto t atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
        have hv : Tendsto (fun n => P x + t n * Q x) atTop (𝓝 (P x)) := by
          simpa using (ht.mul_const (Q x)).const_add (P x)
        filter_upwards [hv.eventually (eventually_gt_nhds hp)] with n hn
        exact fun h => (not_le_of_gt hn) h.2
      · have hxE : x ∈ E := by
          by_contra hn
          exact hx ⟨⟨hxD, le_of_not_gt hp⟩, hn⟩
        apply Eventually.of_forall
        intro n hn
        have hpositive := mul_pos (htpos n) (hEpos x hxE)
        have hnonneg := hPnonneg x hxD
        exact (not_le_of_gt (by linarith : 0 < P x + t n * Q x)) hn.2
    · exact Eventually.of_forall (fun n hn => hxD hn.1)
  have hex : ∃ n, m (S n) < ε := by
    by_contra hn
    push Not at hn
    have hle := le_measure_of_ae_eventually_avoid m S Z D ε hS hZ hD hDfin
      (fun n x hx => hx.1) hn havoid
    exact (not_le_of_gt hε) hle
  obtain ⟨n, hn⟩ := hex
  exact ⟨t n, htpos n, htone n, hn⟩

end Erdos1040

namespace Erdos1040
open MeasureTheory
open scoped ENNReal

noncomputable def perturbMeasure {A : Type*} [MeasurableSpace A]
    (μ : Measure A) (f : A → ℝ) (t : ℝ) : Measure A :=
  μ.withDensity (fun a => ENNReal.ofReal (1 + t * f a))

theorem isProbabilityMeasure_perturbMeasure
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (f : A → ℝ) (hf : Integrable f μ) (hmean : ∫ a, f a ∂μ = 0)
    (t : ℝ) (hpos : ∀ a, 0 ≤ 1 + t * f a) :
    IsProbabilityMeasure (perturbMeasure μ f t) := by
  constructor
  unfold perturbMeasure
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hi : Integrable (fun a => 1 + t * f a) μ :=
    (integrable_const 1).add (hf.const_mul t)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hpos)]
  rw [integral_add (integrable_const 1) (hf.const_mul t), integral_const_mul, hmean]
  simp

theorem integral_perturbMeasure
    {A : Type*} [MeasurableSpace A] (μ : Measure A)
    (f k : A → ℝ) (hf : Measurable f) (hk : Integrable k μ)
    (hfk : Integrable (fun a => f a * k a) μ)
    (t : ℝ) (hpos : ∀ a, 0 ≤ 1 + t * f a) :
    ∫ a, k a ∂perturbMeasure μ f t =
      (∫ a, k a ∂μ) + t * ∫ a, f a * k a ∂μ := by
  unfold perturbMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  simp only [ENNReal.toReal_ofReal (hpos _), smul_eq_mul]
  have heq : (fun a => (1 + t * f a) * k a) = (fun a => k a + t * (f a * k a)) := by
    funext a
    ring
  rw [heq, integral_add hk (hfk.const_mul t), integral_const_mul]

end Erdos1040

namespace Erdos1040
open MeasureTheory
open scoped ENNReal

def SmallNonpositivePotentials (K : Set ℂ) : Prop :=
  ∀ ε : ℝ≥0∞, 0 < ε → ∃ ρ : Measure K, IsProbabilityMeasure ρ ∧
    (∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) ρ) ∧
    ∃ R : ℝ, (∀ w ∈ K, ‖w‖ ≤ R) ∧
      volume {z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
        (∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂ρ) ≤ 0} < ε

theorem mu_eq_zero_of_smallNonpositivePotentials {K : Set ℂ}
    (h : SmallNonpositivePotentials K) : mu K = 0 := by
  by_contra hn
  obtain ⟨ρ, hρ, hint, R, hR, harea⟩ := h (mu K) (bot_lt_iff_ne_bot.mpr hn)
  let : IsProbabilityMeasure ρ := hρ
  exact (not_lt_of_ge (mu_le_nonpos_logPotential ρ hint R hR)) harea

end Erdos1040

namespace Erdos1040
open MeasureTheory
open scoped ENNReal MeasureTheory

noncomputable def logPotential {K : Set ℂ} (μ : Measure K) (z : ℂ) : ℝ :=
  ∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂μ

noncomputable def weightedLogPotential {K : Set ℂ} (μ : Measure K)
    (f : K → ℝ) (z : ℂ) : ℝ :=
  ∫ a : K, f a * Real.log ‖z - (a : ℂ)‖ ∂μ

theorem volume_segment_eq_zero (x y : ℂ) :
    volume (segment ℝ x y) = 0 := by
  have htwo : (μHE[2] : Measure ℂ) (segment ℝ x y) = 0 := by
    rcases Measure.euclideanHausdorffMeasure_zero_or_top
      (show 1 < 2 by norm_num) (segment ℝ x y) with h | h
    · exact h
    · have hfinite : (μHE[1] : Measure ℂ) (segment ℝ x y) ≠ ∞ := by
        rw [Measure.euclideanHausdorffMeasure_def, Measure.smul_apply]
        simp only [ENNReal.smul_def]
        norm_num only [Nat.cast_one]
        rw [hausdorffMeasure_segment]
        exact ENNReal.mul_ne_top ENNReal.coe_ne_top (edist_ne_top x y)
      exact (hfinite h).elim
  have heq : (μHE[2] : Measure ℂ) = volume := by
    simpa only [Complex.finrank_real_complex] using
      (InnerProductSpace.euclideanHausdorffMeasure_eq_volume (V := ℂ))
  rw [← heq]
  exact htwo

theorem exists_isCompact_avoiding_null (Z Γ : Set ℂ)
    (hZ : MeasurableSet Z) (hΓ : MeasurableSet Γ) (hΓzero : volume Γ = 0)
    (hZfin : volume Z ≠ ∞) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ E : Set ℂ, E ⊆ Z \ Γ ∧ IsCompact E ∧ volume (Z \ E) < ε := by
  have hA : MeasurableSet (Z \ Γ) := hZ.diff hΓ
  have hAfin : volume (Z \ Γ) ≠ ∞ :=
    ne_top_of_le_ne_top hZfin (measure_mono Set.sdiff_subset)
  obtain ⟨E, hEA, hEcompact, hAE⟩ :=
    hA.exists_isCompact_sdiff_lt hAfin hε.ne'
  refine ⟨E, hEA, hEcompact, ?_⟩
  calc
    volume (Z \ E) ≤ volume (((Z \ Γ) \ E) ∪ Γ) := by
      apply measure_mono
      intro z hz
      by_cases hzΓ : z ∈ Γ
      · exact Or.inr hzΓ
      · exact Or.inl ⟨⟨hz.1, hzΓ⟩, hz.2⟩
    _ ≤ volume ((Z \ Γ) \ E) + volume Γ := measure_union_le _ _
    _ = volume ((Z \ Γ) \ E) := by rw [hΓzero, add_zero]
    _ < ε := hAE

theorem smallNonpositivePotentials_of_positivePerturbations
    {K : Set ℂ} (μ : Measure K) [IsProbabilityMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (R : ℝ) (hR : ∀ w ∈ K, ‖w‖ ≤ R)
    (hPnonneg : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 2),
      0 ≤ logPotential μ z)
    (hperturb : ∀ ε : ℝ≥0∞, 0 < ε → ∃ E : Set ℂ, ∃ f : K → ℝ,
      MeasurableSet E ∧
      volume ({z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
        logPotential μ z ≤ 0} \ E) < ε ∧
      Measurable f ∧ Integrable f μ ∧ (∫ a, f a ∂μ = 0) ∧
      (∀ a, -1 ≤ f a) ∧
      (∀ z : ℂ, Integrable
        (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ) ∧
      (∀ z ∈ E, 0 < weightedLogPotential μ f z)) :
    SmallNonpositivePotentials K := by
  intro ε hε
  obtain ⟨E, f, hE, hsmall, hfmeas, hfint, hfmean, hflower, hfkernel, hEpos⟩ :=
    hperturb ε hε
  have hkernel : Measurable
      (fun p : ℂ × K => Real.log ‖p.1 - (p.2 : ℂ)‖) := by
    fun_prop
  have hP : Measurable (logPotential μ) :=
    hkernel.stronglyMeasurable.integral_prod_right.measurable
  have hweightedKernel : Measurable
      (fun p : ℂ × K => f p.2 * Real.log ‖p.1 - (p.2 : ℂ)‖) := by
    fun_prop
  have hQ : Measurable (weightedLogPotential μ f) :=
    hweightedKernel.stronglyMeasurable.integral_prod_right.measurable
  obtain ⟨t, ht, ht_one, ht_area⟩ := exists_small_nonpos_perturbation
    volume (Metric.closedBall (0 : ℂ) (R + 2)) E measurableSet_closedBall hE
    (isCompact_closedBall _ _).measure_ne_top (logPotential μ)
    (weightedLogPotential μ f) hP hQ hPnonneg hEpos ε hsmall
  have ht0 : 0 ≤ t := ht.le
  have hdensity (a : K) : 0 ≤ 1 + t * f a := by
    have hmul : -t ≤ t * f a := by
      have := mul_le_mul_of_nonneg_left (hflower a) ht0
      linarith
    linarith
  let ρ : Measure K := perturbMeasure μ f t
  have hρ : IsProbabilityMeasure ρ := by
    dsimp [ρ]
    exact isProbabilityMeasure_perturbMeasure μ f hfint hfmean t hdensity
  refine ⟨ρ, hρ, ?_, R, hR, ?_⟩
  · intro z
    dsimp [ρ, perturbMeasure]
    rw [integrable_withDensity_iff (by fun_prop)
      (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
    simp only [ENNReal.toReal_ofReal (hdensity _)]
    have heq :
        (fun a : K => Real.log ‖z - (a : ℂ)‖ * (1 + t * f a)) =
          (fun a : K => Real.log ‖z - (a : ℂ)‖ +
            t * (f a * Real.log ‖z - (a : ℂ)‖)) := by
      funext a
      ring
    rw [heq]
    exact (hint z).add ((hfkernel z).const_mul t)
  · have hpotential :
        (fun z : ℂ => ∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂ρ) =
          (fun z => logPotential μ z + t * weightedLogPotential μ f z) := by
      funext z
      dsimp [ρ, logPotential, weightedLogPotential]
      exact integral_perturbMeasure μ f
        (fun a : K => Real.log ‖z - (a : ℂ)‖) hfmeas
        (hint z) (hfkernel z) t hdensity
    have hset :
        {z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
          (∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂ρ) ≤ 0} =
        {z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
          logPotential μ z + t * weightedLogPotential μ f z ≤ 0} := by
      ext z
      simp only [Set.mem_ofPred_eq]
      rw [congrFun hpotential z]
    rw [hset]
    exact ht_area

theorem smallNonpositivePotentials_of_compact_positive_directions
    {K : Set ℂ} (μ : Measure K) [IsProbabilityMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (R : ℝ) (hR : ∀ w ∈ K, ‖w‖ ≤ R)
    (hPnonneg : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 2),
      0 ≤ logPotential μ z)
    (Γ : Set ℂ) (hΓ : MeasurableSet Γ) (hΓzero : volume Γ = 0)
    (hdirection : ∀ E : Set ℂ, IsCompact E →
      E ⊆ ({z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
        logPotential μ z ≤ 0} \ Γ) →
      ∃ f : K → ℝ, Measurable f ∧ Integrable f μ ∧
        (∫ a, f a ∂μ = 0) ∧ (∀ a, -1 ≤ f a) ∧
        (∀ z : ℂ, Integrable
          (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ) ∧
        (∀ z ∈ E, 0 < weightedLogPotential μ f z)) :
    SmallNonpositivePotentials K := by
  apply smallNonpositivePotentials_of_positivePerturbations μ hint R hR hPnonneg
  intro ε hε
  have hkernel : Measurable
      (fun p : ℂ × K => Real.log ‖p.1 - (p.2 : ℂ)‖) := by
    fun_prop
  have hP : Measurable (logPotential μ) :=
    hkernel.stronglyMeasurable.integral_prod_right.measurable
  let Z : Set ℂ := {z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
    logPotential μ z ≤ 0}
  have hZ : MeasurableSet Z :=
    measurableSet_closedBall.inter (measurableSet_le hP measurable_const)
  have hZfin : volume Z ≠ ∞ :=
    ne_top_of_le_ne_top (isCompact_closedBall (0 : ℂ) (R + 2)).measure_ne_top
      (measure_mono fun _ hz => hz.1)
  obtain ⟨E, hEsub, hEcompact, hEsmall⟩ :=
    exists_isCompact_avoiding_null Z Γ hZ hΓ hΓzero hZfin ε hε
  obtain ⟨f, hfmeas, hfint, hfmean, hflower, hfkernel, hEpos⟩ :=
    hdirection E hEcompact (by simpa only [Z] using hEsub)
  exact ⟨E, f, hEcompact.measurableSet, by simpa only [Z] using hEsmall,
    hfmeas, hfint, hfmean, hflower, hfkernel, hEpos⟩

theorem smallNonpositivePotentials_of_segment_positive_directions
    {K : Set ℂ} (μ : Measure K) [IsProbabilityMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (R : ℝ) (hR : ∀ w ∈ K, ‖w‖ ≤ R)
    (hPnonneg : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 2),
      0 ≤ logPotential μ z)
    (x y : ℂ)
    (hdirection : ∀ E : Set ℂ, IsCompact E →
      E ⊆ ({z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
        logPotential μ z ≤ 0} \ segment ℝ x y) →
      ∃ f : K → ℝ, Measurable f ∧ Integrable f μ ∧
        (∫ a, f a ∂μ = 0) ∧ (∀ a, -1 ≤ f a) ∧
        (∀ z : ℂ, Integrable
          (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ) ∧
        (∀ z ∈ E, 0 < weightedLogPotential μ f z)) :
    SmallNonpositivePotentials K := by
  have hsegment : IsCompact (segment ℝ x y) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image (by fun_prop)
  exact smallNonpositivePotentials_of_compact_positive_directions μ hint R hR hPnonneg
    (segment ℝ x y) hsegment.measurableSet
    (volume_segment_eq_zero x y) hdirection

theorem smallNonpositivePotentials_of_bounded_segment_positive_directions
    {K : Set ℂ} (μ : Measure K) [IsProbabilityMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (R : ℝ) (hR : ∀ w ∈ K, ‖w‖ ≤ R)
    (hPnonneg : ∀ z ∈ Metric.closedBall (0 : ℂ) (R + 2),
      0 ≤ logPotential μ z)
    (x y : ℂ)
    (hdirection : ∀ E : Set ℂ, IsCompact E →
      E ⊆ ({z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
        logPotential μ z ≤ 0} \ segment ℝ x y) →
      ∃ f : K → ℝ, ∃ C : ℝ, 0 ≤ C ∧ Measurable f ∧ Integrable f μ ∧
        (∫ a, f a ∂μ = 0) ∧ (∀ a, |f a| ≤ C) ∧
        (∀ z : ℂ, Integrable
          (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ) ∧
        (∀ z ∈ E, 0 < weightedLogPotential μ f z)) :
    SmallNonpositivePotentials K := by
  apply smallNonpositivePotentials_of_segment_positive_directions μ hint R hR hPnonneg x y
  intro E hEcompact hEsub
  obtain ⟨f, C, hC, hfmeas, hfint, hfmean, hfbound, hfkernel, hEpos⟩ :=
    hdirection E hEcompact hEsub
  let s : ℝ := 1 / (C + 1)
  let g : K → ℝ := fun a => s * f a
  have hCp : 0 < C + 1 := by linarith
  have hspos : 0 < s := by simp only [s]; positivity
  have hsC : s * C ≤ 1 := by
    dsimp [s]
    calc
      1 / (C + 1) * C = C / (C + 1) := by ring
      _ ≤ 1 := (div_le_one hCp).mpr (by linarith)
  have hglower (a : K) : -1 ≤ g a := by
    have hflo : -C ≤ f a := (abs_le.mp (hfbound a)).1
    have hmul := mul_le_mul_of_nonneg_left hflo hspos.le
    dsimp [g] at hmul ⊢
    nlinarith
  have hgkernel (z : ℂ) : Integrable
      (fun a : K => g a * Real.log ‖z - (a : ℂ)‖) μ := by
    have heq :
        (fun a : K => g a * Real.log ‖z - (a : ℂ)‖) =
          (fun a : K => s * (f a * Real.log ‖z - (a : ℂ)‖)) := by
      funext a
      dsimp [g]
      ring
    rw [heq]
    exact (hfkernel z).const_mul s
  have hgpos : ∀ z ∈ E, 0 < weightedLogPotential μ g z := by
    intro z hz
    have heq :
        (fun a : K => g a * Real.log ‖z - (a : ℂ)‖) =
          (fun a : K => s * (f a * Real.log ‖z - (a : ℂ)‖)) := by
      funext a
      dsimp [g]
      ring
    unfold weightedLogPotential
    rw [heq, integral_const_mul]
    exact mul_pos hspos (hEpos z hz)
  refine ⟨g, hfmeas.const_mul s, hfint.const_mul s, ?_, hglower, hgkernel, hgpos⟩
  dsimp [g]
  rw [integral_const_mul, hfmean, mul_zero]

def CandidatePotentialCore (K : Set ℂ) : Prop :=
  ∃ μ : Measure K, IsProbabilityMeasure μ ∧
    (∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ) ∧
    ∃ R : ℝ, (∀ w ∈ K, ‖w‖ ≤ R) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (R + 2), 0 ≤ logPotential μ z) ∧
      ∃ x y : ℂ, ∀ E : Set ℂ, IsCompact E →
        E ⊆ ({z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
          logPotential μ z ≤ 0} \ segment ℝ x y) →
        ∃ f : K → ℝ, ∃ C : ℝ, 0 ≤ C ∧ Measurable f ∧ Integrable f μ ∧
          (∫ a, f a ∂μ = 0) ∧ (∀ a, |f a| ≤ C) ∧
          (∀ z : ℂ, Integrable
            (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ) ∧
          (∀ z ∈ E, 0 < weightedLogPotential μ f z)

theorem smallNonpositivePotentials_of_candidatePotentialCore {K : Set ℂ}
    (h : CandidatePotentialCore K) : SmallNonpositivePotentials K := by
  obtain ⟨μ, hμ, hint, R, hR, hPnonneg, x, y, hdirection⟩ := h
  let _ : IsProbabilityMeasure μ := hμ
  exact smallNonpositivePotentials_of_bounded_segment_positive_directions
    μ hint R hR hPnonneg x y hdirection

end Erdos1040

namespace Erdos1040
open MeasureTheory

theorem ae_eq_integral_of_bounded_meanZero_orthogonal
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (g : A → ℝ) (hg : Integrable g μ)
    (horth : ∀ f : A → ℝ, Measurable f →
      (∃ C : ℝ, ∀ a, |f a| ≤ C) → (∫ a, f a ∂μ = 0) →
      ∫ a, f a * g a ∂μ = 0) :
    g =ᵐ[μ] (fun _ => ∫ a, g a ∂μ) := by
  let q : A → ℝ := fun a => g a - ∫ x, g x ∂μ
  have hqint : Integrable q μ := hg.sub (integrable_const _)
  have hqzero : q =ᵐ[μ] 0 := by
    apply hqint.ae_eq_zero_of_forall_setIntegral_eq_zero
    intro S hS _hSfinite
    let f : A → ℝ := fun a => S.indicator (fun _ => (1 : ℝ)) a - μ.real S
    have hi : Integrable (S.indicator (fun _ => (1 : ℝ))) μ :=
      (integrable_const 1).indicator hS
    have hfmeas : Measurable f := (measurable_const.indicator hS).sub measurable_const
    have hfbound : ∃ C : ℝ, ∀ a, |f a| ≤ C := by
      refine ⟨1 + |μ.real S|, ?_⟩
      intro a
      by_cases ha : a ∈ S
      · simp only [f, Set.indicator_of_mem ha]
        rw [abs_le]
        constructor
        · have := le_abs_self (μ.real S)
          linarith
        · have := neg_le_abs (μ.real S)
          linarith
      · simp only [f, Set.indicator_of_notMem ha, zero_sub, abs_neg]
        linarith [abs_nonneg (μ.real S)]
    have hfmean : ∫ a, f a ∂μ = 0 := by
      have hione : ∫ a, S.indicator (fun _ => (1 : ℝ)) a ∂μ = μ.real S := by
        rw [integral_indicator hS, setIntegral_const]
        simp
      rw [integral_sub hi (integrable_const _), hione, integral_const]
      simp
    have hfgzero := horth f hfmeas hfbound hfmean
    have heq : (fun a => f a * g a) =
        (fun a => S.indicator g a - μ.real S * g a) := by
      funext a
      by_cases ha : a ∈ S
      · simp [f, ha]
        ring
      · simp [f, ha]
    rw [heq, integral_sub (hg.indicator hS) (hg.const_mul _),
      integral_indicator hS, integral_const_mul] at hfgzero
    unfold q
    rw [integral_sub hg.integrableOn (integrable_const _).integrableOn,
      setIntegral_const]
    simp only [smul_eq_mul]
    linarith
  filter_upwards [hqzero] with a ha
  exact sub_eq_zero.mp ha

theorem ae_eq_zero_of_bounded_meanZero_orthogonal
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsProbabilityMeasure μ]
    (g : A → ℝ) (hg : Integrable g μ) (hgmean : ∫ a, g a ∂μ = 0)
    (horth : ∀ f : A → ℝ, Measurable f →
      (∃ C : ℝ, ∀ a, |f a| ≤ C) → (∫ a, f a ∂μ = 0) →
      ∫ a, f a * g a ∂μ = 0) :
    g =ᵐ[μ] 0 := by
  have h := ae_eq_integral_of_bounded_meanZero_orthogonal μ g hg horth
  filter_upwards [h] with a ha
  change g a = (0 : ℝ)
  simpa only [hgmean] using ha

theorem integral_weightedLogPotential_eq
    {K E : Set ℂ} (μ : Measure K) (σ : Measure E)
    [SFinite μ] [SFinite σ] (f : K → ℝ)
    (hprod : Integrable
      (fun p : E × K => f p.2 * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ)) :
    ∫ z : E, weightedLogPotential μ f (z : ℂ) ∂σ =
      ∫ a : K, f a * logPotential σ (a : ℂ) ∂μ := by
  unfold weightedLogPotential logPotential
  rw [integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards with a
  rw [integral_const_mul]
  congr 2
  funext z
  rw [norm_sub_rev]

theorem integral_logPotential_comm
    {K E : Set ℂ} (μ : Measure K) (σ : Measure E)
    [SFinite μ] [SFinite σ]
    (hprod : Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ)) :
    ∫ z : E, logPotential μ (z : ℂ) ∂σ =
      ∫ a : K, logPotential σ (a : ℂ) ∂μ := by
  unfold logPotential
  rw [integral_integral_swap hprod]
  apply integral_congr_ae
  filter_upwards with a
  congr 1
  funext z
  rw [norm_sub_rev]

theorem integral_logPotential_eq_zero_of_ae
    {K E : Set ℂ} (μ : Measure K) (σ : Measure E)
    [SFinite μ] [SFinite σ]
    (hprod : Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ))
    (hzero : (fun z : E => logPotential μ (z : ℂ)) =ᵐ[σ] 0) :
    ∫ a : K, logPotential σ (a : ℂ) ∂μ = 0 := by
  rw [← integral_logPotential_comm μ σ hprod]
  calc
    _ = ∫ z : E, (0 : E → ℝ) z ∂σ := integral_congr_ae hzero
    _ = 0 := by simp

theorem ae_logPotential_eq_zero_of_weighted_orthogonality
    {K E : Set ℂ} (μ : Measure K) (σ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (hg : Integrable (fun a : K => logPotential σ (a : ℂ)) μ)
    (hgmean : ∫ a : K, logPotential σ (a : ℂ) ∂μ = 0)
    (hprod : ∀ f : K → ℝ, Measurable f →
      (∃ C : ℝ, ∀ a, |f a| ≤ C) →
      Integrable
        (fun p : E × K => f p.2 * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
        (σ.prod μ))
    (hpair : ∀ f : K → ℝ, Measurable f →
      (∃ C : ℝ, ∀ a, |f a| ≤ C) → (∫ a, f a ∂μ = 0) →
      ∫ z : E, weightedLogPotential μ f (z : ℂ) ∂σ = 0) :
    (fun a : K => logPotential σ (a : ℂ)) =ᵐ[μ] 0 := by
  apply ae_eq_zero_of_bounded_meanZero_orthogonal μ
    (fun a : K => logPotential σ (a : ℂ)) hg hgmean
  intro f hfmeas hfbound hfmean
  rw [← integral_weightedLogPotential_eq μ σ f (hprod f hfmeas hfbound)]
  exact hpair f hfmeas hfbound hfmean

end Erdos1040

namespace Erdos1040
open MeasureTheory Filter Topology
open scoped ENNReal

noncomputable def truncatedLogKernel (M : ℝ) (z a : ℂ) : ℝ :=
  Real.log (max ‖z - a‖ (Real.exp (-M)))

theorem continuous_truncatedLogKernel (M : ℝ) :
    Continuous (fun p : ℂ × ℂ => truncatedLogKernel M p.1 p.2) := by
  unfold truncatedLogKernel
  apply Continuous.log
  · fun_prop
  · intro p
    exact (lt_of_lt_of_le (Real.exp_pos (-M)) (le_max_right _ _)).ne'

theorem continuous_truncatedLogKernel_left (M : ℝ) (a : ℂ) :
    Continuous (fun z : ℂ => truncatedLogKernel M z a) := by
  exact (continuous_truncatedLogKernel M).comp (continuous_id.prodMk continuous_const)

theorem continuous_truncatedLogKernel_uncurry {K : Set ℂ} (M : ℝ) :
    Continuous (Function.uncurry (fun z : ℂ => fun a : K =>
      truncatedLogKernel M z (a : ℂ))) := by
  exact (continuous_truncatedLogKernel M).comp
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))

noncomputable def truncatedLogPotential {K : Set ℂ} (μ : Measure K)
    (M : ℝ) (z : ℂ) : ℝ :=
  ∫ a : K, truncatedLogKernel M z (a : ℂ) ∂μ

noncomputable def truncatedWeightedLogPotential {K : Set ℂ} (μ : Measure K)
    (f : K → ℝ) (M : ℝ) (z : ℂ) : ℝ :=
  ∫ a : K, f a * truncatedLogKernel M z (a : ℂ) ∂μ

theorem ae_subtype_coe_ne {K : Set ℂ} (μ : Measure K)
    [NullSingletonClass μ] (z : ℂ) : ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z := by
  rw [ae_iff]
  have hs : ({a : K | (a : ℂ) = z} : Set K).Subsingleton := by
    intro a ha b hb
    exact Subtype.ext (ha.trans hb.symm)
  simpa only [not_ne_iff] using hs.measure_zero μ

theorem continuous_truncatedLogPotential {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (M : ℝ) :
    Continuous (truncatedLogPotential μ M) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have h := continuous_parametric_integral_of_continuous
    (μ := μ) (f := fun z : ℂ => fun a : K => truncatedLogKernel M z (a : ℂ))
    (continuous_truncatedLogKernel_uncurry M) (isCompact_univ : IsCompact (Set.univ : Set K))
  change Continuous (fun z : ℂ => ∫ a : K, truncatedLogKernel M z (a : ℂ) ∂μ)
  simpa only [Measure.restrict_univ] using h

theorem integrable_truncatedWeightedLogKernel
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K)
    (f : K → ℝ) (hf : Integrable f μ) (M : ℝ) (z : ℂ) :
    Integrable (fun a : K => f a * truncatedLogKernel M z (a : ℂ)) μ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun a : K => truncatedLogKernel M z (a : ℂ)) :=
    (continuous_truncatedLogKernel M).comp
      (continuous_const.prodMk continuous_subtype_val)
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set K)).exists_bound_of_continuousOn
    hcont.continuousOn
  exact hf.mul_bdd hcont.aestronglyMeasurable <| ae_of_all μ fun a => hC a (Set.mem_univ a)

theorem continuousOn_truncatedWeightedLogPotential
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsFiniteMeasure μ] (f : K → ℝ) (hf : Integrable f μ)
    (M : ℝ) : ContinuousOn (truncatedWeightedLogPotential μ f M) E := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨C, hC⟩ := (hE.prod (isCompact_univ : IsCompact (Set.univ : Set K))).exists_bound_of_continuousOn
    (continuous_truncatedLogKernel_uncurry (K := K) M).continuousOn
  let B : ℝ := max C 0
  unfold truncatedWeightedLogPotential
  apply continuousOn_of_dominated (bound := fun a : K => B * ‖f a‖)
  · intro z _hz
    exact hf.aestronglyMeasurable.mul <|
      ((continuous_truncatedLogKernel M).comp
        (continuous_const.prodMk continuous_subtype_val)).aestronglyMeasurable
  · intro z hz
    filter_upwards with a
    rw [Real.norm_eq_abs, abs_mul]
    calc
      |f a| * |truncatedLogKernel M z (a : ℂ)| ≤ |f a| * B := by
        gcongr
        exact (hC (z, a) ⟨hz, Set.mem_univ a⟩).trans (le_max_left _ _)
      _ = B * ‖f a‖ := by rw [Real.norm_eq_abs, mul_comm]
  · exact hf.norm.const_mul B
  · filter_upwards with a
    exact (continuous_const.mul (continuous_truncatedLogKernel_left M (a : ℂ))).continuousOn

theorem abs_truncatedWeightedLogPotential_sub_le
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (f : K → ℝ) (hf : Integrable f μ) (C : ℝ)
    (hfbound : ∀ a, |f a| ≤ C)
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hfkernel : ∀ z : ℂ,
      Integrable (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ z : ℂ, ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z)
    (M : ℝ) (z : ℂ) :
    |truncatedWeightedLogPotential μ f M z - weightedLogPotential μ f z| ≤
      C * (truncatedLogPotential μ M z - logPotential μ z) := by
  have htrunc := integrable_truncatedWeightedLogKernel hK μ f hf M z
  have hbaseTrunc : Integrable (fun a : K => truncatedLogKernel M z (a : ℂ)) μ := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel M).comp
        (continuous_const.prodMk continuous_subtype_val)).continuousOn.integrableOn_compact
          isCompact_univ
  unfold truncatedWeightedLogPotential weightedLogPotential truncatedLogPotential logPotential
  rw [← integral_sub htrunc (hfkernel z)]
  calc
    |∫ a : K, f a * truncatedLogKernel M z (a : ℂ) -
        f a * Real.log ‖z - (a : ℂ)‖ ∂μ| ≤
        ∫ a : K, |f a * truncatedLogKernel M z (a : ℂ) -
          f a * Real.log ‖z - (a : ℂ)‖| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm
          (fun a : K => f a * truncatedLogKernel M z (a : ℂ) -
            f a * Real.log ‖z - (a : ℂ)‖) (μ := μ))
    _ ≤ ∫ a : K, C * (truncatedLogKernel M z (a : ℂ) -
        Real.log ‖z - (a : ℂ)‖) ∂μ := by
      apply integral_mono_ae
      · exact (htrunc.sub (hfkernel z)).norm
      · exact (hbaseTrunc.sub (hint z)).const_mul C
      · filter_upwards [hdiag z] with a ha
        have hnorm : 0 < ‖z - (a : ℂ)‖ :=
          norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm ha))
        have hdiff : 0 ≤ truncatedLogKernel M z (a : ℂ) -
            Real.log ‖z - (a : ℂ)‖ := sub_nonneg.mpr <| by
          unfold truncatedLogKernel
          exact Real.log_le_log hnorm (le_max_left _ _)
        rw [← mul_sub, abs_mul, abs_of_nonneg hdiff]
        exact mul_le_mul_of_nonneg_right (hfbound a) hdiff
    _ = C * ((∫ a : K, truncatedLogKernel M z (a : ℂ) ∂μ) -
        ∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂μ) := by
      rw [integral_const_mul, integral_sub hbaseTrunc (hint z)]

theorem antitone_truncatedLogKernel_nat (z a : ℂ) :
    Antitone (fun n : ℕ => truncatedLogKernel (n : ℝ) z a) := by
  intro n m hnm
  unfold truncatedLogKernel
  apply Real.log_le_log
  · exact lt_of_lt_of_le (Real.exp_pos (-(m : ℝ))) (le_max_right _ _)
  · apply max_le_max_left
    exact Real.exp_le_exp.mpr (neg_le_neg (by exact_mod_cast hnm))

theorem tendsto_truncatedLogKernel_nat {z a : ℂ} (hza : z ≠ a) :
    Tendsto (fun n : ℕ => truncatedLogKernel (n : ℝ) z a) atTop
      (nhds (Real.log ‖z - a‖)) := by
  have hnorm : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hexp : Tendsto (fun n : ℕ => Real.exp (-(n : ℝ))) atTop (nhds 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hevent : ∀ᶠ n : ℕ in atTop, Real.exp (-(n : ℝ)) ≤ ‖z - a‖ :=
    (hexp.eventually (eventually_lt_nhds hnorm)).mono fun _ hn => hn.le
  have heq : (fun n : ℕ => truncatedLogKernel (n : ℝ) z a) =ᶠ[atTop]
      (fun _ => Real.log ‖z - a‖) := by
    filter_upwards [hevent] with n hn
    simp only [truncatedLogKernel, max_eq_left hn]
  exact tendsto_const_nhds.congr' heq.symm

theorem tendsto_truncatedLogPotential_nat {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ z : ℂ, ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z) (z : ℂ) :
    Tendsto (fun n : ℕ => truncatedLogPotential μ (n : ℝ) z) atTop
      (nhds (logPotential μ z)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  unfold truncatedLogPotential logPotential
  apply integral_tendsto_of_tendsto_of_antitone
  · intro n
    exact integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel_uncurry (K := K) (n : ℝ)).comp
        (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_univ
  · exact hint z
  · filter_upwards with a
    exact antitone_truncatedLogKernel_nat z (a : ℂ)
  · filter_upwards [hdiag z] with a ha
    exact tendsto_truncatedLogKernel_nat (Ne.symm ha)

theorem tendsto_truncatedLogPotential_nat_of_integrable
    {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (z : ℂ)
    (hint : Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z) :
    Tendsto (fun n : ℕ => truncatedLogPotential μ (n : ℝ) z) atTop
      (nhds (logPotential μ z)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  unfold truncatedLogPotential logPotential
  apply integral_tendsto_of_tendsto_of_antitone
  · intro n
    exact integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel_uncurry (K := K) (n : ℝ)).comp
        (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
          isCompact_univ
  · exact hint
  · filter_upwards with a
    exact antitone_truncatedLogKernel_nat z (a : ℂ)
  · filter_upwards [hdiag] with a ha
    exact tendsto_truncatedLogKernel_nat (Ne.symm ha)

theorem antitone_truncatedLogPotential_nat {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (z : ℂ) :
    Antitone (fun n : ℕ => truncatedLogPotential μ (n : ℝ) z) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  intro n m hnm
  unfold truncatedLogPotential
  apply integral_mono
  · exact integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel_uncurry (K := K) (m : ℝ)).comp
        (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_univ
  · exact integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel_uncurry (K := K) (n : ℝ)).comp
        (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact isCompact_univ
  · intro a
    exact antitone_truncatedLogKernel_nat z (a : ℂ) hnm

theorem tendstoUniformlyOn_truncatedLogPotential_zero
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsFiniteMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ z : ℂ, ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z)
    (hzero : ∀ z ∈ E, logPotential μ z = 0) :
    TendstoUniformlyOn
      (fun n : ℕ => truncatedLogPotential μ (n : ℝ)) (fun _ => 0) atTop E := by
  apply Antitone.tendstoUniformlyOn_of_forall_tendsto hE
  · intro n
    exact (continuous_truncatedLogPotential hK μ (n : ℝ)).continuousOn
  · intro z _hz
    exact antitone_truncatedLogPotential_nat hK μ z
  · fun_prop
  · intro z hz
    simpa only [hzero z hz] using tendsto_truncatedLogPotential_nat hK μ hint hdiag z

theorem tendstoUniformlyOn_truncatedWeightedLogPotential
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsFiniteMeasure μ]
    (f : K → ℝ) (hf : Integrable f μ) (C : ℝ) (hC : 0 ≤ C)
    (hfbound : ∀ a, |f a| ≤ C)
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hfkernel : ∀ z : ℂ,
      Integrable (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ z : ℂ, ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z)
    (hzero : ∀ z ∈ E, logPotential μ z = 0) :
    TendstoUniformlyOn
      (fun n : ℕ => truncatedWeightedLogPotential μ f (n : ℝ))
      (weightedLogPotential μ f) atTop E := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hCp : 0 < C + 1 := by linarith
  have hδ : 0 < ε / (C + 1) := div_pos hε hCp
  have hD := Metric.tendstoUniformlyOn_iff.mp
    (tendstoUniformlyOn_truncatedLogPotential_zero hK hE μ hint hdiag hzero)
    (ε / (C + 1)) hδ
  have hfrac : C * (ε / (C + 1)) < ε := by
    calc
      C * (ε / (C + 1)) = (C * ε) / (C + 1) := by ring
      _ < ε := by rw [div_lt_iff₀ hCp]; nlinarith
  filter_upwards [hD] with n hn
  intro z hz
  have hsmall : |truncatedLogPotential μ (n : ℝ) z| < ε / (C + 1) := by
    simpa only [Real.dist_eq, zero_sub, abs_neg] using hn z hz
  have herr := abs_truncatedWeightedLogPotential_sub_le hK μ f hf C hfbound hint
    hfkernel hdiag (n : ℝ) z
  rw [hzero z hz, sub_zero] at herr
  rw [Real.dist_eq, abs_sub_comm]
  calc
    |truncatedWeightedLogPotential μ f (n : ℝ) z - weightedLogPotential μ f z| ≤
        C * truncatedLogPotential μ (n : ℝ) z := herr
    _ ≤ C * |truncatedLogPotential μ (n : ℝ) z| :=
      mul_le_mul_of_nonneg_left (le_abs_self _) hC
    _ ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hsmall.le hC
    _ < ε := hfrac

theorem continuousOn_weightedLogPotential_of_zero
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsFiniteMeasure μ]
    (f : K → ℝ) (hf : Integrable f μ) (C : ℝ) (hC : 0 ≤ C)
    (hfbound : ∀ a, |f a| ≤ C)
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hfkernel : ∀ z : ℂ,
      Integrable (fun a : K => f a * Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ z : ℂ, ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z)
    (hzero : ∀ z ∈ E, logPotential μ z = 0) :
    ContinuousOn (weightedLogPotential μ f) E := by
  apply (tendstoUniformlyOn_truncatedWeightedLogPotential hK hE μ f hf C hC hfbound
    hint hfkernel hdiag hzero).continuousOn
  exact Frequently.of_forall fun n =>
    continuousOn_truncatedWeightedLogPotential hK hE μ f hf (n : ℝ)

end Erdos1040

namespace Erdos1040

open Set
open MeasureTheory CompactlySupported

def strictlyPositiveCone (X : Type*) [TopologicalSpace X] : Set C(X, ℝ) :=
  {f | ∀ x, 0 < f x}

theorem convex_strictlyPositiveCone (X : Type*) [TopologicalSpace X] :
    Convex ℝ (strictlyPositiveCone X) := by
  intro f hf g hg a b ha hb hab x
  simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
  by_cases ha0 : a = 0
  · subst a
    have hb1 : b = 1 := by linarith
    simpa only [zero_mul, zero_add, hb1, one_mul] using hg x
  · exact add_pos_of_pos_of_nonneg
      (mul_pos (lt_of_le_of_ne ha (Ne.symm ha0)) (hf x))
      (mul_nonneg hb (hg x).le)

theorem isOpen_strictlyPositiveCone (X : Type*) [TopologicalSpace X]
    [CompactSpace X] : IsOpen (strictlyPositiveCone X) := by
  rw [isOpen_iff_forall_mem_open]
  intro f hf
  obtain ⟨δ, hδ, hδle⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set X)).exists_forall_le'
      f.continuous.continuousOn (fun x _hx => hf x)
  refine ⟨Metric.ball f δ, ?_, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩
  intro g hg x
  have hdist : dist (g x) (f x) < δ :=
    lt_of_le_of_lt (ContinuousMap.dist_apply_le_dist (f := g) (g := f) x)
      (Metric.mem_ball.mp hg)
  rw [Real.dist_eq] at hdist
  have hsub : -δ < g x - f x := neg_lt_of_abs_lt hdist
  linarith [hδle x (Set.mem_univ x)]

theorem exists_positive_dual_annihilating_submodule
    (X : Type*) [TopologicalSpace X] [CompactSpace X]
    (S : Submodule ℝ C(X, ℝ))
    (hS : ∀ f ∈ S, ∃ x, f x ≤ 0) :
    ∃ L : StrongDual ℝ C(X, ℝ),
      L ≠ 0 ∧ 0 < L 1 ∧ (∀ f ∈ S, L f = 0) ∧
        ∀ f : C(X, ℝ), 0 ≤ f → 0 ≤ L f := by
  have hdisj : Disjoint (strictlyPositiveCone X) (S : Set C(X, ℝ)) := by
    rw [Set.disjoint_left]
    intro f hfpos hfS
    obtain ⟨x, hx⟩ := hS f hfS
    exact (not_lt_of_ge hx) (hfpos x)
  obtain ⟨F, u, hleft, hright⟩ := geometric_hahn_banach_open
    (convex_strictlyPositiveCone X) (isOpen_strictlyPositiveCone X)
    S.convex hdisj
  have hu : u ≤ 0 := by simpa using hright 0 S.zero_mem
  have hzero : ∀ f ∈ S, F f = 0 := by
    intro f hf
    by_contra hne
    let r : ℝ := (u - 1) / F f
    have hr := hright (r • f) (S.smul_mem r hf)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hr
    linarith
  let one : C(X, ℝ) := 1
  have honepos : one ∈ strictlyPositiveCone X := by
    intro x
    simp [one]
  have hFone : F one < 0 := (hleft one honepos).trans_le hu
  let L : StrongDual ℝ C(X, ℝ) := -F
  refine ⟨L, ?_, ?_, ?_, ?_⟩
  · intro hL
    have : L one = 0 := by rw [hL]; simp
    change -F one = 0 at this
    linarith
  · change 0 < -F (1 : C(X, ℝ))
    simpa only [one] using neg_pos.mpr hFone
  · intro f hf
    simp only [L, neg_apply, hzero f hf, neg_zero]
  · intro g hg
    change 0 ≤ -F g
    rw [neg_nonneg]
    by_contra hnot
    have hFg : 0 < F g := lt_of_not_ge hnot
    let ε : ℝ := F g / (-2 * F one)
    have hden : 0 < -2 * F one := mul_pos_of_neg_of_neg (by norm_num) hFone
    have hε : 0 < ε := div_pos hFg hden
    let p : C(X, ℝ) := g + ε • one
    have hp : p ∈ strictlyPositiveCone X := by
      intro x
      have hgx : 0 ≤ g x := hg x
      change 0 < g x + ε * 1
      linarith
    have hFp : F p < 0 := (hleft p hp).trans_le hu
    have heq : ε * F one = -(F g) / 2 := by
      have hne : F one ≠ 0 := ne_of_lt hFone
      dsimp [ε]
      field_simp [hne]
    simp only [p, map_add, map_smul, smul_eq_mul, one] at hFp
    rw [heq] at hFp
    linarith

theorem exists_probabilityMeasure_annihilating_submodule
    (X : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (S : Submodule ℝ C(X, ℝ))
    (hS : ∀ f ∈ S, ∃ x, f x ≤ 0) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ f ∈ S, ∫ x, f x ∂μ = 0 := by
  obtain ⟨L, _hLne, hLone, hLzero, hLpos⟩ :=
    exists_positive_dual_annihilating_submodule X S hS
  let c : ℝ := (L (1 : C(X, ℝ)))⁻¹
  have hc : 0 < c := inv_pos.mpr hLone
  let T : C_c(X, ℝ) →ₗ[ℝ] C(X, ℝ) :=
    { toFun := fun f => f.toContinuousMap
      map_add' := by
        intro f g
        ext x
        rfl
      map_smul' := by
        intro r f
        ext x
        rfl }
  let N : C(X, ℝ) →ₗ[ℝ] ℝ := (c • L).toLinearMap
  let Λ : C_c(X, ℝ) →ₚ[ℝ] ℝ := PositiveLinearMap.mk₀ (N.comp T) (by
    intro f hf
    have hTf : 0 ≤ T f := by
      intro x
      exact hf x
    change 0 ≤ c * L (T f)
    exact mul_nonneg hc.le (hLpos (T f) hTf))
  let μ : Measure X := RealRMK.rieszMeasure Λ
  have hone : ∫ _x : X, (1 : ℝ) ∂μ = 1 := by
    let o : C_c(X, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv (1 : C(X, ℝ))
    have hrepr := RealRMK.integral_rieszMeasure Λ o
    have hrepr' : (∫ _x : X, (1 : ℝ) ∂μ) = Λ o := by
      simpa [μ, o] using hrepr
    rw [hrepr']
    change c * L (1 : C(X, ℝ)) = 1
    dsimp [c]
    exact inv_mul_cancel₀ (ne_of_gt hLone)
  have hprob : IsProbabilityMeasure μ := by
    rw [isProbabilityMeasure_iff_real]
    simpa only [integral_const, smul_eq_mul, mul_one] using hone
  refine ⟨μ, hprob, ?_⟩
  intro f hf
  let o : C_c(X, ℝ) := CompactlySupportedContinuousMap.continuousMapEquiv f
  have hrepr := RealRMK.integral_rieszMeasure Λ o
  have hrepr' : (∫ x : X, f x ∂μ) = Λ o := by
    simpa [μ, o] using hrepr
  rw [hrepr']
  change c * L f = 0
  rw [hLzero f hf, mul_zero]

theorem exists_probabilityMeasure_annihilating_range
    (X V : Type*) [TopologicalSpace X] [T2Space X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    [AddCommGroup V] [Module ℝ V]
    (A : V →ₗ[ℝ] C(X, ℝ))
    (hA : ∀ v : V, ∃ x, A v x ≤ 0) :
    ∃ μ : Measure X, IsProbabilityMeasure μ ∧
      ∀ v : V, ∫ x, A v x ∂μ = 0 := by
  have hrange : ∀ f ∈ LinearMap.range A, ∃ x, f x ≤ 0 := by
    intro f hf
    obtain ⟨v, rfl⟩ := hf
    exact hA v
  obtain ⟨μ, hμ, hzero⟩ :=
    exists_probabilityMeasure_annihilating_submodule X (LinearMap.range A) hrange
  exact ⟨μ, hμ, fun v => hzero (A v) ⟨v, rfl⟩⟩

end Erdos1040

namespace Erdos1040

open MeasureTheory

def boundedMeasurableMeanZero {A : Type*} [MeasurableSpace A]
    (μ : Measure A) [IsFiniteMeasure μ] : Submodule ℝ (A → ℝ) where
  carrier := {f | Measurable f ∧ (∃ C : ℝ, ∀ a, |f a| ≤ C) ∧ ∫ a, f a ∂μ = 0}
  zero_mem' := by
    refine ⟨measurable_const, ⟨0, fun a => by simp⟩, ?_⟩
    simp
  add_mem' := by
    intro f g hf hg
    rcases hf with ⟨hfmeas, ⟨C, hC⟩, hfzero⟩
    rcases hg with ⟨hgmeas, ⟨D, hD⟩, hgzero⟩
    have hfint : Integrable f μ := Integrable.of_bound hfmeas.aestronglyMeasurable |C|
      (ae_of_all μ fun a => by simpa only [Real.norm_eq_abs] using (hC a).trans (le_abs_self C))
    have hgint : Integrable g μ := Integrable.of_bound hgmeas.aestronglyMeasurable |D|
      (ae_of_all μ fun a => by simpa only [Real.norm_eq_abs] using (hD a).trans (le_abs_self D))
    refine ⟨hfmeas.add hgmeas, ⟨|C| + |D|, ?_⟩, ?_⟩
    · intro a
      calc
        |(f + g) a| = |f a + g a| := rfl
        _ ≤ |f a| + |g a| := abs_add_le _ _
        _ ≤ |C| + |D| := add_le_add
          ((hC a).trans (le_abs_self C)) ((hD a).trans (le_abs_self D))
    · change (∫ a, f a + g a ∂μ) = 0
      rw [integral_add hfint hgint, hfzero, hgzero, add_zero]
  smul_mem' := by
    intro r f hf
    rcases hf with ⟨hfmeas, ⟨C, hC⟩, hfzero⟩
    refine ⟨measurable_const.mul hfmeas, ⟨|r| * |C|, ?_⟩, ?_⟩
    · intro a
      calc
        |(r • f) a| = |r| * |f a| := by simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
        _ ≤ |r| * |C| := mul_le_mul_of_nonneg_left
          ((hC a).trans (le_abs_self C)) (abs_nonneg r)
    · change (∫ a, r * f a ∂μ) = 0
      rw [integral_const_mul, hfzero, mul_zero]

theorem boundedMeasurableMeanZero.measurable
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (f : boundedMeasurableMeanZero μ) : Measurable (f : A → ℝ) :=
  f.property.1

theorem boundedMeasurableMeanZero.bounded
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (f : boundedMeasurableMeanZero μ) : ∃ C : ℝ, ∀ a, |(f : A → ℝ) a| ≤ C :=
  f.property.2.1

theorem boundedMeasurableMeanZero.integral_eq_zero
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (f : boundedMeasurableMeanZero μ) : ∫ a, (f : A → ℝ) a ∂μ = 0 :=
  f.property.2.2

theorem boundedMeasurableMeanZero.integrable
    {A : Type*} [MeasurableSpace A] (μ : Measure A) [IsFiniteMeasure μ]
    (f : boundedMeasurableMeanZero μ) : Integrable (f : A → ℝ) μ := by
  obtain ⟨C, hC⟩ := boundedMeasurableMeanZero.bounded μ f
  exact Integrable.of_bound (boundedMeasurableMeanZero.measurable μ f).aestronglyMeasurable |C|
    (ae_of_all μ fun a => by
      simpa only [Real.norm_eq_abs] using (hC a).trans (le_abs_self C))

theorem integrable_weightedLogKernel_of_boundedMeanZero
    {K : Set ℂ} (μ : Measure K) [IsFiniteMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (f : boundedMeasurableMeanZero μ) (z : ℂ) :
    Integrable (fun a : K => (f : K → ℝ) a * Real.log ‖z - (a : ℂ)‖) μ := by
  obtain ⟨C, hC⟩ := boundedMeasurableMeanZero.bounded μ f
  have h := (hint z).mul_bdd
    (boundedMeasurableMeanZero.measurable μ f).aestronglyMeasurable
    (ae_of_all μ fun a => by simpa only [Real.norm_eq_abs] using hC a)
  simpa only [mul_comm] using h

theorem max_logKernel_zero_eq_truncatedLogKernel_zero (z a : ℂ) :
    max (Real.log ‖z - a‖) 0 = truncatedLogKernel 0 z a := by
  unfold truncatedLogKernel
  simp only [neg_zero, Real.exp_zero]
  by_cases h : ‖z - a‖ ≤ 1
  · rw [max_eq_right (Real.log_nonpos (norm_nonneg _) h), max_eq_right h]
    exact Real.log_one.symm
  · have h' : 1 ≤ ‖z - a‖ := (le_of_lt (lt_of_not_ge h))
    rw [max_eq_left (Real.log_nonneg h'), max_eq_left h']

theorem exists_uniform_posLogKernel_bound {K E : Set ℂ}
    (hK : IsCompact K) (hE : IsCompact E) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ z : E, ∀ a : K,
      max (Real.log ‖(z : ℂ) - (a : ℂ)‖) 0 ≤ B := by
  let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun p : E × K =>
      truncatedLogKernel 0 (p.1 : ℂ) (p.2 : ℂ)) :=
    (continuous_truncatedLogKernel 0).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  obtain ⟨C, hC⟩ := (isCompact_univ : IsCompact (Set.univ : Set (E × K))).exists_bound_of_continuousOn
    hcont.continuousOn
  refine ⟨max C 0, le_max_right C 0, ?_⟩
  intro z a
  rw [max_logKernel_zero_eq_truncatedLogKernel_zero]
  calc
    truncatedLogKernel 0 (z : ℂ) (a : ℂ) ≤
        |truncatedLogKernel 0 (z : ℂ) (a : ℂ)| := le_abs_self _
    _ ≤ C := by
      simpa only [Real.norm_eq_abs] using hC (z, a) (Set.mem_univ (z, a))
    _ ≤ max C 0 := le_max_left C 0

theorem integrable_logKernel_prod_of_zeroPotential
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hzero : ∀ z ∈ E, logPotential μ z = 0) :
    Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ) := by
  obtain ⟨B, hB, hbound⟩ := exists_uniform_posLogKernel_bound hK hE
  let q : E × K → ℝ := fun p => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
  have hqmeas : Measurable q := by
    dsimp [q]
    fun_prop
  apply (integrable_prod_iff hqmeas.aestronglyMeasurable).2
  constructor
  · filter_upwards with z
    exact hint (z : ℂ)
  · apply Integrable.of_bound hqmeas.aestronglyMeasurable.norm.integral_prod_right'
      (2 * B)
    filter_upwards with z
    have hzint := hint (z : ℂ)
    have hposint : ∫ a : K, max (Real.log ‖(z : ℂ) - (a : ℂ)‖) 0 ∂μ ≤ B := by
      calc
        _ ≤ ∫ _a : K, B ∂μ := by
          apply integral_mono_ae
          · simpa only [Real.coe_toNNReal'] using hzint.real_toNNReal
          · exact integrable_const B
          · exact ae_of_all μ fun a => hbound z a
        _ = B := by simp
    have habs : ∫ a : K, |Real.log ‖(z : ℂ) - (a : ℂ)‖| ∂μ =
        2 * ∫ a : K, max (Real.log ‖(z : ℂ) - (a : ℂ)‖) 0 ∂μ := by
      rw [integral_abs_eq_two_mul_integral_posPart_sub_integral hzint]
      simp only [PosPart.posPart]
      rw [show (∫ a : K, Real.log ‖(z : ℂ) - (a : ℂ)‖ ∂μ) = 0 by
        exact hzero (z : ℂ) z.property, sub_zero]
    have hinner : ∫ a : K, ‖q (z, a)‖ ∂μ ≤ 2 * B := by
      dsimp [q]
      simp only [habs]
      exact mul_le_mul_of_nonneg_left hposint (by norm_num)
    have hinner_nonneg : 0 ≤ ∫ a : K, ‖q (z, a)‖ ∂μ :=
      integral_nonneg fun a => norm_nonneg _
    rw [Real.norm_eq_abs, abs_of_nonneg hinner_nonneg]
    exact hinner

noncomputable def weightedPotentialContinuousMap
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsFiniteMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ z : ℂ, ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z)
    (hzero : ∀ z ∈ E, logPotential μ z = 0)
    (f : boundedMeasurableMeanZero μ) : C(E, ℝ) where
  toFun z := weightedLogPotential μ (f : K → ℝ) (z : ℂ)
  continuous_toFun := by
    obtain ⟨C, hC⟩ := boundedMeasurableMeanZero.bounded μ f
    let B : ℝ := max C 0
    have hB : 0 ≤ B := le_max_right C 0
    have hfB : ∀ a, |(f : K → ℝ) a| ≤ B :=
      fun a => (hC a).trans (le_max_left C 0)
    exact (continuousOn_weightedLogPotential_of_zero hK hE μ (f : K → ℝ)
      (boundedMeasurableMeanZero.integrable μ f)
      B hB hfB hint (integrable_weightedLogKernel_of_boundedMeanZero μ hint f)
      hdiag hzero).domRestrict

noncomputable def weightedPotentialLinearMap
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsFiniteMeasure μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ z : ℂ, ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z)
    (hzero : ∀ z ∈ E, logPotential μ z = 0) :
    boundedMeasurableMeanZero μ →ₗ[ℝ] C(E, ℝ) where
  toFun := weightedPotentialContinuousMap hK hE μ hint hdiag hzero
  map_add' := by
    intro f g
    ext z
    change ∫ a : K, ((f : K → ℝ) a + (g : K → ℝ) a) *
        Real.log ‖(z : ℂ) - (a : ℂ)‖ ∂μ =
      (∫ a : K, (f : K → ℝ) a * Real.log ‖(z : ℂ) - (a : ℂ)‖ ∂μ) +
      ∫ a : K, (g : K → ℝ) a * Real.log ‖(z : ℂ) - (a : ℂ)‖ ∂μ
    rw [← integral_add
      (integrable_weightedLogKernel_of_boundedMeanZero μ hint f (z : ℂ))
      (integrable_weightedLogKernel_of_boundedMeanZero μ hint g (z : ℂ))]
    congr 1
    funext a
    ring
  map_smul' := by
    intro r f
    ext z
    change ∫ a : K, (r * (f : K → ℝ) a) * Real.log ‖(z : ℂ) - (a : ℂ)‖ ∂μ =
      r * ∫ a : K, (f : K → ℝ) a * Real.log ‖(z : ℂ) - (a : ℂ)‖ ∂μ
    rw [← integral_const_mul]
    congr 1
    funext a
    ring

theorem exists_probabilityMeasure_weighted_orthogonality
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hzero : ∀ z ∈ E, logPotential μ z = 0)
    (hno : ∀ f : boundedMeasurableMeanZero μ,
      ∃ z : E, weightedLogPotential μ (f : K → ℝ) (z : ℂ) ≤ 0) :
    ∃ σ : Measure E, IsProbabilityMeasure σ ∧
      ∀ f : K → ℝ, Measurable f →
        (∃ C : ℝ, ∀ a, |f a| ≤ C) → (∫ a, f a ∂μ = 0) →
        ∫ z : E, weightedLogPotential μ f (z : ℂ) ∂σ = 0 := by
  let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let A := weightedPotentialLinearMap hK hE μ hint (ae_subtype_coe_ne μ) hzero
  have hA : ∀ f : boundedMeasurableMeanZero μ, ∃ z : E, A f z ≤ 0 := by
    intro f
    obtain ⟨z, hz⟩ := hno f
    refine ⟨z, ?_⟩
    change weightedLogPotential μ (f : K → ℝ) (z : ℂ) ≤ 0
    exact hz
  obtain ⟨σ, hσ, horth⟩ :=
    exists_probabilityMeasure_annihilating_range E (boundedMeasurableMeanZero μ) A hA
  refine ⟨σ, hσ, ?_⟩
  intro f hfmeas hfbound hfmean
  let v : boundedMeasurableMeanZero μ := ⟨f, hfmeas, hfbound, hfmean⟩
  have hv := horth v
  change (∫ z : E, weightedLogPotential μ f (z : ℂ) ∂σ) = 0 at hv
  exact hv

theorem exists_probabilityMeasure_ae_logPotential_zero_of_no_positive_direction
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hzero : ∀ z ∈ E, logPotential μ z = 0)
    (hno : ∀ f : boundedMeasurableMeanZero μ,
      ∃ z : E, weightedLogPotential μ (f : K → ℝ) (z : ℂ) ≤ 0) :
    ∃ σ : Measure E, IsProbabilityMeasure σ ∧
      Integrable
        (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
        (σ.prod μ) ∧
      (fun a : K => logPotential σ (a : ℂ)) =ᵐ[μ] 0 := by
  obtain ⟨σ, hσ, hpair⟩ :=
    exists_probabilityMeasure_weighted_orthogonality hK hE μ hint hzero hno
  let _ : IsProbabilityMeasure σ := hσ
  have hbase := integrable_logKernel_prod_of_zeroPotential hK hE μ σ hint hzero
  have hprod : ∀ f : K → ℝ, Measurable f →
      (∃ C : ℝ, ∀ a, |f a| ≤ C) →
      Integrable
        (fun p : E × K => f p.2 * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
        (σ.prod μ) := by
    intro f hfmeas hfbound
    obtain ⟨C, hC⟩ := hfbound
    have hfprod : Measurable (fun p : E × K => f p.2) := by
      change Measurable (f ∘ Prod.snd)
      exact hfmeas.comp measurable_snd
    have h := hbase.mul_bdd hfprod.aestronglyMeasurable
      (ae_of_all (σ.prod μ) fun p => by
        simpa only [Real.norm_eq_abs] using hC p.2)
    simpa only [mul_comm] using h
  have hg : Integrable (fun a : K => logPotential σ (a : ℂ)) μ := by
    have hright := hbase.integral_prod_right
    have heq : (fun a : K => logPotential σ (a : ℂ)) =
        (fun a : K => ∫ z : E,
          Real.log ‖(z : ℂ) - (a : ℂ)‖ ∂σ) := by
      funext a
      unfold logPotential
      apply integral_congr_ae
      filter_upwards with z
      rw [norm_sub_rev]
    rw [heq]
    exact hright
  have hgmean : ∫ a : K, logPotential σ (a : ℂ) ∂μ = 0 := by
    apply integral_logPotential_eq_zero_of_ae μ σ hbase
    exact ae_of_all σ fun z => hzero (z : ℂ) z.property
  have hae := ae_logPotential_eq_zero_of_weighted_orthogonality μ σ hg hgmean
    hprod hpair
  exact ⟨σ, hσ, hbase, hae⟩

theorem exists_positive_weightedPotential_of_no_annihilating_probability
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hint : ∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hzero : ∀ z ∈ E, logPotential μ z = 0)
    (hobstruct : ∀ σ : Measure E, IsProbabilityMeasure σ →
      Integrable
        (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
        (σ.prod μ) →
      ¬((fun a : K => logPotential σ (a : ℂ)) =ᵐ[μ] 0)) :
    ∃ f : boundedMeasurableMeanZero μ,
      ∀ z : E, 0 < weightedLogPotential μ (f : K → ℝ) (z : ℂ) := by
  by_contra hn
  push Not at hn
  obtain ⟨σ, hσ, hprod, hae⟩ :=
    exists_probabilityMeasure_ae_logPotential_zero_of_no_positive_direction
      hK hE μ hint hzero hn
  exact hobstruct σ hσ hprod hae

def CandidatePotentialObstructionCore (K : Set ℂ) : Prop :=
  ∃ μ : Measure K, IsProbabilityMeasure μ ∧
    (∀ a : K, μ {a} = 0) ∧
    (∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ) ∧
    ∃ R : ℝ, (∀ w ∈ K, ‖w‖ ≤ R) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (R + 2), 0 ≤ logPotential μ z) ∧
      ∃ x y : ℂ, ∀ E : Set ℂ, IsCompact E →
        E ⊆ ({z : ℂ | z ∈ Metric.closedBall 0 (R + 2) ∧
          logPotential μ z ≤ 0} \ segment ℝ x y) →
        ∀ σ : Measure E, IsProbabilityMeasure σ →
          Integrable
            (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
            (σ.prod μ) →
          ¬((fun a : K => logPotential σ (a : ℂ)) =ᵐ[μ] 0)

theorem candidatePotentialCore_of_obstructionCore {K : Set ℂ}
    (hK : IsCompact K) (h : CandidatePotentialObstructionCore K) : CandidatePotentialCore K := by
  obtain ⟨μ, hμ, hatom, hint, R, hR, hPnonneg, x, y, hobstruct⟩ := h
  let _ : IsProbabilityMeasure μ := hμ
  let _ : NullSingletonClass μ := ⟨hatom⟩
  refine ⟨μ, hμ, hint, R, hR, hPnonneg, x, y, ?_⟩
  intro E hE hEsub
  have hzero : ∀ z ∈ E, logPotential μ z = 0 := by
    intro z hz
    have hnonneg := hPnonneg z (hEsub hz).1.1
    have hnonpos := (hEsub hz).1.2
    exact le_antisymm hnonpos hnonneg
  obtain ⟨f, hfpos⟩ :=
    exists_positive_weightedPotential_of_no_annihilating_probability
      hK hE μ hint hzero
      (hobstruct E hE hEsub)
  obtain ⟨C, hC⟩ := boundedMeasurableMeanZero.bounded μ f
  let B : ℝ := max C 0
  have hB : 0 ≤ B := le_max_right C 0
  have hfB : ∀ a, |(f : K → ℝ) a| ≤ B :=
    fun a => (hC a).trans (le_max_left C 0)
  refine ⟨(f : K → ℝ), B, hB,
    boundedMeasurableMeanZero.measurable μ f,
    boundedMeasurableMeanZero.integrable μ f,
    boundedMeasurableMeanZero.integral_eq_zero μ f, hfB,
    integrable_weightedLogKernel_of_boundedMeanZero μ hint f, ?_⟩
  intro z hz
  exact hfpos ⟨z, hz⟩

theorem smallNonpositivePotentials_of_obstructionCore {K : Set ℂ}
    (hK : IsCompact K) (h : CandidatePotentialObstructionCore K) : SmallNonpositivePotentials K :=
  smallNonpositivePotentials_of_candidatePotentialCore
    (candidatePotentialCore_of_obstructionCore hK h)

end Erdos1040

namespace Erdos1040

open MeasureTheory
open Topology
open Filter

noncomputable def cauchyTransform {K : Set ℂ} (μ : Measure K) (z : ℂ) : ℂ :=
  ∫ a : K, (z - (a : ℂ))⁻¹ ∂μ

theorem norm_sub_coe_lower_bound {K : Set ℂ} (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) (z : ℂ) (a : K) :
    ‖z‖ - R ≤ ‖z - (a : ℂ)‖ := by
  have htri := norm_sub_norm_le z (a : ℂ)
  linarith [hR a a.property]

theorem sub_coe_ne_zero_of_norm_gt {K : Set ℂ} (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) (a : K) :
    z - (a : ℂ) ≠ 0 := by
  apply norm_pos_iff.mp
  exact lt_of_lt_of_le (sub_pos.mpr hz) (norm_sub_coe_lower_bound R hR z a)

theorem integrable_cauchyKernel {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    Integrable (fun a : K => (z - (a : ℂ))⁻¹) μ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun a : K => (z - (a : ℂ))⁻¹) :=
    (continuous_const.sub continuous_subtype_val).inv₀
      (sub_coe_ne_zero_of_norm_gt R hR hz)
  exact integrableOn_univ.mp
    (hcont.continuousOn.integrableOn_compact (isCompact_univ : IsCompact (Set.univ : Set K)))

theorem integrable_cauchyKernel_of_not_mem {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] {z : ℂ} (hz : z ∉ K) :
    Integrable (fun a : K => (z - (a : ℂ))⁻¹) μ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hne : ∀ a : K, z - (a : ℂ) ≠ 0 := by
    intro a hza
    apply hz
    have : z = (a : ℂ) := sub_eq_zero.mp hza
    simpa only [this] using a.property
  have hcont : Continuous (fun a : K => (z - (a : ℂ))⁻¹) :=
    (continuous_const.sub continuous_subtype_val).inv₀ hne
  exact integrableOn_univ.mp
    (hcont.continuousOn.integrableOn_compact (isCompact_univ : IsCompact (Set.univ : Set K)))

theorem integrable_coe_mul_cauchyKernel {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    Integrable (fun a : K => (a : ℂ) * (z - (a : ℂ))⁻¹) μ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun a : K => (a : ℂ) * (z - (a : ℂ))⁻¹) :=
    continuous_subtype_val.mul <|
      (continuous_const.sub continuous_subtype_val).inv₀
        (sub_coe_ne_zero_of_norm_gt R hR hz)
  exact integrableOn_univ.mp
    (hcont.continuousOn.integrableOn_compact (isCompact_univ : IsCompact (Set.univ : Set K)))

theorem mul_cauchyTransform_sub_one_eq {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    z * cauchyTransform μ z - 1 =
      ∫ a : K, (a : ℂ) * (z - (a : ℂ))⁻¹ ∂μ := by
  have hinv := integrable_cauchyKernel hK μ R hR hz
  have hmul := integrable_coe_mul_cauchyKernel hK μ R hR hz
  unfold cauchyTransform
  rw [← integral_const_mul]
  have heq : (fun a : K => z * (z - (a : ℂ))⁻¹) =
      (fun a : K => 1 + (a : ℂ) * (z - (a : ℂ))⁻¹) := by
    funext a
    have hne := sub_coe_ne_zero_of_norm_gt R hR hz a
    field_simp [hne]
    ring
  rw [heq, integral_add (integrable_const 1) hmul]
  simp

theorem norm_mul_cauchyTransform_sub_one_le {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    ‖z * cauchyTransform μ z - 1‖ ≤ R / (‖z‖ - R) := by
  have hnonempty : Nonempty K := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a₀⟩ := hnonempty
  have hR0 : 0 ≤ R := (norm_nonneg (a₀ : ℂ)).trans (hR a₀ a₀.property)
  have hden : 0 < ‖z‖ - R := sub_pos.mpr hz
  rw [mul_cauchyTransform_sub_one_eq hK μ R hR hz]
  calc
    ‖∫ a : K, (a : ℂ) * (z - (a : ℂ))⁻¹ ∂μ‖ ≤
        (R / (‖z‖ - R)) * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards with a
      rw [norm_mul, norm_inv, div_eq_mul_inv]
      apply mul_le_mul
      · exact hR a a.property
      · have hlower := norm_sub_coe_lower_bound R hR z a
        have hdiff : 0 < ‖z - (a : ℂ)‖ := hden.trans_le hlower
        exact (inv_le_inv₀ hdiff hden).mpr hlower
      · exact inv_nonneg.mpr (norm_nonneg _)
      · exact hR0
    _ = R / (‖z‖ - R) := by simp

theorem norm_cauchyTransform_le {K : Set ℂ} (_hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    ‖cauchyTransform μ z‖ ≤ (‖z‖ - R)⁻¹ := by
  have hden : 0 < ‖z‖ - R := sub_pos.mpr hz
  unfold cauchyTransform
  calc
    ‖∫ a : K, (z - (a : ℂ))⁻¹ ∂μ‖ ≤ (‖z‖ - R)⁻¹ * μ.real Set.univ := by
      apply norm_integral_le_of_norm_le_const
      filter_upwards with a
      rw [norm_inv]
      have hlower := norm_sub_coe_lower_bound R hR z a
      have hdiff : 0 < ‖z - (a : ℂ)‖ := hden.trans_le hlower
      exact (inv_le_inv₀ hdiff hden).mpr hlower
    _ = (‖z‖ - R)⁻¹ := by simp

theorem cauchyTransform_ne_zero_of_two_mul_lt_norm {K : Set ℂ}
    (hK : IsCompact K) (μ : Measure K) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ}
    (hz : 2 * R < ‖z‖) : cauchyTransform μ z ≠ 0 := by
  have hnonempty : Nonempty K := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a₀⟩ := hnonempty
  have hR0 : 0 ≤ R := (norm_nonneg (a₀ : ℂ)).trans (hR a₀ a₀.property)
  have hzR : R < ‖z‖ := by linarith
  have hden : 0 < ‖z‖ - R := sub_pos.mpr hzR
  have hfrac : R / (‖z‖ - R) < 1 := by
    rw [div_lt_one hden]
    linarith
  have hclose := (norm_mul_cauchyTransform_sub_one_le hK μ R hR hzR).trans_lt hfrac
  intro hzero
  rw [hzero, mul_zero, zero_sub, norm_neg, norm_one] at hclose
  exact lt_irrefl 1 hclose

theorem half_gap_le_norm_sub_coe_of_mem_ball {K : Set ℂ} (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z x : ℂ}
    (hx : x ∈ Metric.ball z ((‖z‖ - R) / 2)) (a : K) :
    (‖z‖ - R) / 2 ≤ ‖x - (a : ℂ)‖ := by
  have hza := norm_sub_coe_lower_bound R hR z a
  have hreverse := norm_sub_norm_le (z - (a : ℂ)) (x - (a : ℂ))
  have hdist : ‖z - x‖ < (‖z‖ - R) / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have heq : (z - (a : ℂ)) - (x - (a : ℂ)) = z - x := by ring
  rw [heq] at hreverse
  linarith

theorem hasDerivAt_cauchyTransform {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    HasDerivAt (cauchyTransform μ)
      (∫ a : K, -((z - (a : ℂ)) ^ 2)⁻¹ ∂μ) z := by
  let d : ℝ := (‖z‖ - R) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let F : ℂ → K → ℂ := fun x a => (x - (a : ℂ))⁻¹
  let F' : ℂ → K → ℂ := fun x a => -((x - (a : ℂ)) ^ 2)⁻¹
  have hFmeas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) μ := by
    filter_upwards [Metric.ball_mem_nhds z hd] with x hx
    have hne : ∀ a : K, x - (a : ℂ) ≠ 0 := by
      intro a
      apply norm_pos_iff.mp
      exact hd.trans_le (half_gap_le_norm_sub_coe_of_mem_ball R hR hx a)
    exact ((continuous_const.sub continuous_subtype_val).inv₀ hne).aestronglyMeasurable
  have hFint : Integrable (F z) μ := by
    simpa only [F] using integrable_cauchyKernel hK μ R hR hz
  have hF'meas : AEStronglyMeasurable (F' z) μ := by
    have hne : ∀ a : K, z - (a : ℂ) ≠ 0 :=
      sub_coe_ne_zero_of_norm_gt R hR hz
    exact (((continuous_const.sub continuous_subtype_val).pow 2).inv₀
      (fun a => pow_ne_zero 2 (hne a))).neg.aestronglyMeasurable
  have hbound : ∀ᵐ a : K ∂μ, ∀ x ∈ Metric.ball z d, ‖F' x a‖ ≤ d⁻¹ ^ 2 := by
    filter_upwards with a x hx
    have hlower : d ≤ ‖x - (a : ℂ)‖ := by
      exact half_gap_le_norm_sub_coe_of_mem_ball R hR hx a
    have hnormpos : 0 < ‖x - (a : ℂ)‖ := hd.trans_le hlower
    have hinv : ‖x - (a : ℂ)‖⁻¹ ≤ d⁻¹ :=
      (inv_le_inv₀ hnormpos hd).mpr hlower
    dsimp [F']
    simpa only [norm_neg, norm_inv, norm_pow, inv_pow] using
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2)
  have hboundInt : Integrable (fun _a : K => d⁻¹ ^ 2) μ := integrable_const _
  have hdiff : ∀ᵐ a : K ∂μ, ∀ x ∈ Metric.ball z d,
      HasDerivAt (F · a) (F' x a) x := by
    filter_upwards with a x hx
    have hne : x - (a : ℂ) ≠ 0 := by
      apply norm_pos_iff.mp
      exact hd.trans_le (half_gap_le_norm_sub_coe_of_mem_ball R hR hx a)
    dsimp [F, F']
    simpa only [Function.comp_def, id_eq, mul_one, inv_pow] using
      (hasDerivAt_inv hne).comp x
        (hasDerivAt_id x |>.sub_const (a : ℂ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (x₀ := z) (s := Metric.ball z d)
    (Metric.ball_mem_nhds z hd) hFmeas hFint hF'meas hbound hboundInt hdiff
  change HasDerivAt (fun n => ∫ a : K, (n - (a : ℂ))⁻¹ ∂μ)
    (∫ a : K, -((z - (a : ℂ)) ^ 2)⁻¹ ∂μ) z
  exact h.2

theorem exists_uniform_distance_lower_bound {K : Set ℂ} (hK : IsCompact K)
    {z : ℂ} (hz : z ∉ K) :
    ∃ d : ℝ, 0 < d ∧ ∀ x ∈ Metric.ball z (d / 2), ∀ a : K,
      d / 2 ≤ ‖x - (a : ℂ)‖ := by
  have hcompl : Kᶜ ∈ 𝓝 z := hK.isClosed.isOpen_compl.mem_nhds hz
  obtain ⟨d, hd, hball⟩ := Metric.mem_nhds_iff.mp hcompl
  refine ⟨d, hd, ?_⟩
  intro x hx a
  have haNot : (a : ℂ) ∉ Metric.ball z d := by
    intro ha
    exact (hball ha) a.property
  have hza : d ≤ ‖z - (a : ℂ)‖ := by
    have : d ≤ dist (a : ℂ) z := not_lt.mp (by
      simpa only [Metric.mem_ball] using haNot)
    simpa only [dist_eq_norm, norm_sub_rev] using this
  have hzx : ‖z - x‖ < d / 2 := by
    simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
  have hreverse := norm_sub_norm_le (z - (a : ℂ)) (x - (a : ℂ))
  have heq : (z - (a : ℂ)) - (x - (a : ℂ)) = z - x := by ring
  rw [heq] at hreverse
  linarith

theorem hasDerivAt_cauchyTransform_of_not_mem {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] {z : ℂ} (hz : z ∉ K) :
    HasDerivAt (cauchyTransform μ)
      (∫ a : K, -((z - (a : ℂ)) ^ 2)⁻¹ ∂μ) z := by
  obtain ⟨d, hd, hlower⟩ := exists_uniform_distance_lower_bound hK hz
  let e : ℝ := d / 2
  have he : 0 < e := by dsimp [e]; linarith
  let F : ℂ → K → ℂ := fun x a => (x - (a : ℂ))⁻¹
  let F' : ℂ → K → ℂ := fun x a => -((x - (a : ℂ)) ^ 2)⁻¹
  have hFmeas : ∀ᶠ x in 𝓝 z, AEStronglyMeasurable (F x) μ := by
    filter_upwards [Metric.ball_mem_nhds z he] with x hx
    have hne : ∀ a : K, x - (a : ℂ) ≠ 0 := by
      intro a
      apply norm_pos_iff.mp
      exact he.trans_le (hlower x (by simpa only [e] using hx) a)
    exact ((continuous_const.sub continuous_subtype_val).inv₀ hne).aestronglyMeasurable
  have hFint : Integrable (F z) μ := by
    simpa only [F] using integrable_cauchyKernel_of_not_mem hK μ hz
  have hF'meas : AEStronglyMeasurable (F' z) μ := by
    have hne : ∀ a : K, z - (a : ℂ) ≠ 0 := by
      intro a hza
      apply hz
      have : z = (a : ℂ) := sub_eq_zero.mp hza
      simpa only [this] using a.property
    exact (((continuous_const.sub continuous_subtype_val).pow 2).inv₀
      (fun a => pow_ne_zero 2 (hne a))).neg.aestronglyMeasurable
  have hbound : ∀ᵐ a : K ∂μ, ∀ x ∈ Metric.ball z e, ‖F' x a‖ ≤ e⁻¹ ^ 2 := by
    filter_upwards with a x hx
    have hlower' : e ≤ ‖x - (a : ℂ)‖ :=
      hlower x (by simpa only [e] using hx) a
    have hnormpos : 0 < ‖x - (a : ℂ)‖ := he.trans_le hlower'
    have hinv : ‖x - (a : ℂ)‖⁻¹ ≤ e⁻¹ :=
      (inv_le_inv₀ hnormpos he).mpr hlower'
    dsimp [F']
    simpa only [norm_neg, norm_inv, norm_pow, inv_pow] using
      (pow_le_pow_left₀ (inv_nonneg.mpr (norm_nonneg _)) hinv 2)
  have hboundInt : Integrable (fun _a : K => e⁻¹ ^ 2) μ := integrable_const _
  have hdiff : ∀ᵐ a : K ∂μ, ∀ x ∈ Metric.ball z e,
      HasDerivAt (F · a) (F' x a) x := by
    filter_upwards with a x hx
    have hne : x - (a : ℂ) ≠ 0 := by
      apply norm_pos_iff.mp
      exact he.trans_le (hlower x (by simpa only [e] using hx) a)
    dsimp [F, F']
    simpa only [Function.comp_def, id_eq, mul_one, inv_pow] using
      (hasDerivAt_inv hne).comp x (hasDerivAt_id x |>.sub_const (a : ℂ))
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (x₀ := z) (s := Metric.ball z e)
    (Metric.ball_mem_nhds z he) hFmeas hFint hF'meas hbound hboundInt hdiff
  change HasDerivAt (fun n => ∫ a : K, (n - (a : ℂ))⁻¹ ∂μ)
    (∫ a : K, -((z - (a : ℂ)) ^ 2)⁻¹ ∂μ) z
  exact h.2

theorem differentiableOn_cauchyTransform_compl {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] :
    DifferentiableOn ℂ (cauchyTransform μ) Kᶜ := by
  intro z hz
  exact (hasDerivAt_cauchyTransform_of_not_mem hK μ hz).differentiableAt.differentiableWithinAt

theorem differentiableOn_cauchyTransform {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) :
    DifferentiableOn ℂ (cauchyTransform μ) {z : ℂ | R < ‖z‖} := by
  intro z hz
  exact (hasDerivAt_cauchyTransform hK μ R hR hz).differentiableAt.differentiableWithinAt

theorem tendsto_cauchyTransform_cocompact {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) :
    Tendsto (cauchyTransform μ) (cocompact ℂ) (𝓝 0) := by
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have hden : Tendsto (fun z : ℂ => ‖z‖ - R) (cocompact ℂ) atTop := by
    rw [tendsto_atTop]
    intro b
    filter_upwards [hnorm.eventually (eventually_ge_atTop (b + R))] with z hz
    linarith
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero]
  apply squeeze_zero' (Filter.Eventually.of_forall fun z => norm_nonneg (cauchyTransform μ z))
  · filter_upwards [hnorm.eventually (eventually_gt_atTop R)] with z hz
    exact norm_cauchyTransform_le hK μ R hR hz
  · have hone : Tendsto (fun _z : ℂ => (1 : ℝ)) (cocompact ℂ) (𝓝 1) :=
      tendsto_const_nhds
    simpa only [one_div] using hone.div_atTop hden

theorem isPreconnected_norm_gt (R : ℝ) (hR0 : 0 ≤ R) :
    IsPreconnected {z : ℂ | R < ‖z‖} := by
  let S : Set (ℝ × ℂ) := Set.Ioi R ×ˢ Metric.sphere (0 : ℂ) 1
  let f : ℝ × ℂ → ℂ := fun q => (q.1 : ℂ) * q.2
  have hdim : 1 < Module.rank ℝ ℂ := by
    rw [Complex.rank_real_complex]
    norm_num
  have hS : IsPreconnected S :=
    isPreconnected_Ioi.prod (isPreconnected_sphere hdim 0 1)
  have hf : Continuous f := by
    dsimp [f]
    fun_prop
  have himage : IsPreconnected (f '' S) := hS.image f hf.continuousOn
  have hset : f '' S = {z : ℂ | R < ‖z‖} := by
    ext z
    constructor
    · rintro ⟨q, ⟨hqR, hqSphere⟩, rfl⟩
      change R < q.1 at hqR
      have hq0 : 0 < q.1 := hR0.trans_lt hqR
      have hqu : ‖q.2‖ = 1 := by
        simpa only [Metric.mem_sphere, dist_zero_right] using hqSphere
      dsimp [f]
      calc
        R < q.1 := hqR
        _ = ‖(q.1 : ℂ) * q.2‖ := by
          simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le, hqu, mul_one]
    · intro hz
      have hz0 : z ≠ 0 := by
        apply norm_ne_zero_iff.mp
        exact ne_of_gt (hR0.trans_lt hz)
      let u : ℂ := (‖z‖ : ℂ)⁻¹ * z
      have hu : u ∈ Metric.sphere (0 : ℂ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right]
        simp only [u, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg z)]
        exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)
      refine ⟨(‖z‖, u), ⟨hz, hu⟩, ?_⟩
      dsimp [f, u]
      rw [← mul_assoc, mul_inv_cancel₀]
      · exact one_mul z
      · exact_mod_cast norm_ne_zero_iff.mpr hz0
  rwa [hset] at himage

theorem not_exists_entire_eq_cauchyTransform_exterior {K : Set ℂ}
    (hK : IsCompact K) (μ : Measure K) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : ∀ a ∈ K, ‖a‖ ≤ R) :
    ¬∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      Set.EqOn f (cauchyTransform μ) {z : ℂ | R < ‖z‖} := by
  rintro ⟨f, hf, heq⟩
  have hnorm : Tendsto (fun z : ℂ => ‖z‖) (cocompact ℂ) atTop :=
    tendsto_norm_cocompact_atTop
  have heqEventually : f =ᶠ[cocompact ℂ] cauchyTransform μ := by
    filter_upwards [hnorm.eventually (eventually_gt_atTop R)] with z hz
    exact heq hz
  have hfzero : Tendsto f (cocompact ℂ) (𝓝 0) :=
    (tendsto_cauchyTransform_cocompact hK μ R hR).congr'
      heqEventually.symm
  have hfconst : f = Function.const ℂ 0 :=
    hf.eq_const_of_tendsto_cocompact hfzero
  obtain ⟨z, hz⟩ := NormedField.exists_lt_norm ℂ (2 * R)
  have hzR : R < ‖z‖ := by
    have hnonempty : Nonempty K := nonempty_of_isProbabilityMeasure μ
    obtain ⟨a⟩ := hnonempty
    have hR0 : 0 ≤ R := (norm_nonneg (a : ℂ)).trans (hR a a.property)
    linarith
  have hczero : cauchyTransform μ z = 0 := by
    rw [← heq hzR, hfconst]
    rfl
  exact cauchyTransform_ne_zero_of_two_mul_lt_norm hK μ R hR hz hczero

theorem cauchyTransform_fpowerSeries_radius_ne_top {K : Set ℂ}
    (hK : IsCompact K) (μ : Measure K) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z₀ : ℂ} (hz₀ : R < ‖z₀‖)
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (cauchyTransform μ) p z₀) :
    p.radius ≠ ⊤ := by
  intro htop
  have hpAnalytic : AnalyticOnNhd ℂ p.sum Set.univ := by
    simpa only [htop, Metric.eball_top] using p.analyticOnNhd
  have hpDiffOn : DifferentiableOn ℂ p.sum Set.univ :=
    hpAnalytic.differentiableOn
  have hpDiff : Differentiable ℂ p.sum := by
    simpa only [differentiableOn_univ] using hpDiffOn
  have hfDiff := hpDiff.comp (differentiable_id.sub_const z₀)
  have hlocal : (fun z : ℂ => p.sum (z - z₀)) =ᶠ[𝓝 z₀] cauchyTransform μ := by
    obtain ⟨r, hr⟩ := hp
    filter_upwards [Metric.eball_mem_nhds z₀ hr.r_pos] with z hz
    simpa only [FormalMultilinearSeries.sum] using (hr.hasSum_sub hz).tsum_eq
  have hR0 : 0 ≤ R := by
    have hnonempty : Nonempty K := nonempty_of_isProbabilityMeasure μ
    obtain ⟨a⟩ := hnonempty
    exact (norm_nonneg (a : ℂ)).trans (hR a a.property)
  let U : Set ℂ := {z : ℂ | R < ‖z‖}
  have hUopen : IsOpen U := isOpen_lt continuous_const continuous_norm
  have hfAnalytic : AnalyticOnNhd ℂ (fun z : ℂ => p.sum (z - z₀)) U :=
    fun z _hz => hfDiff.analyticAt z
  have hCAnalytic : AnalyticOnNhd ℂ (cauchyTransform μ) U :=
    (differentiableOn_cauchyTransform hK μ R hR).analyticOnNhd hUopen
  have heq : Set.EqOn (fun z : ℂ => p.sum (z - z₀)) (cauchyTransform μ) U :=
    hfAnalytic.eqOn_of_preconnected_of_eventuallyEq hCAnalytic
      (isPreconnected_norm_gt R hR0) hz₀ hlocal
  exact not_exists_entire_eq_cauchyTransform_exterior hK μ R hR
    ⟨(fun z : ℂ => p.sum (z - z₀)), hfDiff, heq⟩

theorem exists_cauchyTransform_fpowerSeries_finite_radius {K : Set ℂ}
    (hK : IsCompact K) (μ : Measure K) [IsProbabilityMeasure μ]
    (R : ℝ) (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z₀ : ℂ} (hz₀ : R < ‖z₀‖) :
    ∃ p : FormalMultilinearSeries ℂ ℂ ℂ,
      HasFPowerSeriesAt (cauchyTransform μ) p z₀ ∧ p.radius ≠ ⊤ := by
  have hUopen : IsOpen {z : ℂ | R < ‖z‖} :=
    isOpen_lt continuous_const continuous_norm
  obtain ⟨p, hp⟩ :=
    (differentiableOn_cauchyTransform hK μ R hR).analyticAt
      (hUopen.mem_nhds hz₀)
  exact ⟨p, hp, cauchyTransform_fpowerSeries_radius_ne_top hK μ R hR hz₀ hp⟩

end Erdos1040

namespace Erdos1040

open MeasureTheory
open Set

theorem integrable_circle_logKernel_prod {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R s : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) (hR0 : 0 ≤ R) (hs : R < s) :
    Integrable
      (Function.uncurry fun θ : ℝ => fun a : K =>
        Real.log ‖circleMap 0 s θ - (a : ℂ)‖)
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hszero : 0 < s := hR0.trans_lt hs
  have hne : ∀ p : ℝ × K, ‖circleMap 0 s p.1 - (p.2 : ℂ)‖ ≠ 0 := by
    intro p
    apply ne_of_gt
    have hz : R < ‖circleMap 0 s p.1‖ := by
      simpa [norm_circleMap_zero, abs_of_pos hszero] using hs
    exact (sub_pos.mpr hz).trans_le
      (norm_sub_coe_lower_bound R hR (circleMap 0 s p.1) p.2)
  have hcont : Continuous (fun p : ℝ × K =>
      Real.log ‖circleMap 0 s p.1 - (p.2 : ℂ)‖) := by
    apply Continuous.log (by fun_prop)
    exact hne
  have hintIcc : IntegrableOn (fun p : ℝ × K =>
      Real.log ‖circleMap 0 s p.1 - (p.2 : ℂ)‖)
      (Icc 0 (2 * Real.pi) ×ˢ (Set.univ : Set K)) (volume.prod μ) :=
    hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  have hsub : uIoc 0 (2 * Real.pi) ×ˢ (Set.univ : Set K) ⊆
      Icc 0 (2 * Real.pi) ×ˢ (Set.univ : Set K) := by
    rw [uIoc_of_le (mul_nonneg (by norm_num) Real.pi_pos.le)]
    exact prod_mono Ioc_subset_Icc_self subset_rfl
  have hint := hintIcc.mono_set hsub
  rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at hint
  exact hint

theorem continuousOn_logPotential_exterior {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) :
    ContinuousOn (logPotential μ) {z : ℂ | R < ‖z‖} := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : LocallyCompactSpace {z : ℂ // R < ‖z‖} :=
    (isOpen_lt continuous_const continuous_norm).locallyCompactSpace
  have hne : ∀ p : {z : ℂ // R < ‖z‖} × K,
      ‖(p.1 : ℂ) - (p.2 : ℂ)‖ ≠ 0 := by
    intro p
    apply ne_of_gt
    exact (sub_pos.mpr p.1.property).trans_le
      (norm_sub_coe_lower_bound R hR (p.1 : ℂ) p.2)
  have hkernel : Continuous (Function.uncurry fun z : {z : ℂ // R < ‖z‖} => fun a : K =>
      Real.log ‖(z : ℂ) - (a : ℂ)‖) := by
    apply Continuous.log (by fun_prop)
    exact hne
  rw [continuousOn_iff_continuous_domRestrict]
  change Continuous (fun z : {z : ℂ // R < ‖z‖} => logPotential μ (z : ℂ))
  simpa only [logPotential, Measure.restrict_univ] using
    (continuous_parametric_integral_of_continuous (μ := μ) hkernel
      (isCompact_univ : IsCompact (Set.univ : Set K)))

theorem eqOn_sphere_of_le_of_circleAverage_eq {f g : ℂ → ℝ} {c : ℂ} {s : ℝ}
    (hs : 0 < s) (hf : ContinuousOn f (Metric.sphere c s))
    (hg : ContinuousOn g (Metric.sphere c s))
    (hle : ∀ z ∈ Metric.sphere c s, f z ≤ g z)
    (havg : Real.circleAverage f c s = Real.circleAverage g c s) :
    Set.EqOn f g (Metric.sphere c s) := by
  have hfint : CircleIntegrable f c s := hf.circleIntegrable hs.le
  have hgint : CircleIntegrable g c s := hg.circleIntegrable hs.le
  let d : ℝ → ℝ := fun θ => g (circleMap c s θ) - f (circleMap c s θ)
  have hdcont : Continuous d := by
    dsimp [d]
    exact (hg.comp_continuous (continuous_circleMap c s)
      (circleMap_mem_sphere c hs.le)).sub
      (hf.comp_continuous (continuous_circleMap c s)
        (circleMap_mem_sphere c hs.le))
  have hdint : IntervalIntegrable d volume 0 (2 * Real.pi) :=
    hdcont.intervalIntegrable _ _
  have hdnonneg : 0 ≤ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] d := by
    filter_upwards with θ
    exact sub_nonneg.mpr (hle _ (circleMap_mem_sphere c hs.le θ))
  have hdavg : Real.circleAverage (fun z => g z - f z) c s = 0 := by
    rw [Real.circleAverage_fun_sub hgint hfint, havg, sub_self]
  have hdintzero : ∫ θ in 0..2 * Real.pi, d θ = 0 := by
    rw [Real.circleAverage_def, smul_eq_mul] at hdavg
    exact (mul_eq_zero.mp hdavg).resolve_left
      (inv_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero))
  have hdae : d =ᵐ[volume.restrict (Ioc 0 (2 * Real.pi))] 0 :=
    (intervalIntegral.integral_eq_zero_iff_of_le_of_nonneg_ae
      (le_of_lt Real.two_pi_pos) hdnonneg hdint).mp hdintzero
  have hdeq : Set.EqOn d 0 (Ioc 0 (2 * Real.pi)) :=
    Measure.eqOn_of_ae_eq hdae hdcont.continuousOn continuous_const.continuousOn
      (Ioc_subset_closure_interior 0 (2 * Real.pi))
  intro z hz
  have hzimage : z ∈ circleMap c s '' Ioc 0 (2 * Real.pi) := by
    rw [image_circleMap_Ioc, abs_of_pos hs]
    exact hz
  obtain ⟨θ, hθ, rfl⟩ := hzimage
  have hdθ := hdeq hθ
  dsimp [d] at hdθ
  linarith

theorem circleAverage_logPotential_eq_log_radius {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsProbabilityMeasure μ] (R s : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) (hs : R < s) :
    Real.circleAverage (logPotential μ) 0 s = Real.log s := by
  have hnonempty : Nonempty K := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a₀⟩ := hnonempty
  have hR0 : 0 ≤ R := (norm_nonneg (a₀ : ℂ)).trans (hR a₀ a₀.property)
  have hswap := integrable_circle_logKernel_prod hK μ R s hR hR0 hs
  unfold logPotential
  rw [Real.circleAverage_def, intervalIntegral_integral_swap hswap]
  rw [← integral_smul]
  calc
    (∫ a : K, ((2 * Real.pi)⁻¹ •
        (∫ θ in 0..2 * Real.pi, Real.log ‖circleMap 0 s θ - (a : ℂ)‖)) ∂μ) =
        ∫ _a : K, Real.log s ∂μ := by
      apply integral_congr_ae
      filter_upwards with a
      exact circleAverage_log_norm_sub_const_of_mem_closedBall (c := 0) (R := s)
        (a := (a : ℂ)) (by
          rw [Metric.mem_closedBall, dist_zero_right, abs_of_pos]
          · exact (hR a a.property).trans hs.le
          · linarith)
    _ = Real.log s := by simp

theorem logPotential_eqOn_exterior_of_leOn {K E : Set ℂ}
    (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (R : ℝ) (hRK : ∀ a ∈ K, ‖a‖ ≤ R) (hRE : ∀ a ∈ E, ‖a‖ ≤ R)
    (hle : ∀ z : ℂ, R < ‖z‖ → logPotential σ z ≤ logPotential μ z) :
    Set.EqOn (logPotential σ) (logPotential μ) {z : ℂ | R < ‖z‖} := by
  have hμcont := continuousOn_logPotential_exterior hK μ R hRK
  have hσcont := continuousOn_logPotential_exterior hE σ R hRE
  intro z hz
  let s : ℝ := ‖z‖
  have hs : R < s := hz
  have hR0 : 0 ≤ R := by
    have hnonempty : Nonempty K := nonempty_of_isProbabilityMeasure μ
    obtain ⟨a⟩ := hnonempty
    exact (norm_nonneg (a : ℂ)).trans (hRK a a.property)
  have hs0 : 0 < s := hR0.trans_lt hs
  have hsphere : Metric.sphere (0 : ℂ) s ⊆ {w : ℂ | R < ‖w‖} := by
    intro w hw
    rw [Metric.mem_sphere, dist_zero_right] at hw
    show R < ‖w‖
    rw [hw]
    exact hs
  have heq := eqOn_sphere_of_le_of_circleAverage_eq hs0
    (hσcont.mono hsphere) (hμcont.mono hsphere)
    (fun w hw => hle w (hsphere hw))
    (by rw [circleAverage_logPotential_eq_log_radius hE σ R s hRE hs,
      circleAverage_logPotential_eq_log_radius hK μ R s hRK hs])
  apply heq
  rw [Metric.mem_sphere, dist_zero_right]

end Erdos1040

namespace Erdos1040

open MeasureTheory
open Topology
open Filter
open scoped RealInnerProductSpace

theorem hasDerivAt_logNorm_line (z v a : ℂ) {t : ℝ}
    (hne : z + (t : ℂ) * v - a ≠ 0) :
    HasDerivAt (fun t : ℝ => Real.log ‖z + (t : ℂ) * v - a‖)
      (inner ℝ (z + (t : ℂ) * v - a) v /
        ‖z + (t : ℂ) * v - a‖ ^ 2) t := by
  have hline : HasDerivAt (fun t : ℝ => z + (t : ℂ) * v - a) v t := by
    simpa [Pi.add_apply] using
      ((hasDerivAt_const (x := t) z).add
        (Complex.ofRealCLM.hasDerivAt.mul_const v)).sub_const a
  have hlog := hline.norm_sq.log (by simp [hne])
  have hhalf := hlog.const_mul (2 : ℝ)⁻¹
  have hres : HasDerivAt (fun t : ℝ => Real.log ‖z + (t : ℂ) * v - a‖)
      ((2 : ℝ)⁻¹ * (2 * inner ℝ (z + (t : ℂ) * v - a) v /
        ‖z + (t : ℂ) * v - a‖ ^ 2)) t := by
    apply hhalf.congr_of_eventuallyEq
    filter_upwards with t
    rw [Real.log_pow]
    ring
  have hderiv : (2 : ℝ)⁻¹ * (2 * inner ℝ (z + (t : ℂ) * v - a) v /
      ‖z + (t : ℂ) * v - a‖ ^ 2) =
      inner ℝ (z + (t : ℂ) * v - a) v /
        ‖z + (t : ℂ) * v - a‖ ^ 2 := by ring
  rw [hderiv] at hres
  exact hres

theorem integrable_logKernel_of_norm_gt {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hne := sub_coe_ne_zero_of_norm_gt R hR hz
  have hcont : Continuous (fun a : K => Real.log ‖z - (a : ℂ)‖) := by
    apply Continuous.log (by fun_prop)
    intro a
    exact norm_ne_zero_iff.mpr (hne a)
  exact integrableOn_univ.mp
    (hcont.continuousOn.integrableOn_compact (isCompact_univ : IsCompact (Set.univ : Set K)))

theorem half_gap_le_norm_line_sub_coe {K : Set ℂ} (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z v : ℂ} (hv : ‖v‖ ≤ 1)
    {t : ℝ} (ht : t ∈ Metric.ball 0 ((‖z‖ - R) / 2)) (a : K) :
    (‖z‖ - R) / 2 ≤ ‖z + (t : ℂ) * v - (a : ℂ)‖ := by
  have ht' : |t| < (‖z‖ - R) / 2 := by
    simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using ht
  have hpert : ‖(t : ℂ) * v‖ < (‖z‖ - R) / 2 := by
    rw [norm_mul, Complex.norm_real]
    exact (mul_le_of_le_one_right (abs_nonneg t) hv).trans_lt ht'
  have hreverse := norm_sub_norm_le z (-((t : ℂ) * v))
  simp only [norm_neg, sub_neg_eq_add] at hreverse
  have hza := norm_sub_coe_lower_bound R hR (z + (t : ℂ) * v) a
  linarith

section PotentialIntegralDerivative

noncomputable local instance (priority := 10000) realNormedSpaceForInner : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

theorem hasDerivAt_logPotential_line {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z v : ℂ} (hz : R < ‖z‖) (hv : ‖v‖ ≤ 1) :
    @HasDerivAt ℝ _ ℝ Real.normedAddCommGroup.toAddCommGroup
      realNormedSpaceForInner.toModule _ _ (fun t : ℝ => ∫ a : K,
        Real.log ‖z + (t : ℂ) * v - (a : ℂ)‖ ∂μ)
      (∫ a : K, (v * (starRingEnd ℂ) (z - (a : ℂ))).re /
        ‖z - (a : ℂ)‖ ^ 2 ∂μ) 0 := by
  let d : ℝ := (‖z‖ - R) / 2
  have hd : 0 < d := by dsimp [d]; linarith
  let F : ℝ → K → ℝ := fun t a => Real.log ‖z + (t : ℂ) * v - (a : ℂ)‖
  let F' : ℝ → K → ℝ := fun t a =>
    inner ℝ (z + (t : ℂ) * v - (a : ℂ)) v /
      ‖z + (t : ℂ) * v - (a : ℂ)‖ ^ 2
  have hFmeas : ∀ᶠ t in 𝓝 (0 : ℝ), AEStronglyMeasurable (F t) μ := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hd] with t ht
    have hne : ∀ a : K, ‖z + (t : ℂ) * v - (a : ℂ)‖ ≠ 0 := by
      intro a
      apply ne_of_gt
      exact hd.trans_le (half_gap_le_norm_line_sub_coe R hR hv ht a)
    exact ((by fun_prop : Continuous (fun a : K =>
      ‖z + (t : ℂ) * v - (a : ℂ)‖)).log hne).aestronglyMeasurable
  have hFint : Integrable (F 0) μ := by
    simpa only [F, Complex.ofReal_zero, zero_mul, add_zero] using
      integrable_logKernel_of_norm_gt hK μ R hR hz
  have hF'meas : AEStronglyMeasurable (F' 0) μ := by
    have hne : ∀ a : K, ‖z - (a : ℂ)‖ ^ 2 ≠ 0 := by
      intro a
      exact pow_ne_zero 2 (norm_ne_zero_iff.mpr
        (sub_coe_ne_zero_of_norm_gt R hR hz a))
    have hcont : Continuous (fun a : K =>
        inner ℝ (z - (a : ℂ)) v / ‖z - (a : ℂ)‖ ^ 2) := by
      apply Continuous.div (by fun_prop) (by fun_prop) hne
    simpa only [F', Complex.ofReal_zero, zero_mul, add_zero] using
      hcont.aestronglyMeasurable
  have hbound : ∀ᵐ a : K ∂μ, ∀ t ∈ Metric.ball 0 d, ‖F' t a‖ ≤ d⁻¹ := by
    filter_upwards with a t ht
    let w : ℂ := z + (t : ℂ) * v - (a : ℂ)
    have hlower : d ≤ ‖w‖ := by
      exact half_gap_le_norm_line_sub_coe R hR hv ht a
    have hwpos : 0 < ‖w‖ := hd.trans_le hlower
    have hinner : |inner ℝ w v| ≤ ‖w‖ := by
      calc
        |inner ℝ w v| ≤ ‖w‖ * ‖v‖ := abs_real_inner_le_norm w v
        _ ≤ ‖w‖ * 1 := mul_le_mul_of_nonneg_left hv (norm_nonneg w)
        _ = ‖w‖ := mul_one _
    dsimp [F']
    change ‖inner ℝ w v / ‖w‖ ^ 2‖ ≤ d⁻¹
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg ‖w‖)]
    calc
      |inner ℝ w v| / ‖w‖ ^ 2 ≤ ‖w‖ / ‖w‖ ^ 2 :=
        div_le_div_of_nonneg_right hinner (sq_nonneg ‖w‖)
      _ = ‖w‖⁻¹ := by field_simp [ne_of_gt hwpos]
      _ ≤ d⁻¹ := (inv_le_inv₀ hwpos hd).mpr hlower
  have hboundInt : Integrable (fun _a : K => d⁻¹) μ := integrable_const _
  have hdiff : ∀ᵐ a : K ∂μ, ∀ t ∈ Metric.ball 0 d,
      HasDerivAt (F · a) (F' t a) t := by
    filter_upwards with a t ht
    have hne : z + (t : ℂ) * v - (a : ℂ) ≠ 0 := by
      apply norm_pos_iff.mp
      exact hd.trans_le (half_gap_le_norm_line_sub_coe R hR hv ht a)
    simpa only [F, F'] using
      hasDerivAt_logNorm_line z v (a : ℂ) hne
  have h := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (x₀ := (0 : ℝ)) (s := Metric.ball 0 d)
    (Metric.ball_mem_nhds 0 hd) hFmeas hFint hF'meas hbound hboundInt hdiff
  dsimp [F, F'] at h
  simpa only [Complex.ofReal_zero, zero_mul, add_zero] using h.2

end PotentialIntegralDerivative

theorem real_directional_kernel_eq_inv_re (w : ℂ) :
    (((1 : ℂ) * (starRingEnd ℂ) w).re / ‖w‖ ^ 2) = w⁻¹.re := by
  simp [Complex.inv_re, Complex.normSq_eq_norm_sq]

theorem imaginary_directional_kernel_eq_re_I_mul_inv (w : ℂ) :
    ((Complex.I * (starRingEnd ℂ) w).re / ‖w‖ ^ 2) =
      (Complex.I * w⁻¹).re := by
  simp [Complex.inv_im, Complex.normSq_eq_norm_sq, Complex.mul_re]
  ring

theorem integral_real_direction_eq_cauchy_re {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    (∫ a : K, ((1 : ℂ) * (starRingEnd ℂ) (z - (a : ℂ))).re /
      ‖z - (a : ℂ)‖ ^ 2 ∂μ) = (cauchyTransform μ z).re := by
  have hint := integrable_cauchyKernel hK μ R hR hz
  unfold cauchyTransform
  calc
    (∫ a : K, ((1 : ℂ) * (starRingEnd ℂ) (z - (a : ℂ))).re /
        ‖z - (a : ℂ)‖ ^ 2 ∂μ) =
        ∫ a : K, ((z - (a : ℂ))⁻¹).re ∂μ := by
      apply integral_congr_ae
      filter_upwards with a
      exact real_directional_kernel_eq_inv_re (z - (a : ℂ))
    _ = (∫ a : K, (z - (a : ℂ))⁻¹ ∂μ).re := by
      simpa using integral_re hint

theorem integral_imaginary_direction_eq_neg_cauchy_im {K : Set ℂ}
    (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ] (R : ℝ)
    (hR : ∀ a ∈ K, ‖a‖ ≤ R) {z : ℂ} (hz : R < ‖z‖) :
    (∫ a : K, (Complex.I * (starRingEnd ℂ) (z - (a : ℂ))).re /
      ‖z - (a : ℂ)‖ ^ 2 ∂μ) = -(cauchyTransform μ z).im := by
  have hint := integrable_cauchyKernel hK μ R hR hz
  have hIint : Integrable (fun a : K => Complex.I * (z - (a : ℂ))⁻¹) μ :=
    hint.const_mul Complex.I
  unfold cauchyTransform
  calc
    (∫ a : K, (Complex.I * (starRingEnd ℂ) (z - (a : ℂ))).re /
        ‖z - (a : ℂ)‖ ^ 2 ∂μ) =
        ∫ a : K, (Complex.I * (z - (a : ℂ))⁻¹).re ∂μ := by
      apply integral_congr_ae
      filter_upwards with a
      exact imaginary_directional_kernel_eq_re_I_mul_inv (z - (a : ℂ))
    _ = (∫ a : K, Complex.I * (z - (a : ℂ))⁻¹ ∂μ).re := by
      simpa using integral_re hIint
    _ = (Complex.I * ∫ a : K, (z - (a : ℂ))⁻¹ ∂μ).re := by
      rw [integral_const_mul]
    _ = -(∫ a : K, (z - (a : ℂ))⁻¹ ∂μ).im := by
      simp [Complex.mul_re]

theorem cauchyTransform_eqOn_exterior_of_logPotential_eq {K E : Set ℂ}
    (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (R : ℝ) (hRK : ∀ a ∈ K, ‖a‖ ≤ R) (hRE : ∀ a ∈ E, ‖a‖ ≤ R)
    (hpeq : Set.EqOn (logPotential σ) (logPotential μ) {z : ℂ | R < ‖z‖}) :
    Set.EqOn (cauchyTransform σ) (cauchyTransform μ) {z : ℂ | R < ‖z‖} := by
  intro z hz
  have hopen : IsOpen {w : ℂ | R < ‖w‖} := isOpen_lt continuous_const continuous_norm
  have hnear (v : ℂ) :
      (fun t : ℝ => ∫ a : E, Real.log ‖z + (t : ℂ) * v - (a : ℂ)‖ ∂σ) =ᶠ[𝓝 0]
      (fun t : ℝ => ∫ a : K, Real.log ‖z + (t : ℂ) * v - (a : ℂ)‖ ∂μ) := by
    have htend : Tendsto (fun t : ℝ => z + (t : ℂ) * v) (𝓝 0) (𝓝 z) := by
      have hc : ContinuousAt (fun t : ℝ => z + (t : ℂ) * v) 0 :=
        (by fun_prop : Continuous (fun t : ℝ => z + (t : ℂ) * v)).continuousAt
      simpa only [ContinuousAt, Complex.ofReal_zero, zero_mul, add_zero] using hc
    filter_upwards [htend.eventually (hopen.mem_nhds hz)] with t ht
    simpa only [logPotential] using hpeq ht
  have hderiv_eq (v : ℂ) (hv : ‖v‖ ≤ 1) :
      (∫ a : E, (v * (starRingEnd ℂ) (z - (a : ℂ))).re /
          ‖z - (a : ℂ)‖ ^ 2 ∂σ) =
      (∫ a : K, (v * (starRingEnd ℂ) (z - (a : ℂ))).re /
          ‖z - (a : ℂ)‖ ^ 2 ∂μ) := by
    have hσ := hasDerivAt_logPotential_line hE σ R hRE hz hv
    have hμ := hasDerivAt_logPotential_line hK μ R hRK hz hv
    exact hσ.unique (hμ.congr_of_eventuallyEq (hnear v))
  apply Complex.ext
  · have hre := hderiv_eq (1 : ℂ) (by simp)
    rw [integral_real_direction_eq_cauchy_re hE σ R hRE hz,
      integral_real_direction_eq_cauchy_re hK μ R hRK hz] at hre
    exact hre
  · have him := hderiv_eq Complex.I (by simp)
    rw [integral_imaginary_direction_eq_neg_cauchy_im hE σ R hRE hz,
      integral_imaginary_direction_eq_neg_cauchy_im hK μ R hRK hz] at him
    linarith

end Erdos1040

namespace Erdos1040

open Set
open MeasureTheory
open Topology
open Filter

def HasAnalyticContinuationAt (f : ℂ → ℂ) (s : Set ℂ) (w : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g w ∧ g =ᶠ[𝓝[s] w] f

theorem hasAnalyticContinuationAt_fpowerSeries_of_cauchyTransform_eq_exterior
    {K E : Set ℂ} (_hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (R : ℝ) (_hRK : ∀ a ∈ K, ‖a‖ ≤ R)
    {z₀ w : ℂ} (hz₀ : R < ‖z₀‖)
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (cauchyTransform μ) p z₀)
    (havoid : Disjoint E (segment ℝ z₀ w))
    (heq : EqOn (cauchyTransform σ) (cauchyTransform μ)
      {z : ℂ | R < ‖z‖}) :
    HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
      (Metric.eball z₀ p.radius) w := by
  have hseg : segment ℝ z₀ w ⊆ Eᶜ := by
    intro z hzseg hzE
    exact Set.disjoint_left.mp havoid hzE hzseg
  have hsegCompact : IsCompact (segment ℝ z₀ w) := by
    rw [segment_eq_image_lineMap]
    exact isCompact_Icc.image AffineMap.lineMap_continuous
  obtain ⟨δ, hδ, hTubeSub⟩ :=
    hsegCompact.exists_thickening_subset_open
      hE.isClosed.isOpen_compl hseg
  let T : Set ℂ := Metric.thickening δ (segment ℝ z₀ w)
  let B : Set ℂ := Metric.eball z₀ p.radius
  let U : Set ℂ := T ∩ B
  have hTopen : IsOpen T := Metric.isOpen_thickening
  have hBopen : IsOpen B := Metric.isOpen_eball
  have hTconvex : Convex ℝ T := (convex_segment z₀ w).thickening δ
  have hBconvex : Convex ℝ B := convex_eball z₀ p.radius
  have hUpre : IsPreconnected U := (hTconvex.inter hBconvex).isPreconnected
  have hz₀T : z₀ ∈ T :=
    Metric.self_subset_thickening hδ (segment ℝ z₀ w) (left_mem_segment ℝ z₀ w)
  have hz₀B : z₀ ∈ B := by
    change z₀ ∈ Metric.eball z₀ p.radius
    rw [Metric.mem_eball, edist_self]
    exact hp.radius_pos
  have hz₀U : z₀ ∈ U := ⟨hz₀T, hz₀B⟩
  have hHAnalytic : AnalyticOnNhd ℂ (fun z => p.sum (z - z₀)) B := by
    intro z hz
    have hz' : z - z₀ ∈ Metric.eball (0 : ℂ) p.radius := by
      simpa only [B, Metric.mem_eball, edist_eq_enorm_sub, sub_zero] using hz
    have hsubDiff : Differentiable ℂ (fun y : ℂ => y - z₀) := by fun_prop
    have hcomp : AnalyticAt ℂ (p.sum ∘ fun y : ℂ => y - z₀) z :=
      AnalyticAt.comp_of_eq (x := z) (f := fun y : ℂ => y - z₀)
        (y := z - z₀) (p.analyticOnNhd (z - z₀) hz')
        (hsubDiff.analyticAt z) rfl
    change AnalyticAt ℂ (fun y : ℂ => p.sum (y - z₀)) z at hcomp
    exact hcomp
  have hσAnalytic : AnalyticOnNhd ℂ (cauchyTransform σ) T := by
    have hσdiff : DifferentiableOn ℂ (cauchyTransform σ) T :=
      (differentiableOn_cauchyTransform_compl hE σ).mono hTubeSub
    exact hσdiff.analyticOnNhd hTopen
  have hHLocal : (fun z => p.sum (z - z₀)) =ᶠ[𝓝 z₀] cauchyTransform μ := by
    obtain ⟨r, hr⟩ := hp
    filter_upwards [Metric.eball_mem_nhds z₀ hr.r_pos] with z hz
    simpa only [FormalMultilinearSeries.sum] using (hr.hasSum_sub hz).tsum_eq
  have hσLocal : cauchyTransform σ =ᶠ[𝓝 z₀] cauchyTransform μ := by
    have hExtOpen : IsOpen {z : ℂ | R < ‖z‖} :=
      isOpen_lt continuous_const continuous_norm
    filter_upwards [hExtOpen.mem_nhds hz₀] with z hz
    exact heq hz
  have hHσLocal : (fun z => p.sum (z - z₀)) =ᶠ[𝓝 z₀] cauchyTransform σ :=
    hHLocal.trans hσLocal.symm
  have hHAnalyticU : AnalyticOnNhd ℂ (fun z => p.sum (z - z₀)) U := by
    intro z hz
    exact hHAnalytic z hz.2
  have hσAnalyticU : AnalyticOnNhd ℂ (cauchyTransform σ) U := by
    intro z hz
    exact hσAnalytic z hz.1
  have hEqOn : EqOn (fun z => p.sum (z - z₀)) (cauchyTransform σ) U :=
    hHAnalyticU.eqOn_of_preconnected_of_eventuallyEq
      hσAnalyticU hUpre hz₀U hHσLocal
  have hwT : w ∈ T :=
    Metric.self_subset_thickening hδ (segment ℝ z₀ w) (right_mem_segment ℝ z₀ w)
  refine ⟨cauchyTransform σ, hσAnalytic w hwT, ?_⟩
  have hTnhds : T ∈ 𝓝 w := hTopen.mem_nhds hwT
  filter_upwards [mem_nhdsWithin_of_mem_nhds hTnhds,
    self_mem_nhdsWithin] with z hzT hzB
  exact (hEqOn ⟨hzT, hzB⟩).symm

theorem cauchyTransform_segment_obstruction
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (R : ℝ) (hRK : ∀ a ∈ K, ‖a‖ ≤ R)
    {z₀ w : ℂ} (hz₀ : R < ‖z₀‖)
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hp : HasFPowerSeriesAt (cauchyTransform μ) p z₀)
    (hsingular : ¬HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
      (Metric.eball z₀ p.radius) w)
    (havoid : Disjoint E (segment ℝ z₀ w)) :
    ¬EqOn (cauchyTransform σ) (cauchyTransform μ) {z : ℂ | R < ‖z‖} := by
  intro heq
  exact hsingular <|
    hasAnalyticContinuationAt_fpowerSeries_of_cauchyTransform_eq_exterior
      hK hE μ σ R hRK hz₀ hp havoid heq

end Erdos1040

namespace Erdos1040

open Set Topology Filter
open scoped NNReal ENNReal

local instance : StrictConvexSpace ℝ ℂ :=
  StrictConvexSpace.of_norm_add fun x y hx hy hxy => by
    apply Complex.sameRay_iff.mpr
    apply Complex.norm_add_eq_iff.mp
    have hxy' : ‖x + y‖ = ‖x‖ + ‖y‖ := by
      rw [hx, hy]
      norm_num at hxy ⊢
      exact hxy
    exact hxy'

def HasAnalyticExtensionAroundClosedBall (f : ℂ → ℂ) (z₀ : ℂ) (r : ℝ) : Prop :=
  ∃ g : ℂ → ℂ, ∃ U : Set ℂ, IsOpen U ∧ Metric.closedBall z₀ r ⊆ U ∧
    AnalyticOnNhd ℂ g U ∧ EqOn g f (Metric.ball z₀ r)

theorem not_hasAnalyticExtensionAroundClosedBall_of_radius_ne_top
    {p : FormalMultilinearSeries ℂ ℂ ℂ}
    (hpos : 0 < p.radius) (htop : p.radius ≠ ⊤) (z₀ : ℂ) :
    ¬HasAnalyticExtensionAroundClosedBall
      (fun z => p.sum (z - z₀)) z₀ p.radius.toReal := by
  rintro ⟨g, U, hUopen, hclosedU, hg, heq⟩
  have hrpos : 0 < p.radius.toReal := ENNReal.toReal_pos hpos.ne' htop
  obtain ⟨δ, hδ, hthick⟩ :=
    (isCompact_closedBall z₀ p.radius.toReal).exists_thickening_subset_open
      hUopen hclosedU
  let rad : ℝ≥0 := ⟨p.radius.toReal + δ / 2, by positivity⟩
  have hradpos : 0 < rad := by
    change 0 < p.radius.toReal + δ / 2
    positivity
  have hclosedRad : Metric.closedBall z₀ (rad : ℝ) ⊆ U := by
    intro z hz
    apply hthick
    rw [thickening_closedBall hδ hrpos.le]
    rw [Metric.mem_ball]
    have hz' : dist z z₀ ≤ (rad : ℝ) := by
      simpa only [dist_comm] using (Metric.mem_closedBall.mp hz)
    change dist z z₀ ≤ p.radius.toReal + δ / 2 at hz'
    linarith
  let q : FormalMultilinearSeries ℂ ℂ ℂ := cauchyPowerSeries g z₀ rad
  have hq : HasFPowerSeriesOnBall g q z₀ rad := by
    exact (hg.differentiableOn.mono hclosedRad).hasFPowerSeriesOnBall hradpos
  have hpH : HasFPowerSeriesAt (fun z => p.sum (z - z₀)) p z₀ := by
    simpa using ((p.hasFPowerSeriesOnBall hpos).comp_sub z₀).hasFPowerSeriesAt
  have hlocal : g =ᶠ[𝓝 z₀] (fun z => p.sum (z - z₀)) := by
    filter_upwards [Metric.ball_mem_nhds z₀ hrpos] with z hz
    exact heq hz
  have hqp : q = p :=
    hq.hasFPowerSeriesAt.eq_formalMultilinearSeries_of_eventually hpH hlocal
  have hle : (rad : ℝ≥0∞) ≤ p.radius := by
    simpa only [hqp] using hq.r_le
  rw [← ENNReal.coe_toNNReal htop] at hle
  have hle' : rad ≤ p.radius.toNNReal := ENNReal.coe_le_coe.mp hle
  change p.radius.toReal + δ / 2 ≤ p.radius.toReal at hle'
  linarith

structure BoundaryBallPatch (p : FormalMultilinearSeries ℂ ℂ ℂ) (z₀ : ℂ)
    (w : {w // w ∈ Metric.sphere z₀ p.radius.toReal}) where
  extension : ℂ → ℂ
  radius : ℝ
  radius_pos : 0 < radius
  analyticOn : AnalyticOnNhd ℂ extension (Metric.ball (w : ℂ) radius)
  eqOn_sum : EqOn extension (fun z => p.sum (z - z₀))
    (Metric.ball (w : ℂ) radius ∩ Metric.ball z₀ p.radius.toReal)

theorem exists_boundaryBallPatch_of_continuation
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {z₀ : ℂ}
    (htop : p.radius ≠ ⊤)
    (w : {w // w ∈ Metric.sphere z₀ p.radius.toReal})
    (h : HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
      (Metric.eball z₀ p.radius) w) :
    Nonempty (BoundaryBallPatch p z₀ w) := by
  obtain ⟨g, hga, hgeq⟩ := h
  have hballEq : Metric.eball z₀ p.radius =
      Metric.ball z₀ p.radius.toReal := by
    rw [← ENNReal.coe_toNNReal htop, Metric.eball_coe]
    rfl
  rw [hballEq] at hgeq
  have hgeq' : ∀ᶠ z in 𝓝 (w : ℂ),
      z ∈ Metric.ball z₀ p.radius.toReal → g z = p.sum (z - z₀) :=
    eventually_nhdsWithin_iff.mp hgeq
  have hana : ∀ᶠ z in 𝓝 (w : ℂ), AnalyticAt ℂ g z :=
    hga.eventually_analyticAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hana.and hgeq')
  refine ⟨⟨g, ε, hε, ?_, ?_⟩⟩
  · intro z hz
    exact (hball hz).1
  · intro z hz
    exact (hball hz.1).2 hz.2

theorem boundaryBallPatch_eqOn_inter
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {z₀ : ℂ}
    (P : ∀ w : {w // w ∈ Metric.sphere z₀ p.radius.toReal},
      BoundaryBallPatch p z₀ w)
    {u v : {w // w ∈ Metric.sphere z₀ p.radius.toReal}} :
    EqOn (P u).extension (P v).extension
      (Metric.ball (u : ℂ) (P u).radius ∩ Metric.ball (v : ℂ) (P v).radius) := by
  let A := P u
  let B := P v
  by_cases huv : u = v
  · subst v
    intro y hy
    rfl
  · intro y hy
    have hd : dist (u : ℂ) (v : ℂ) < A.radius + B.radius := by
      have htri := dist_triangle (u : ℂ) y (v : ℂ)
      have hu := Metric.mem_ball.mp hy.1
      have hv := Metric.mem_ball.mp hy.2
      change dist y (u : ℂ) < A.radius at hu
      change dist y (v : ℂ) < B.radius at hv
      rw [dist_comm y (u : ℂ)] at hu
      linarith
    let t : ℝ := A.radius / (A.radius + B.radius)
    have hsum : 0 < A.radius + B.radius := add_pos A.radius_pos B.radius_pos
    have ht0 : 0 < t := div_pos A.radius_pos hsum
    have ht1 : t < 1 := (div_lt_one hsum).mpr (by linarith [B.radius_pos])
    let q : ℂ := AffineMap.lineMap (u : ℂ) (v : ℂ) t
    have hqu : q ∈ Metric.ball (u : ℂ) A.radius := by
      rw [Metric.mem_ball]
      change dist (AffineMap.lineMap (u : ℂ) (v : ℂ) t) (u : ℂ) < A.radius
      rw [dist_lineMap_left, Real.norm_eq_abs, abs_of_pos ht0]
      dsimp [t]
      calc
        A.radius / (A.radius + B.radius) * dist (u : ℂ) (v : ℂ) <
            A.radius / (A.radius + B.radius) * (A.radius + B.radius) :=
          mul_lt_mul_of_pos_left hd (div_pos A.radius_pos hsum)
        _ = A.radius := by field_simp
    have hqv : q ∈ Metric.ball (v : ℂ) B.radius := by
      rw [Metric.mem_ball]
      change dist (AffineMap.lineMap (u : ℂ) (v : ℂ) t) (v : ℂ) < B.radius
      rw [dist_lineMap_right]
      have h1t : 0 < 1 - t := sub_pos.mpr ht1
      rw [Real.norm_eq_abs, abs_of_pos h1t]
      have hteq : 1 - t = B.radius / (A.radius + B.radius) := by
        dsimp [t]
        field_simp
        ring
      rw [hteq]
      calc
        B.radius / (A.radius + B.radius) * dist (u : ℂ) (v : ℂ) <
            B.radius / (A.radius + B.radius) * (A.radius + B.radius) :=
          mul_lt_mul_of_pos_left hd (div_pos B.radius_pos hsum)
        _ = B.radius := by field_simp
    have hqInner : q ∈ Metric.ball z₀ p.radius.toReal := by
      exact (openSegment_subset_ball_of_ne
          (z := z₀) (r := p.radius.toReal)
          (Metric.sphere_subset_closedBall u.property)
          (Metric.sphere_subset_closedBall v.property)
          (fun hval => huv (Subtype.ext hval)))
        (lineMap_mem_openSegment ℝ (u : ℂ) (v : ℂ) ⟨ht0, ht1⟩)
    let V := Metric.ball (u : ℂ) A.radius ∩ Metric.ball (v : ℂ) B.radius
    have hVpre : IsPreconnected V :=
      ((convex_ball (u : ℂ) A.radius).inter
        (convex_ball (v : ℂ) B.radius)).isPreconnected
    have hAnaA : AnalyticOnNhd ℂ A.extension V := fun z hz => A.analyticOn z hz.1
    have hAnaB : AnalyticOnNhd ℂ B.extension V := fun z hz => B.analyticOn z hz.2
    have hqV : q ∈ V := ⟨hqu, hqv⟩
    have hlocal : A.extension =ᶠ[𝓝 q] B.extension := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hqu,
        Metric.isOpen_ball.mem_nhds hqv,
        Metric.isOpen_ball.mem_nhds hqInner] with x hxu hxv hxB
      exact (A.eqOn_sum ⟨hxu, hxB⟩).trans (B.eqOn_sum ⟨hxv, hxB⟩).symm
    exact hAnaA.eqOn_of_preconnected_of_eventuallyEq hAnaB hVpre hqV hlocal hy

theorem hasAnalyticExtensionAroundClosedBall_of_boundary_continuations
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {z₀ : ℂ}
    (hpos : 0 < p.radius) (htop : p.radius ≠ ⊤)
    (hall : ∀ w ∈ Metric.sphere z₀ p.radius.toReal,
      HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
        (Metric.eball z₀ p.radius) w) :
    HasAnalyticExtensionAroundClosedBall
      (fun z => p.sum (z - z₀)) z₀ p.radius.toReal := by
  classical
  let I := {w // w ∈ Metric.sphere z₀ p.radius.toReal}
  let P : ∀ w : I, BoundaryBallPatch p z₀ w := fun w =>
    Classical.choice <| exists_boundaryBallPatch_of_continuation htop w
      (hall w w.property)
  let H : ℂ → ℂ := fun z => p.sum (z - z₀)
  let B : Set ℂ := Metric.ball z₀ p.radius.toReal
  let U : Set ℂ := B ∪ ⋃ w : I, Metric.ball (w : ℂ) (P w).radius
  let G : ℂ → ℂ := fun z =>
    if hzB : z ∈ B then H z
    else if hzP : ∃ w : I, z ∈ Metric.ball (w : ℂ) (P w).radius then
      (P (Classical.choose hzP)).extension z
    else 0
  have hballEq : Metric.eball z₀ p.radius = B := by
    dsimp [B]
    rw [← ENNReal.coe_toNNReal htop, Metric.eball_coe]
    rfl
  have hHanalytic : AnalyticOnNhd ℂ H B := by
    have hseries := ((p.hasFPowerSeriesOnBall hpos).comp_sub z₀).analyticOnNhd
    simpa only [zero_add, hballEq, H] using hseries
  have hUopen : IsOpen U := by
    exact Metric.isOpen_ball.union (isOpen_iUnion fun w : I => Metric.isOpen_ball)
  have hclosedU : Metric.closedBall z₀ p.radius.toReal ⊆ U := by
    intro z hz
    by_cases hzB : z ∈ B
    · exact Or.inl hzB
    · right
      have hzle : dist z z₀ ≤ p.radius.toReal := Metric.mem_closedBall.mp hz
      have hznlt : ¬dist z z₀ < p.radius.toReal := by
        simpa only [B, Metric.mem_ball] using hzB
      have hzeq : dist z z₀ = p.radius.toReal := le_antisymm hzle (not_lt.mp hznlt)
      let w : I := ⟨z, Metric.mem_sphere.mpr hzeq⟩
      exact Set.mem_iUnion.mpr ⟨w, Metric.mem_ball_self (P w).radius_pos⟩
  have hGanalytic : AnalyticOnNhd ℂ G U := by
    intro z hzU
    by_cases hzB : z ∈ B
    · have hGH : G =ᶠ[𝓝 z] H := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hzB] with y hy
        have hyB : y ∈ B := hy
        dsimp only [G]
        split
        · rfl
        · rename_i hnot
          exact (hnot hyB).elim
      exact (hHanalytic z hzB).congr hGH.symm
    · have hzCover : ∃ w : I, z ∈ Metric.ball (w : ℂ) (P w).radius := by
        rcases hzU with hzU | hzU
        · exact (hzB hzU).elim
        · exact Set.mem_iUnion.mp hzU
      obtain ⟨i, hzi⟩ := hzCover
      have hGP : G =ᶠ[𝓝 z] (P i).extension := by
        filter_upwards [Metric.isOpen_ball.mem_nhds hzi] with y hyi
        by_cases hyB : y ∈ B
        · simp only [G, hyB]
          exact (P i).eqOn_sum ⟨hyi, hyB⟩ |>.symm
        · have hyCover : ∃ w : I, y ∈ Metric.ball (w : ℂ) (P w).radius := ⟨i, hyi⟩
          simp only [G, hyB, hyCover]
          exact boundaryBallPatch_eqOn_inter P
            (u := Classical.choose hyCover) (v := i)
            ⟨Classical.choose_spec hyCover, hyi⟩
      exact ((P i).analyticOn z hzi).congr hGP.symm
  refine ⟨G, U, hUopen, hclosedU, hGanalytic, ?_⟩
  intro z hzB
  have hzB' : z ∈ B := hzB
  dsimp only [G]
  split
  · rfl
  · rename_i hnot
    exact (hnot hzB').elim

def BoundaryContinuationGluing (p : FormalMultilinearSeries ℂ ℂ ℂ)
    (z₀ : ℂ) : Prop :=
  (∀ w ∈ Metric.sphere z₀ p.radius.toReal,
      HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
        (Metric.eball z₀ p.radius) w) →
    HasAnalyticExtensionAroundClosedBall
      (fun z => p.sum (z - z₀)) z₀ p.radius.toReal

theorem boundaryContinuationGluing_of_radius_ne_top
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {z₀ : ℂ}
    (hpos : 0 < p.radius) (htop : p.radius ≠ ⊤) :
    BoundaryContinuationGluing p z₀ := by
  intro hall
  exact hasAnalyticExtensionAroundClosedBall_of_boundary_continuations
    hpos htop hall

theorem exists_boundary_noncontinuation_of_gluing
    {p : FormalMultilinearSeries ℂ ℂ ℂ} {z₀ : ℂ}
    (hpos : 0 < p.radius) (htop : p.radius ≠ ⊤)
    (hglue : BoundaryContinuationGluing p z₀) :
    ∃ w ∈ Metric.sphere z₀ p.radius.toReal,
      ¬HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
        (Metric.eball z₀ p.radius) w := by
  by_contra hnone
  have hall : ∀ w ∈ Metric.sphere z₀ p.radius.toReal,
      HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
        (Metric.eball z₀ p.radius) w := by
    intro w hw
    by_contra hwcont
    exact hnone ⟨w, hw, hwcont⟩
  exact not_hasAnalyticExtensionAroundClosedBall_of_radius_ne_top hpos htop z₀
    (hglue hall)

def CauchyBoundarySingularity {K : Set ℂ} (μ : MeasureTheory.Measure K)
    (S : ℝ) : Prop :=
  ∃ z₀ : ℂ, ∃ p : FormalMultilinearSeries ℂ ℂ ℂ, ∃ w : ℂ,
    S < ‖z₀‖ ∧ HasFPowerSeriesAt (cauchyTransform μ) p z₀ ∧
      ¬HasAnalyticContinuationAt (fun z => p.sum (z - z₀))
        (Metric.eball z₀ p.radius) w

theorem cauchyBoundarySingularity_of_boundaryContinuationGluing
    {K : Set ℂ} (hK : IsCompact K)
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsProbabilityMeasure μ]
    (R : ℝ) (hR : ∀ a ∈ K, ‖a‖ ≤ R)
    (hglue : ∀ (z₀ : ℂ) (p : FormalMultilinearSeries ℂ ℂ ℂ),
      R < ‖z₀‖ → HasFPowerSeriesAt (cauchyTransform μ) p z₀ →
      p.radius ≠ ⊤ → BoundaryContinuationGluing p z₀) :
    CauchyBoundarySingularity μ R := by
  obtain ⟨z₀, hz₀⟩ := NormedField.exists_lt_norm ℂ R
  obtain ⟨p, hp, htop⟩ :=
    exists_cauchyTransform_fpowerSeries_finite_radius hK μ R hR hz₀
  obtain ⟨w, _hw, hsingular⟩ :=
    exists_boundary_noncontinuation_of_gluing hp.radius_pos htop
      (hglue z₀ p hz₀ hp htop)
  exact ⟨z₀, p, w, hz₀, hp, hsingular⟩

theorem cauchyBoundarySingularity_of_compact_probability
    {K : Set ℂ} (hK : IsCompact K)
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsProbabilityMeasure μ]
    (R : ℝ) (hR : ∀ a ∈ K, ‖a‖ ≤ R) :
    CauchyBoundarySingularity μ R := by
  apply cauchyBoundarySingularity_of_boundaryContinuationGluing hK μ R hR
  intro z₀ p _hz₀ hp htop
  exact boundaryContinuationGluing_of_radius_ne_top hp.radius_pos htop

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory
open scoped ENNReal

noncomputable def truncatedLogEnergy {K : Set ℂ}
    (μ : ProbabilityMeasure K) (M : ℝ) : ℝ :=
  ∫ x : K × K, truncatedLogKernel M (x.1 : ℂ) (x.2 : ℂ) ∂μ.prod μ

theorem continuous_truncatedLogEnergy {K : Set ℂ} (hK : IsCompact K) (M : ℝ) :
    Continuous (fun μ : ProbabilityMeasure K => truncatedLogEnergy μ M) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : C(K × K, ℝ) :=
    ⟨fun x => truncatedLogKernel M (x.1 : ℂ) (x.2 : ℂ),
      (continuous_truncatedLogKernel M).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))⟩
  have hprod : Continuous (fun μ : ProbabilityMeasure K => μ.prod μ) :=
    ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)
  have hint : Continuous (fun ν : ProbabilityMeasure (K × K) => ∫ x, f x ∂ν) :=
    ProbabilityMeasure.continuous_integral_continuousMap f
  unfold truncatedLogEnergy
  change Continuous (fun μ : ProbabilityMeasure K => ∫ x, f x ∂(μ.prod μ : Measure (K × K)))
  exact hint.comp hprod

theorem antitone_truncatedLogEnergy_nat {K : Set ℂ} (hK : IsCompact K)
    (μ : ProbabilityMeasure K) :
    Antitone (fun n : ℕ => truncatedLogEnergy μ (n : ℝ)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont (r : ℝ) : Continuous (fun x : K × K =>
      truncatedLogKernel r (x.1 : ℂ) (x.2 : ℂ)) :=
    (continuous_truncatedLogKernel r).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  intro n m hnm
  unfold truncatedLogEnergy
  apply integral_mono
  · exact integrableOn_univ.mp <|
      (hcont (m : ℝ)).continuousOn.integrableOn_compact isCompact_univ
  · exact integrableOn_univ.mp <|
      (hcont (n : ℝ)).continuousOn.integrableOn_compact isCompact_univ
  · intro x
    exact antitone_truncatedLogKernel_nat (x.1 : ℂ) (x.2 : ℂ) hnm

noncomputable def logEnergy {K : Set ℂ} (μ : ProbabilityMeasure K) : EReal :=
  ⨅ n : ℕ, (truncatedLogEnergy μ (n : ℝ) : EReal)

def IsLogEquilibriumMeasure {K : Set ℂ} (μ : ProbabilityMeasure K) : Prop :=
  ∀ ν : ProbabilityMeasure K, logEnergy ν ≤ logEnergy μ

theorem logEnergy_le_truncatedLogEnergy {K : Set ℂ} (μ : ProbabilityMeasure K)
    (n : ℕ) :
    logEnergy μ ≤ (truncatedLogEnergy μ (n : ℝ) : EReal) := by
  exact iInf_le _ n

theorem upperSemicontinuous_logEnergy {K : Set ℂ} (hK : IsCompact K) :
    UpperSemicontinuous (logEnergy (K := K)) := by
  unfold logEnergy
  apply upperSemicontinuous_iInf
  intro n
  exact (continuous_coe_real_ereal.comp
    (continuous_truncatedLogEnergy hK (n : ℝ))).upperSemicontinuous

theorem exists_logEnergy_maximizer {K : Set ℂ} (hK : IsCompact K)
    (hKne : K.Nonempty) :
    ∃ μ : ProbabilityMeasure K, IsLogEquilibriumMeasure μ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : Inhabited K := ⟨⟨Classical.choose hKne, Classical.choose_spec hKne⟩⟩
  have hupper := (upperSemicontinuous_logEnergy hK).upperSemicontinuousOn Set.univ
  obtain ⟨μ, _hμ, hmax⟩ :=
    hupper.exists_isMaxOn Set.univ_nonempty isCompact_univ
  exact ⟨μ, fun ν => hmax (Set.mem_univ ν)⟩

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter
open scoped ENNReal

noncomputable def finUniformProbability (N : ℕ) [NeZero N] :
    ProbabilityMeasure (Fin N) :=
  ⟨(PMF.uniformOfFintype (Fin N)).toMeasure, inferInstance⟩

noncomputable def empiricalProbabilityMeasure {K : Set ℂ} {N : ℕ} [NeZero N]
    (a : Fin N → K) : ProbabilityMeasure K :=
  ⟨(finUniformProbability N : Measure (Fin N)).map a,
    (Measure.isProbabilityMeasure_map_iff
      (measurable_of_finite a).aemeasurable).2 inferInstance⟩

theorem integral_finUniformProbability (N : ℕ) [NeZero N] (f : Fin N → ℝ) :
    ∫ i, f i ∂(finUniformProbability N : Measure (Fin N)) =
      (N : ℝ)⁻¹ * ∑ i, f i := by
  change ∫ i, f i ∂(PMF.uniformOfFintype (Fin N)).toMeasure = _
  rw [PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp [smul_eq_mul, Finset.mul_sum]

theorem integral_empiricalProbabilityMeasure {K : Set ℂ} {N : ℕ} [NeZero N]
    (a : Fin N → K) (f : K → ℝ) (hf : Continuous f) :
    ∫ x, f x ∂(empiricalProbabilityMeasure a : Measure K) =
      (N : ℝ)⁻¹ * ∑ i, f (a i) := by
  unfold empiricalProbabilityMeasure
  change ∫ x, f x ∂((finUniformProbability N : Measure (Fin N)).map a) = _
  rw [integral_map (measurable_of_finite a).aemeasurable hf.aestronglyMeasurable]
  exact integral_finUniformProbability N (fun i => f (a i))

theorem truncatedLogEnergy_empiricalProbabilityMeasure
    {K : Set ℂ} (hK : IsCompact K) {N : ℕ} [NeZero N]
    (a : Fin N → K) (M : ℝ) :
    truncatedLogEnergy (empiricalProbabilityMeasure a) M =
      (N : ℝ)⁻¹ ^ 2 *
        ∑ i : Fin N, ∑ j : Fin N,
          truncatedLogKernel M (a i : ℂ) (a j : ℂ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let μ := empiricalProbabilityMeasure a
  let k : K × K → ℝ := fun x =>
    truncatedLogKernel M (x.1 : ℂ) (x.2 : ℂ)
  have hk : Continuous k :=
    (continuous_truncatedLogKernel M).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hkint : Integrable k ((μ : Measure K).prod (μ : Measure K)) :=
    integrableOn_univ.mp <| hk.continuousOn.integrableOn_compact isCompact_univ
  unfold truncatedLogEnergy
  change ∫ x : K × K, k x ∂((μ : Measure K).prod (μ : Measure K)) = _
  rw [integral_prod k hkint]
  dsimp only [k]
  have hinner (x : K) :
      ∫ y : K, truncatedLogKernel M (x : ℂ) (y : ℂ) ∂(μ : Measure K) =
        (N : ℝ)⁻¹ * ∑ j : Fin N,
          truncatedLogKernel M (x : ℂ) (a j : ℂ) := by
    exact integral_empiricalProbabilityMeasure a _ <|
      (continuous_truncatedLogKernel M).comp
        (continuous_const.prodMk continuous_subtype_val)
  simp_rw [hinner]
  have houter : Continuous (fun x : K =>
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        truncatedLogKernel M (x : ℂ) (a j : ℂ)) := by
    exact continuous_const.mul <| continuous_finsetSum Finset.univ fun j _ =>
      (continuous_truncatedLogKernel_left M (a j : ℂ)).comp continuous_subtype_val
  rw [integral_empiricalProbabilityMeasure a _ houter]
  rw [← Finset.mul_sum]
  ring

noncomputable def realDistanceProduct {K : Set ℂ} (n : ℕ)
    (a : Fin (n + 2) → K) : ℝ :=
  ∏ i : Fin (n + 2), ∏ j ∈ Finset.univ.filter (fun j => i < j),
    ‖(a i : ℂ) - (a j : ℂ)‖

theorem distanceProduct_eq_ofReal_realDistanceProduct
    {K : Set ℂ} (n : ℕ) (a : Fin (n + 2) → K) :
    distanceProduct n a = ENNReal.ofReal (realDistanceProduct n a) := by
  unfold distanceProduct realDistanceProduct
  rw [ENNReal.ofReal_prod_of_nonneg]
  · apply Finset.prod_congr rfl
    intro i _hi
    rw [ENNReal.ofReal_prod_of_nonneg]
    intro j _hj
    exact norm_nonneg _
  · intro i _hi
    exact Finset.prod_nonneg fun _ _ => norm_nonneg _

theorem continuous_realDistanceProduct_configuration
    {K : Set ℂ} (n : ℕ) :
    Continuous (fun a : Fin (n + 2) → K => realDistanceProduct n a) := by
  unfold realDistanceProduct
  apply continuous_finsetProd Finset.univ
  intro i _hi
  apply continuous_finsetProd (Finset.univ.filter fun j : Fin (n + 2) => i < j)
  intro j _hj
  exact ((continuous_subtype_val.comp (continuous_apply i)).sub
    (continuous_subtype_val.comp (continuous_apply j))).norm

theorem continuous_distanceProduct_configuration
    {K : Set ℂ} (n : ℕ) :
    Continuous (fun a : Fin (n + 2) → K => distanceProduct n a) := by
  simp_rw [distanceProduct_eq_ofReal_realDistanceProduct]
  exact ENNReal.continuous_ofReal.comp
    (continuous_realDistanceProduct_configuration n)

theorem continuous_finiteDiameter_objective
    {K : Set ℂ} (n : ℕ) :
    Continuous (fun a : Fin (n + 2) → K =>
      (distanceProduct n a) ^
        ((2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1)))) := by
  exact ENNReal.continuous_rpow_const.comp
    (continuous_distanceProduct_configuration n)

theorem exists_finiteDiameter_maximizer
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty) (n : ℕ) :
    ∃ a : Fin (n + 2) → K,
      finiteDiameter K n =
        (distanceProduct n a) ^
          ((2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : Inhabited K := ⟨⟨Classical.choose hKne, Classical.choose_spec hKne⟩⟩
  let f : (Fin (n + 2) → K) → ℝ≥0∞ := fun a =>
    (distanceProduct n a) ^
      ((2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1)))
  obtain ⟨a, _ha, hmax⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Fin (n + 2) → K))).exists_isMaxOn
      Set.univ_nonempty (continuous_finiteDiameter_objective n).continuousOn
  refine ⟨a, le_antisymm ?_ ?_⟩
  · unfold finiteDiameter
    exact iSup_le fun b => hmax (Set.mem_univ b)
  · unfold finiteDiameter
    exact le_iSup (fun b : Fin (n + 2) → K => f b) a

theorem exists_configuration_normalizedDistance_ge_one
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hdiam : 1 ≤ transfiniteDiameter K) (n : ℕ) :
    ∃ a : Fin (n + 2) → K,
      1 ≤ (distanceProduct n a) ^
        ((2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1))) := by
  obtain ⟨a, ha⟩ := exists_finiteDiameter_maximizer hK hKne n
  refine ⟨a, ?_⟩
  rw [← ha]
  exact hdiam.trans (transfiniteDiameter_le_finiteDiameter K n)

theorem one_le_distanceProduct_of_one_le_normalized
    {K : Set ℂ} {n : ℕ} {a : Fin (n + 2) → K}
    (h : 1 ≤ (distanceProduct n a) ^
      ((2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1)))) :
    1 ≤ distanceProduct n a := by
  by_contra hnot
  have hlt : distanceProduct n a < 1 := lt_of_not_ge hnot
  have hexp : 0 < (2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by positivity
  exact (not_lt_of_ge h) (ENNReal.rpow_lt_one hlt hexp)

theorem injective_of_one_le_distanceProduct
    {K : Set ℂ} {n : ℕ} {a : Fin (n + 2) → K}
    (h : 1 ≤ distanceProduct n a) : Function.Injective a := by
  intro i j haeq
  by_contra hij
  have hzero : distanceProduct n a = 0 := by
    unfold distanceProduct
    rcases lt_or_gt_of_ne hij with hijlt | hjilt
    · apply Finset.prod_eq_zero (i := i) (Finset.mem_univ i)
      apply Finset.prod_eq_zero (i := j)
      · simp [hijlt]
      · simp [haeq]
    · apply Finset.prod_eq_zero (i := j) (Finset.mem_univ j)
      apply Finset.prod_eq_zero (i := i)
      · simp [hjilt]
      · simp [haeq]
  rw [hzero] at h
  exact (not_le_of_gt (zero_lt_one : (0 : ℝ≥0∞) < 1)) h

noncomputable def configurationLogSum {K : Set ℂ} (n : ℕ)
    (a : Fin (n + 2) → K) : ℝ :=
  ∑ i : Fin (n + 2), ∑ j ∈ Finset.univ.filter (fun j => i < j),
    Real.log ‖(a i : ℂ) - (a j : ℂ)‖

theorem log_realDistanceProduct_eq_configurationLogSum
    {K : Set ℂ} {n : ℕ} {a : Fin (n + 2) → K}
    (ha : Function.Injective a) :
    Real.log (realDistanceProduct n a) = configurationLogSum n a := by
  unfold realDistanceProduct configurationLogSum
  rw [Real.log_prod]
  · congr with i
    rw [Real.log_prod]
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact norm_ne_zero_iff.mpr <| sub_ne_zero.mpr fun hcoe =>
      ha.ne hij.ne (Subtype.ext hcoe)
  · intro i _hi
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact norm_ne_zero_iff.mpr <| sub_ne_zero.mpr fun hcoe =>
      ha.ne hij.ne (Subtype.ext hcoe)

theorem configurationLogSum_nonneg_of_one_le_distanceProduct
    {K : Set ℂ} {n : ℕ} {a : Fin (n + 2) → K}
    (h : 1 ≤ distanceProduct n a) : 0 ≤ configurationLogSum n a := by
  have hreal : 1 ≤ realDistanceProduct n a := by
    rw [distanceProduct_eq_ofReal_realDistanceProduct, ENNReal.one_le_ofReal] at h
    exact h
  rw [← log_realDistanceProduct_eq_configurationLogSum
    (injective_of_one_le_distanceProduct h)]
  exact Real.log_nonneg hreal

theorem sum_pair_eq_sum_diag_add_two_mul_lt
    {N : ℕ} (f : Fin N → Fin N → ℝ)
    (hsymm : ∀ i j, f i j = f j i) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ i : Fin N, f i i) +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
  classical
  let s : Finset (Fin N) := Finset.univ
  let upper : Finset (Fin N × Fin N) :=
    (s ×ˢ s).filter fun p => p.1 < p.2
  let lower : Finset (Fin N × Fin N) :=
    (s ×ˢ s).filter fun p => p.2 < p.1
  have hoff : s.offDiag = upper ∪ lower := by
    ext p
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, Finset.mem_product, upper, lower, s]
    omega
  have hud : Disjoint upper lower := by
    rw [Finset.disjoint_left]
    intro p hpU hpL
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
      true_and, upper, lower, s] at hpU hpL
    exact (not_lt_of_ge hpU.le) hpL
  have hlower :
      (∑ p ∈ lower, f p.1 p.2) = ∑ p ∈ upper, f p.1 p.2 := by
    apply Finset.sum_equiv (Equiv.prodComm (Fin N) (Fin N))
    · intro p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self,
        true_and, upper, lower, s, Equiv.prodComm_apply]
      cases p
      rfl
    · intro p _hp
      exact hsymm p.1 p.2
  calc
    (∑ i : Fin N, ∑ j : Fin N, f i j) = ∑ p ∈ s ×ˢ s, f p.1 p.2 := by
      rw [Finset.sum_product']
    _ = ∑ p ∈ s.diag ∪ s.offDiag, f p.1 p.2 := by
      rw [Finset.diag_union_offDiag]
    _ = (∑ p ∈ s.diag, f p.1 p.2) + ∑ p ∈ s.offDiag, f p.1 p.2 := by
      rw [Finset.sum_union (Finset.disjoint_diag_offDiag s)]
    _ = (∑ i : Fin N, f i i) +
        ((∑ p ∈ upper, f p.1 p.2) + ∑ p ∈ lower, f p.1 p.2) := by
      rw [Finset.sum_diag, hoff, Finset.sum_union hud]
    _ = (∑ i : Fin N, f i i) + 2 * ∑ p ∈ upper, f p.1 p.2 := by
      rw [hlower]
      ring
    _ = (∑ i : Fin N, f i i) +
        2 * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j), f i j := by
      congr 1
      rw [Finset.sum_finset_product']
      intro p
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        upper, s]

@[simp]
theorem truncatedLogKernel_self (M : ℝ) (z : ℂ) :
    truncatedLogKernel M z z = -M := by
  unfold truncatedLogKernel
  rw [sub_self, norm_zero, max_eq_right (Real.exp_pos (-M)).le, Real.log_exp]

theorem log_norm_le_truncatedLogKernel_of_ne
    (M : ℝ) {z a : ℂ} (hza : z ≠ a) :
    Real.log ‖z - a‖ ≤ truncatedLogKernel M z a := by
  unfold truncatedLogKernel
  exact Real.log_le_log
    (norm_pos_iff.mpr (sub_ne_zero.mpr hza)) (le_max_left _ _)

theorem neg_mul_inv_card_le_truncatedLogEnergy_empirical
    {K : Set ℂ} (hK : IsCompact K) {n : ℕ}
    {a : Fin (n + 2) → K} (hprod : 1 ≤ distanceProduct n a) (M : ℝ) :
    -M * ((n : ℝ) + 2)⁻¹ ≤
      truncatedLogEnergy (empiricalProbabilityMeasure a) M := by
  have hN : (n : ℝ) + 2 ≠ 0 := by positivity
  have ha : Function.Injective a := injective_of_one_le_distanceProduct hprod
  have hlog : 0 ≤ configurationLogSum n a :=
    configurationLogSum_nonneg_of_one_le_distanceProduct hprod
  have hupper : configurationLogSum n a ≤
      ∑ i : Fin (n + 2), ∑ j ∈ Finset.univ.filter (fun j => i < j),
        truncatedLogKernel M (a i : ℂ) (a j : ℂ) := by
    unfold configurationLogSum
    apply Finset.sum_le_sum
    intro i _hi
    apply Finset.sum_le_sum
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    apply log_norm_le_truncatedLogKernel_of_ne
    intro hcoe
    exact ha.ne hij.ne (Subtype.ext hcoe)
  have hpair :
      (∑ i : Fin (n + 2), ∑ j : Fin (n + 2),
        truncatedLogKernel M (a i : ℂ) (a j : ℂ)) =
        (n + 2 : ℝ) * (-M) +
          2 * ∑ i : Fin (n + 2),
            ∑ j ∈ Finset.univ.filter (fun j => i < j),
              truncatedLogKernel M (a i : ℂ) (a j : ℂ) := by
    rw [sum_pair_eq_sum_diag_add_two_mul_lt]
    · simp
    · intro i j
      unfold truncatedLogKernel
      rw [norm_sub_rev]
  rw [truncatedLogEnergy_empiricalProbabilityMeasure hK a M, hpair]
  have hsum : 0 ≤ ∑ i : Fin (n + 2),
      ∑ j ∈ Finset.univ.filter (fun j => i < j),
        truncatedLogKernel M (a i : ℂ) (a j : ℂ) := hlog.trans hupper
  have hcalc : -M * ((n : ℝ) + 2)⁻¹ ≤
      ((n : ℝ) + 2)⁻¹ ^ 2 * (((n : ℝ) + 2) * -M +
        2 * ∑ i : Fin (n + 2),
          ∑ j ∈ Finset.univ.filter (fun j => i < j),
            truncatedLogKernel M (a i : ℂ) (a j : ℂ)) := by
    calc
      -M * ((n : ℝ) + 2)⁻¹ =
          ((n : ℝ) + 2)⁻¹ ^ 2 * (((n : ℝ) + 2) * -M) := by
        field_simp
      _ ≤ ((n : ℝ) + 2)⁻¹ ^ 2 * (((n : ℝ) + 2) * -M + 2 * _) := by
        gcongr
        nlinarith
  simpa only [Nat.cast_add, Nat.cast_ofNat] using hcalc

theorem exists_probabilityMeasure_nonnegative_truncatedLogEnergy
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hdiam : 1 ≤ transfiniteDiameter K) :
    ∃ μ : ProbabilityMeasure K,
      ∀ M : ℝ, 0 ≤ truncatedLogEnergy μ M := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : Inhabited K := ⟨⟨Classical.choose hKne, Classical.choose_spec hKne⟩⟩
  choose a ha using fun n =>
    exists_configuration_normalizedDistance_ge_one hK hKne hdiam n
  have hprod (n : ℕ) : 1 ≤ distanceProduct n (a n) :=
    one_le_distanceProduct_of_one_le_normalized (ha n)
  let μseq : ℕ → ProbabilityMeasure K := fun n => empiricalProbabilityMeasure (a n)
  obtain ⟨μ, _hμ, φ, hφ, hlim⟩ :=
    isSeqCompact_univ (x := μseq) (fun n => Set.mem_univ (μseq n))
  refine ⟨μ, fun M => ?_⟩
  have hden : Tendsto (fun k => (φ k : ℝ) + 2) atTop atTop :=
    tendsto_atTop_add_const_right atTop 2
      (tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop)
  have hinv : Tendsto (fun k => ((φ k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hden
  have hleft : Tendsto (fun k => -M * ((φ k : ℝ) + 2)⁻¹) atTop (𝓝 0) := by
    simpa using hinv.const_mul (-M)
  have henergy : Tendsto
      (fun k => truncatedLogEnergy (μseq (φ k)) M) atTop
      (𝓝 (truncatedLogEnergy μ M)) := by
    simpa [Function.comp_def] using
      (continuous_truncatedLogEnergy hK M).continuousAt.tendsto.comp hlim
  exact le_of_tendsto_of_tendsto' hleft henergy fun k => by
    exact neg_mul_inv_card_le_truncatedLogEnergy_empirical
      hK (hprod (φ k)) M

theorem exists_probabilityMeasure_nonnegative_logEnergy
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hdiam : 1 ≤ transfiniteDiameter K) :
    ∃ μ : ProbabilityMeasure K, 0 ≤ logEnergy μ := by
  obtain ⟨μ, hμ⟩ :=
    exists_probabilityMeasure_nonnegative_truncatedLogEnergy hK hKne hdiam
  refine ⟨μ, ?_⟩
  unfold logEnergy
  apply le_iInf
  intro n
  exact EReal.coe_nonneg.mpr (hμ n)

theorem exists_logEquilibriumMeasure_nonnegative_energy
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hdiam : 1 ≤ transfiniteDiameter K) :
    ∃ μ : ProbabilityMeasure K,
      IsLogEquilibriumMeasure μ ∧ 0 ≤ logEnergy μ := by
  obtain ⟨ν, hν⟩ :=
    exists_probabilityMeasure_nonnegative_logEnergy hK hKne hdiam
  obtain ⟨μ, hμ⟩ := exists_logEnergy_maximizer hK hKne
  exact ⟨μ, hμ, hν.trans (hμ ν)⟩

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter
open scoped ENNReal

theorem exists_uniform_upper_bound_truncatedLogKernel
    {K : Set ℂ} (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 0 ≤ M → ∀ x y : K,
      truncatedLogKernel M (x : ℂ) (y : ℂ) ≤ C := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K × K → ℝ := fun p =>
    truncatedLogKernel 0 (p.1 : ℂ) (p.2 : ℂ)
  have hf : Continuous f :=
    (continuous_truncatedLogKernel 0).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  obtain ⟨B, hB⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (K × K))).exists_bound_of_continuousOn
      hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro M hM x y
  have hM0 : truncatedLogKernel M (x : ℂ) (y : ℂ) ≤
      truncatedLogKernel 0 (x : ℂ) (y : ℂ) := by
    unfold truncatedLogKernel
    apply Real.log_le_log
    · exact lt_of_lt_of_le (Real.exp_pos (-M)) (le_max_right _ _)
    · apply max_le_max_left
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hM)
  calc
    truncatedLogKernel M (x : ℂ) (y : ℂ) ≤ f (x, y) := hM0
    _ ≤ |f (x, y)| := le_abs_self _
    _ ≤ B := by
      simpa only [Real.norm_eq_abs] using hB (x, y) (Set.mem_univ _)
    _ ≤ max B 0 := le_max_left _ _

theorem truncatedLogEnergy_le_of_atom
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (a : K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 0 ≤ M →
      truncatedLogEnergy μ M ≤
        C - (M + C) * (μ.toMeasure.real {a}) ^ 2 := by
  obtain ⟨C, hC, hupper⟩ :=
    exists_uniform_upper_bound_truncatedLogKernel hK
  refine ⟨C, hC, ?_⟩
  intro M hM
  let ν : ProbabilityMeasure (K × K) := μ.prod μ
  let S : Set (K × K) := {a} ×ˢ {a}
  let f : K × K → ℝ := fun p =>
    truncatedLogKernel M (p.1 : ℂ) (p.2 : ℂ)
  have hS : MeasurableSet S :=
    (measurableSet_singleton a).prod (measurableSet_singleton a)
  have hfcont : Continuous f :=
    (continuous_truncatedLogKernel M).comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hfint : Integrable f (ν : Measure (K × K)) := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact integrableOn_univ.mp <|
      hfcont.continuousOn.integrableOn_compact isCompact_univ
  have hSon : EqOn f (fun _ => -M) S := by
    intro p hp
    have hpa : p.1 = a := (Set.mem_prod.mp hp).1
    have hpb : p.2 = a := (Set.mem_prod.mp hp).2
    simp only [f, hpa, hpb, truncatedLogKernel_self]
  have hSint : ∫ p in S, f p ∂(ν : Measure (K × K)) =
      -M * (ν : Measure (K × K)).real S := by
    rw [setIntegral_congr_fun hS hSon, setIntegral_const]
    simp only [smul_eq_mul]
    ring
  have hcomp : ∫ p in Sᶜ, f p ∂(ν : Measure (K × K)) ≤
      C * (ν : Measure (K × K)).real Sᶜ := by
    calc
      ∫ p in Sᶜ, f p ∂(ν : Measure (K × K)) ≤
          ∫ _p in Sᶜ, C ∂(ν : Measure (K × K)) := by
        apply setIntegral_mono hfint.integrableOn integrableOn_const
        intro p
        exact hupper M hM p.1 p.2
      _ = C * (ν : Measure (K × K)).real Sᶜ := by
        rw [setIntegral_const]
        simp only [smul_eq_mul]
        ring
  have hsplit : truncatedLogEnergy μ M =
      ∫ p in S, f p ∂(ν : Measure (K × K)) +
        ∫ p in Sᶜ, f p ∂(ν : Measure (K × K)) := by
    unfold truncatedLogEnergy
    change ∫ p, f p ∂(ν : Measure (K × K)) = _
    exact (integral_add_compl hS hfint).symm
  rw [hsplit, hSint]
  calc
    -M * (ν : Measure (K × K)).real S +
        ∫ p in Sᶜ, f p ∂(ν : Measure (K × K)) ≤
        -M * (ν : Measure (K × K)).real S +
          C * (ν : Measure (K × K)).real Sᶜ :=
            add_le_add (le_refl _) hcomp
    _ = C - (M + C) * (μ.toMeasure.real {a}) ^ 2 := by
      have hprod : (ν : Measure (K × K)).real S =
          μ.toMeasure.real {a} * μ.toMeasure.real {a} := by
        exact measureReal_prod_prod {a} {a}
      have hcompl : (ν : Measure (K × K)).real Sᶜ =
          1 - (ν : Measure (K × K)).real S := by
        rw [measureReal_compl hS, probReal_univ]
      rw [hcompl, hprod]
      ring

theorem noAtoms_of_nonnegative_logEnergy
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (henergy : 0 ≤ logEnergy μ) :
    ∀ a : K, μ.toMeasure {a} = 0 := by
  intro a
  by_contra ha
  have hc : 0 < μ.toMeasure.real {a} :=
    ENNReal.toReal_pos ha (measure_ne_top _ _)
  obtain ⟨C, hC, hbound⟩ := truncatedLogEnergy_le_of_atom hK μ a
  obtain ⟨n, hn⟩ := exists_nat_gt (C / (μ.toMeasure.real {a}) ^ 2)
  have hnreal : C / (μ.toMeasure.real {a}) ^ 2 < (n : ℝ) := hn
  have hneg : C - ((n : ℝ) + C) * (μ.toMeasure.real {a}) ^ 2 < 0 := by
    have hc2 : 0 < (μ.toMeasure.real {a}) ^ 2 := sq_pos_of_pos hc
    have hmain : C < (n : ℝ) * (μ.toMeasure.real {a}) ^ 2 := by
      rwa [div_lt_iff₀ hc2] at hnreal
    nlinarith [hC, sq_nonneg (μ.toMeasure.real {a})]
  have hnonneg : 0 ≤ truncatedLogEnergy μ (n : ℝ) := by
    have hle := logEnergy_le_truncatedLogEnergy μ n
    exact EReal.coe_nonneg.mp (henergy.trans hle)
  exact (not_lt_of_ge hnonneg) ((hbound n (Nat.cast_nonneg n)).trans_lt hneg)

theorem nullSingletonClass_of_nonnegative_logEnergy
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (henergy : 0 ≤ logEnergy μ) : NullSingletonClass μ.toMeasure :=
  ⟨noAtoms_of_nonnegative_logEnergy hK μ henergy⟩

theorem exists_nonatomic_logEquilibriumMeasure_nonnegative_energy
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hdiam : 1 ≤ transfiniteDiameter K) :
    ∃ μ : ProbabilityMeasure K,
      IsLogEquilibriumMeasure μ ∧ 0 ≤ logEnergy μ ∧
        NullSingletonClass μ.toMeasure := by
  obtain ⟨μ, hmax, henergy⟩ :=
    exists_logEquilibriumMeasure_nonnegative_energy hK hKne hdiam
  exact ⟨μ, hmax, henergy,
    nullSingletonClass_of_nonnegative_logEnergy hK μ henergy⟩

theorem measure_pairDiagonal_eq_zero
    {K : Set ℂ} (μ : Measure K) [IsFiniteMeasure μ]
    [NullSingletonClass μ] :
    μ.prod μ {p : K × K | p.1 = p.2} = 0 := by
  let D : Set (K × K) := {p | p.1 = p.2}
  have hD : MeasurableSet D :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  apply Measure.measure_prod_null_of_ae_null hD
  filter_upwards with x
  have hsection : Prod.mk x ⁻¹' D = {x} := by
    ext y
    simp only [Set.mem_preimage, D, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    exact eq_comm
  rw [hsection]
  exact measure_singleton x

theorem integrable_logKernel_prod_of_nonnegative_logEnergy
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (henergy : 0 ≤ logEnergy μ) :
    Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.prod μ : Measure (K × K)) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let _ : NullSingletonClass μ.toMeasure :=
    nullSingletonClass_of_nonnegative_logEnergy hK μ henergy
  let ν : ProbabilityMeasure (K × K) := μ.prod μ
  let D : Set (K × K) := {p | p.1 = p.2}
  have hDzero : (ν : Measure (K × K)) D = 0 := by
    change μ.toMeasure.prod μ.toMeasure {p : K × K | p.1 = p.2} = 0
    exact measure_pairDiagonal_eq_zero μ.toMeasure
  have hne : ∀ᵐ p : K × K ∂(ν : Measure (K × K)), p.1 ≠ p.2 := by
    rw [ae_iff]
    simpa only [not_ne_iff] using hDzero
  obtain ⟨C, hC, hupper⟩ :=
    exists_uniform_upper_bound_truncatedLogKernel hK
  let f : ℕ → K × K → ℝ := fun n p =>
    truncatedLogKernel (n : ℝ) (p.1 : ℂ) (p.2 : ℂ)
  let g : ℕ → K × K → ℝ≥0∞ := fun n p => ENNReal.ofReal (C - f n p)
  let G : K × K → ℝ≥0∞ := fun p =>
    ENNReal.ofReal (C - Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
  have hfint (n : ℕ) : Integrable (f n) (ν : Measure (K × K)) := by
    exact integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel (n : ℝ)).comp
        ((continuous_subtype_val.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))).continuousOn.integrableOn_compact
            isCompact_univ
  have hgmeas (n : ℕ) : AEMeasurable (g n) (ν : Measure (K × K)) := by
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (AEMeasurable.const_sub (hfint n).aestronglyMeasurable.aemeasurable C)
  have hgmono : ∀ᵐ p : K × K ∂(ν : Measure (K × K)),
      Monotone (fun n => g n p) := by
    filter_upwards with p
    intro n m hnm
    apply ENNReal.ofReal_mono
    have hfanti := antitone_truncatedLogKernel_nat
      (p.1 : ℂ) (p.2 : ℂ) hnm
    dsimp only [g, f]
    linarith
  have hgtend : ∀ᵐ p : K × K ∂(ν : Measure (K × K)),
      Tendsto (fun n => g n p) atTop (𝓝 (G p)) := by
    filter_upwards [hne] with p hp
    have hpcoe : (p.1 : ℂ) ≠ (p.2 : ℂ) := fun h => hp (Subtype.ext h)
    dsimp only [g, G, f]
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp
      (tendsto_const_nhds.sub (tendsto_truncatedLogKernel_nat hpcoe))
  have hlim : Tendsto
      (fun n => ∫⁻ p, g n p ∂(ν : Measure (K × K))) atTop
      (𝓝 (∫⁻ p, G p ∂(ν : Measure (K × K)))) :=
    lintegral_tendsto_of_tendsto_of_monotone hgmeas hgmono hgtend
  have hlintegral (n : ℕ) :
      ∫⁻ p, g n p ∂(ν : Measure (K × K)) =
        ENNReal.ofReal (C - truncatedLogEnergy μ (n : ℝ)) := by
    have hnonneg : ∀ p, 0 ≤ C - f n p := fun p =>
      sub_nonneg.mpr (hupper n (Nat.cast_nonneg n) p.1 p.2)
    have hgint : Integrable (fun p => C - f n p) (ν : Measure (K × K)) :=
      (integrable_const C).sub (hfint n)
    rw [← ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hnonneg)]
    congr 1
    rw [integral_sub (integrable_const C) (hfint n), integral_const]
    simp only [probReal_univ, one_smul]
    rfl
  have hbound (n : ℕ) :
      ∫⁻ p, g n p ∂(ν : Measure (K × K)) ≤ ENNReal.ofReal C := by
    rw [hlintegral]
    apply ENNReal.ofReal_mono
    have hnonneg : 0 ≤ truncatedLogEnergy μ (n : ℝ) :=
      EReal.coe_nonneg.mp (henergy.trans (logEnergy_le_truncatedLogEnergy μ n))
    linarith
  have hGfinite : ∫⁻ p, G p ∂(ν : Measure (K × K)) < ∞ :=
    (le_of_tendsto' hlim hbound).trans_lt ENNReal.ofReal_lt_top
  let gr : K × K → ℝ := fun p =>
    C - Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
  have hgrnonneg : ∀ p, 0 ≤ gr p := by
    intro p
    by_cases hp : p.1 = p.2
    · simp [gr, hp, hC]
    · have hpcoe : (p.1 : ℂ) ≠ (p.2 : ℂ) := fun h => hp (Subtype.ext h)
      have hlimit : Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖ ≤ C :=
        le_of_tendsto' (tendsto_truncatedLogKernel_nat hpcoe)
          (fun n => hupper n (Nat.cast_nonneg n) p.1 p.2)
      exact sub_nonneg.mpr hlimit
  have hgrmeas : AEStronglyMeasurable gr (ν : Measure (K × K)) := by
    have hGaemeas : AEMeasurable G (ν : Measure (K × K)) :=
      ENNReal.aemeasurable_of_tendsto hgmeas hgtend
    apply hGaemeas.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards with p
    exact ENNReal.toReal_ofReal (hgrnonneg p)
  have hgrfinite : HasFiniteIntegral gr (ν : Measure (K × K)) := by
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun p => ‖gr p‖ₑ) = G := by
      funext p
      rw [Real.enorm_of_nonneg (hgrnonneg p)]
    rw [heq]
    exact hGfinite
  have hgrint : Integrable gr (ν : Measure (K × K)) := ⟨hgrmeas, hgrfinite⟩
  have hrecover : (fun p : K × K =>
      Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖) = fun p => C - gr p := by
    funext p
    dsimp only [gr]
    ring
  rw [hrecover]
  exact (integrable_const C).sub hgrint

theorem logEnergy_eq_coe_integral_logKernel_of_integrable
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    [NullSingletonClass μ.toMeasure]
    (hint : Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.prod μ : Measure (K × K))) :
    logEnergy μ =
      (∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.prod μ : Measure (K × K)) : ℝ) := by
  have hdiag : ∀ᵐ p : K × K ∂(μ.prod μ : Measure (K × K)), p.1 ≠ p.2 := by
    have hz : (μ.prod μ : Measure (K × K))
        {p : K × K | p.1 = p.2} = 0 := by
      rw [MeasureTheory.ProbabilityMeasure.toMeasure_prod]
      exact measure_pairDiagonal_eq_zero μ.toMeasure
    rw [ae_iff]
    simpa only [not_ne_iff] using hz
  have hreal : Tendsto
      (fun n : ℕ => truncatedLogEnergy μ (n : ℝ)) atTop
      (𝓝 (∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.prod μ : Measure (K × K)))) := by
    unfold truncatedLogEnergy
    apply integral_tendsto_of_tendsto_of_antitone
    · intro n
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      exact integrableOn_univ.mp <|
        ((continuous_truncatedLogKernel (n : ℝ)).comp
          ((continuous_subtype_val.comp continuous_fst).prodMk
            (continuous_subtype_val.comp continuous_snd))).continuousOn.integrableOn_compact
              isCompact_univ
    · exact hint
    · filter_upwards with p
      exact antitone_truncatedLogKernel_nat (p.1 : ℂ) (p.2 : ℂ)
    · filter_upwards [hdiag] with p hp
      exact tendsto_truncatedLogKernel_nat fun h => hp (Subtype.ext h)
  have hereal : Tendsto
      (fun n : ℕ => (truncatedLogEnergy μ (n : ℝ) : EReal)) atTop
      (𝓝 (logEnergy μ)) := by
    unfold logEnergy
    exact tendsto_atTop_iInf fun n m hnm =>
      EReal.coe_le_coe_iff.mpr (antitone_truncatedLogEnergy_nat hK μ hnm)
  have hcoereal : Tendsto
      (fun n : ℕ => (truncatedLogEnergy μ (n : ℝ) : EReal)) atTop
      (𝓝 ((∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.prod μ : Measure (K × K)) : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  exact tendsto_nhds_unique hcoereal hereal |>.symm

theorem logEnergy_eq_coe_integral_logKernel
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (henergy : 0 ≤ logEnergy μ) :
    logEnergy μ =
      (∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.prod μ : Measure (K × K)) : ℝ) := by
  let _ : NullSingletonClass μ.toMeasure :=
    nullSingletonClass_of_nonnegative_logEnergy hK μ henergy
  exact logEnergy_eq_coe_integral_logKernel_of_integrable hK μ
    (integrable_logKernel_prod_of_nonnegative_logEnergy hK μ henergy)

theorem integrable_logPotential_on_support_of_nonnegative_logEnergy
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (henergy : 0 ≤ logEnergy μ) :
    Integrable (fun x : K => logPotential μ.toMeasure (x : ℂ)) μ.toMeasure := by
  have hpair := integrable_logKernel_prod_of_nonnegative_logEnergy hK μ henergy
  have hsections := hpair.integral_prod_left
  unfold logPotential
  exact hsections

theorem integral_logPotential_eq_logEnergy_toReal
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (henergy : 0 ≤ logEnergy μ) :
    ∫ x : K, logPotential μ.toMeasure (x : ℂ) ∂μ.toMeasure =
      (logEnergy μ).toReal := by
  let f : K × K → ℝ := fun p =>
    Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
  have hpair : Integrable f (μ.toMeasure.prod μ.toMeasure) := by
    simpa only [MeasureTheory.ProbabilityMeasure.toMeasure_prod] using
      integrable_logKernel_prod_of_nonnegative_logEnergy hK μ henergy
  have hfubini :
      ∫ p, f p ∂(μ.toMeasure.prod μ.toMeasure) =
        ∫ x : K, ∫ a : K, f (x, a) ∂μ.toMeasure ∂μ.toMeasure :=
    integral_prod f hpair
  have henergyReal :
      (logEnergy μ).toReal = ∫ p, f p ∂(μ.toMeasure.prod μ.toMeasure) := by
    have h := congrArg EReal.toReal
      (logEnergy_eq_coe_integral_logKernel hK μ henergy)
    simpa only [EReal.toReal_coe, MeasureTheory.ProbabilityMeasure.toMeasure_prod,
      f] using h
  unfold logPotential
  exact hfubini.symm.trans henergyReal.symm

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter
open scoped ENNReal

noncomputable def logPotentialE {K : Set ℂ} (μ : Measure K) (z : ℂ) : EReal :=
  ⨅ n : ℕ, (truncatedLogPotential μ (n : ℝ) z : EReal)

theorem upperSemicontinuous_logPotentialE
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ] :
    UpperSemicontinuous (logPotentialE μ) := by
  unfold logPotentialE
  apply upperSemicontinuous_iInf
  intro n
  exact (continuous_coe_real_ereal.comp
    (continuous_truncatedLogPotential hK μ (n : ℝ))).upperSemicontinuous

theorem logPotentialE_le_truncatedLogPotential
    {K : Set ℂ} (μ : Measure K) (z : ℂ) (n : ℕ) :
    logPotentialE μ z ≤ (truncatedLogPotential μ (n : ℝ) z : EReal) :=
  iInf_le _ n

theorem exists_uniform_upper_bound_truncatedLogKernel_fixed
    {K : Set ℂ} (hK : IsCompact K) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 0 ≤ M → ∀ a : K,
      truncatedLogKernel M z (a : ℂ) ≤ C := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let f : K → ℝ := fun a => truncatedLogKernel 0 z (a : ℂ)
  have hf : Continuous f :=
    (continuous_truncatedLogKernel 0).comp
      (continuous_const.prodMk continuous_subtype_val)
  obtain ⟨B, hB⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set K)).exists_bound_of_continuousOn
      hf.continuousOn
  refine ⟨max B 0, le_max_right _ _, ?_⟩
  intro M hM a
  have hM0 : truncatedLogKernel M z (a : ℂ) ≤
      truncatedLogKernel 0 z (a : ℂ) := by
    unfold truncatedLogKernel
    apply Real.log_le_log
    · exact lt_of_lt_of_le (Real.exp_pos (-M)) (le_max_right _ _)
    · apply max_le_max_left
      simpa using Real.exp_le_exp.mpr (neg_nonpos.mpr hM)
  calc
    truncatedLogKernel M z (a : ℂ) ≤ f a := hM0
    _ ≤ |f a| := le_abs_self _
    _ ≤ B := by
      simpa only [Real.norm_eq_abs] using hB a (Set.mem_univ a)
    _ ≤ max B 0 := le_max_left _ _

theorem truncatedLogPotential_le_of_pointMass
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K) (z : ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (M : ℝ), 0 ≤ M →
      truncatedLogPotential μ.toMeasure M z ≤
        C - (M + C) * μ.toMeasure.real {a : K | (a : ℂ) = z} := by
  obtain ⟨C, hC, hupper⟩ :=
    exists_uniform_upper_bound_truncatedLogKernel_fixed hK z
  refine ⟨C, hC, ?_⟩
  intro M hM
  let S : Set K := {a | (a : ℂ) = z}
  let f : K → ℝ := fun a => truncatedLogKernel M z (a : ℂ)
  have hS : MeasurableSet S :=
    measurableSet_singleton z |>.preimage continuous_subtype_val.measurable
  have hfcont : Continuous f :=
    (continuous_truncatedLogKernel M).comp
      (continuous_const.prodMk continuous_subtype_val)
  have hfint : Integrable f μ.toMeasure := by
    let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
    exact integrableOn_univ.mp <|
      hfcont.continuousOn.integrableOn_compact isCompact_univ
  have hSon : EqOn f (fun _ => -M) S := by
    intro a ha
    have haz : (a : ℂ) = z := ha
    simp only [f, haz, truncatedLogKernel_self]
  have hSint : ∫ a in S, f a ∂μ.toMeasure =
      -M * μ.toMeasure.real S := by
    rw [setIntegral_congr_fun hS hSon, setIntegral_const]
    simp only [smul_eq_mul]
    ring
  have hcomp : ∫ a in Sᶜ, f a ∂μ.toMeasure ≤
      C * μ.toMeasure.real Sᶜ := by
    calc
      ∫ a in Sᶜ, f a ∂μ.toMeasure ≤
          ∫ _a in Sᶜ, C ∂μ.toMeasure := by
        apply setIntegral_mono hfint.integrableOn integrableOn_const
        intro a
        exact hupper M hM a
      _ = C * μ.toMeasure.real Sᶜ := by
        rw [setIntegral_const]
        simp only [smul_eq_mul]
        ring
  have hsplit : truncatedLogPotential μ.toMeasure M z =
      ∫ a in S, f a ∂μ.toMeasure + ∫ a in Sᶜ, f a ∂μ.toMeasure := by
    unfold truncatedLogPotential
    change ∫ a, f a ∂μ.toMeasure = _
    exact (integral_add_compl hS hfint).symm
  rw [hsplit, hSint]
  calc
    -M * μ.toMeasure.real S + ∫ a in Sᶜ, f a ∂μ.toMeasure ≤
        -M * μ.toMeasure.real S + C * μ.toMeasure.real Sᶜ :=
      add_le_add (le_refl _) hcomp
    _ = C - (M + C) * μ.toMeasure.real {a : K | (a : ℂ) = z} := by
      have hcompl : μ.toMeasure.real Sᶜ = 1 - μ.toMeasure.real S := by
        rw [measureReal_compl hS, probReal_univ]
      rw [hcompl]
      dsimp only [S]
      ring

theorem measure_coe_eq_zero_of_le_logPotentialE
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (z : ℂ) (b : ℝ) (hlower : (b : EReal) ≤ logPotentialE μ.toMeasure z) :
    μ.toMeasure {a : K | (a : ℂ) = z} = 0 := by
  by_contra hz
  have hm : 0 < μ.toMeasure.real {a : K | (a : ℂ) = z} :=
    ENNReal.toReal_pos hz (measure_ne_top _ _)
  obtain ⟨C, hC, hbound⟩ := truncatedLogPotential_le_of_pointMass hK μ z
  obtain ⟨n, hn⟩ := exists_nat_gt ((C - b) /
    μ.toMeasure.real {a : K | (a : ℂ) = z} - C)
  have hlt : C - ((n : ℝ) + C) *
      μ.toMeasure.real {a : K | (a : ℂ) = z} < b := by
    have hn' : (C - b) /
        μ.toMeasure.real {a : K | (a : ℂ) = z} - C < (n : ℝ) := hn
    have hadd : (C - b) /
        μ.toMeasure.real {a : K | (a : ℂ) = z} < (n : ℝ) + C := by
      linarith
    have hmain := (div_lt_iff₀ hm).mp hadd
    linarith
  have hl : b ≤ truncatedLogPotential μ.toMeasure (n : ℝ) z :=
    EReal.coe_le_coe_iff.mp <|
      hlower.trans (logPotentialE_le_truncatedLogPotential μ.toMeasure z n)
  exact (not_lt_of_ge hl) ((hbound n (Nat.cast_nonneg n)).trans_lt hlt)

theorem integrable_logKernel_of_le_logPotentialE
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (z : ℂ) (b : ℝ) (hlower : (b : EReal) ≤ logPotentialE μ.toMeasure z) :
    Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ.toMeasure := by
  have hdiagzero := measure_coe_eq_zero_of_le_logPotentialE hK μ z b hlower
  have hne : ∀ᵐ a : K ∂μ.toMeasure, (a : ℂ) ≠ z := by
    rw [ae_iff]
    simpa only [not_ne_iff] using hdiagzero
  obtain ⟨C, hC, hupper⟩ :=
    exists_uniform_upper_bound_truncatedLogKernel_fixed hK z
  let f : ℕ → K → ℝ := fun n a =>
    truncatedLogKernel (n : ℝ) z (a : ℂ)
  let g : ℕ → K → ℝ≥0∞ := fun n a => ENNReal.ofReal (C - f n a)
  let G : K → ℝ≥0∞ := fun a =>
    ENNReal.ofReal (C - Real.log ‖z - (a : ℂ)‖)
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfint (n : ℕ) : Integrable (f n) μ.toMeasure :=
    integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel (n : ℝ)).comp
        (continuous_const.prodMk continuous_subtype_val)).continuousOn.integrableOn_compact
          isCompact_univ
  have hgmeas (n : ℕ) : AEMeasurable (g n) μ.toMeasure := by
    exact ENNReal.continuous_ofReal.measurable.comp_aemeasurable
      (AEMeasurable.const_sub (hfint n).aestronglyMeasurable.aemeasurable C)
  have hgmono : ∀ᵐ a : K ∂μ.toMeasure, Monotone (fun n => g n a) := by
    filter_upwards with a
    intro n m hnm
    apply ENNReal.ofReal_mono
    have hfanti := antitone_truncatedLogKernel_nat z (a : ℂ) hnm
    dsimp only [g, f]
    linarith
  have hgtend : ∀ᵐ a : K ∂μ.toMeasure,
      Tendsto (fun n => g n a) atTop (𝓝 (G a)) := by
    filter_upwards [hne] with a ha
    dsimp only [g, G, f]
    exact ENNReal.continuous_ofReal.tendsto _ |>.comp
      (tendsto_const_nhds.sub (tendsto_truncatedLogKernel_nat (Ne.symm ha)))
  have hlim : Tendsto (fun n => ∫⁻ a, g n a ∂μ.toMeasure) atTop
      (𝓝 (∫⁻ a, G a ∂μ.toMeasure)) :=
    lintegral_tendsto_of_tendsto_of_monotone hgmeas hgmono hgtend
  have hlintegral (n : ℕ) :
      ∫⁻ a, g n a ∂μ.toMeasure =
        ENNReal.ofReal (C - truncatedLogPotential μ.toMeasure (n : ℝ) z) := by
    have hnonneg : ∀ a, 0 ≤ C - f n a := fun a =>
      sub_nonneg.mpr (hupper n (Nat.cast_nonneg n) a)
    have hgint : Integrable (fun a => C - f n a) μ.toMeasure :=
      (integrable_const C).sub (hfint n)
    rw [← ofReal_integral_eq_lintegral_ofReal hgint (ae_of_all _ hnonneg)]
    congr 1
    rw [integral_sub (integrable_const C) (hfint n), integral_const]
    simp only [probReal_univ, one_smul]
    rfl
  have hbound (n : ℕ) :
      ∫⁻ a, g n a ∂μ.toMeasure ≤ ENNReal.ofReal (C - b) := by
    rw [hlintegral]
    apply ENNReal.ofReal_mono
    have hl : b ≤ truncatedLogPotential μ.toMeasure (n : ℝ) z :=
      EReal.coe_le_coe_iff.mp <|
        hlower.trans (logPotentialE_le_truncatedLogPotential μ.toMeasure z n)
    linarith
  have hGfinite : ∫⁻ a, G a ∂μ.toMeasure < ∞ :=
    (le_of_tendsto' hlim hbound).trans_lt ENNReal.ofReal_lt_top
  let gr : K → ℝ := fun a => C - Real.log ‖z - (a : ℂ)‖
  have hgrnonneg : ∀ a, 0 ≤ gr a := by
    intro a
    by_cases ha : (a : ℂ) = z
    · simp [gr, ha, hC]
    · have hlimit : Real.log ‖z - (a : ℂ)‖ ≤ C :=
        le_of_tendsto' (tendsto_truncatedLogKernel_nat (Ne.symm ha))
          (fun n => hupper n (Nat.cast_nonneg n) a)
      exact sub_nonneg.mpr hlimit
  have hgrmeas : AEStronglyMeasurable gr μ.toMeasure := by
    have hGaemeas : AEMeasurable G μ.toMeasure :=
      ENNReal.aemeasurable_of_tendsto hgmeas hgtend
    apply hGaemeas.ennreal_toReal.aestronglyMeasurable.congr
    filter_upwards with a
    exact ENNReal.toReal_ofReal (hgrnonneg a)
  have hgrfinite : HasFiniteIntegral gr μ.toMeasure := by
    rw [hasFiniteIntegral_iff_enorm]
    have heq : (fun a => ‖gr a‖ₑ) = G := by
      funext a
      rw [Real.enorm_of_nonneg (hgrnonneg a)]
    rw [heq]
    exact hGfinite
  have hgrint : Integrable gr μ.toMeasure := ⟨hgrmeas, hgrfinite⟩
  have hrecover : (fun a : K => Real.log ‖z - (a : ℂ)‖) =
      fun a => C - gr a := by
    funext a
    dsimp only [gr]
    ring
  rw [hrecover]
  exact (integrable_const C).sub hgrint

theorem logPotentialE_eq_coe_logPotential_of_integrable
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (z : ℂ) (hint : Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ)
    (hdiag : ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z) :
    logPotentialE μ z = (logPotential μ z : EReal) := by
  have hreal : Tendsto
      (fun n : ℕ => truncatedLogPotential μ (n : ℝ) z) atTop
      (𝓝 (logPotential μ z)) := by
    unfold truncatedLogPotential logPotential
    apply integral_tendsto_of_tendsto_of_antitone
    · intro n
      let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
      exact integrableOn_univ.mp <|
        ((continuous_truncatedLogKernel_uncurry (K := K) (n : ℝ)).comp
          (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact
            isCompact_univ
    · exact hint
    · filter_upwards with a
      exact antitone_truncatedLogKernel_nat z (a : ℂ)
    · filter_upwards [hdiag] with a ha
      exact tendsto_truncatedLogKernel_nat (Ne.symm ha)
  have hereal : Tendsto
      (fun n : ℕ => (truncatedLogPotential μ (n : ℝ) z : EReal)) atTop
      (𝓝 (logPotentialE μ z)) := by
    unfold logPotentialE
    exact tendsto_atTop_iInf fun n m hnm =>
      EReal.coe_le_coe_iff.mpr (antitone_truncatedLogPotential_nat hK μ z hnm)
  have hcoereal : Tendsto
      (fun n : ℕ => (truncatedLogPotential μ (n : ℝ) z : EReal)) atTop
      (𝓝 (logPotential μ z : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  exact (tendsto_nhds_unique hereal hcoereal)

theorem logPotentialE_eq_coe_logPotential_of_le
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (z : ℂ) (b : ℝ) (hlower : (b : EReal) ≤ logPotentialE μ.toMeasure z) :
    logPotentialE μ.toMeasure z = (logPotential μ.toMeasure z : EReal) := by
  apply logPotentialE_eq_coe_logPotential_of_integrable hK μ.toMeasure z
    (integrable_logKernel_of_le_logPotentialE hK μ z b hlower)
  rw [ae_iff]
  simpa only [not_ne_iff] using
    measure_coe_eq_zero_of_le_logPotentialE hK μ z b hlower

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter
open scoped ENNReal

theorem ae_ae_circleMap_of_ae_le
    {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hle : f ≤ᵐ[volume] g) (c : ℂ) :
    ∀ᵐ r : ℝ ∂volume.restrict (Ioi (0 : ℝ)),
      ∀ᵐ θ : ℝ ∂volume.restrict (Ioo (-Real.pi) Real.pi),
        f (circleMap c r θ) ≤ g (circleMap c r θ) := by
  have htrans : ∀ᵐ y : ℂ ∂volume, f (c + y) ≤ g (c + y) := by
    simpa only [add_comm] using
      (measurePreserving_add_right volume c).quasiMeasurePreserving.ae hle
  let bad : Set ℂ := {y | ¬ f (c + y) ≤ g (c + y)}
  have hbadMeas : MeasurableSet bad := by
    dsimp only [bad]
    simp only [not_le]
    change MeasurableSet {y | g (c + y) < f (c + y)}
    exact measurableSet_lt
      (hg.comp (measurable_const.add measurable_id))
      (hf.comp (measurable_const.add measurable_id))
  let F : ℂ → ℝ≥0∞ := bad.indicator (fun _ => 1)
  have hFmeas : Measurable F := measurable_const.indicator hbadMeas
  have hFzero : F =ᵐ[volume] 0 := by
    filter_upwards [htrans] with y hy
    simp [F, bad, hy]
  have hpolarZero :
      (∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
        ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) ∂volume) = 0 := by
    calc
      (∫⁻ p : ℝ × ℝ in Complex.polarCoord.target,
          ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) ∂volume) =
          ∫⁻ y : ℂ, F y ∂volume := by
        rw [Complex.polarCoord_target]
        simpa using Complex.lintegral_comp_polarCoord_symm F
      _ = 0 := by
        rw [lintegral_congr_ae hFzero]
        simp
  have hweighted :
      (fun p : ℝ × ℝ => ENNReal.ofReal p.1 •
        F (Complex.polarCoord.symm p)) =ᵐ[
          volume.restrict Complex.polarCoord.target] 0 := by
    apply (lintegral_eq_zero_iff' ?_).mp hpolarZero
    have hsymm : Measurable
        (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) := by
      simpa only [Complex.polarCoord_symm_apply] using
        (by fun_prop : Measurable (fun p : ℝ × ℝ =>
          (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)))
    exact ((measurable_fst.ennreal_ofReal.smul
      (hFmeas.comp hsymm)).aemeasurable).restrict
  have hpolar : ∀ᵐ p : ℝ × ℝ ∂volume.restrict Complex.polarCoord.target,
      f (c + Complex.polarCoord.symm p) ≤
        g (c + Complex.polarCoord.symm p) := by
    filter_upwards [hweighted,
      ae_restrict_mem Complex.polarCoord.open_target.measurableSet] with p hp hpt
    by_contra hnot
    have hr : 0 < p.1 := by
      rw [Complex.polarCoord_target] at hpt
      exact hpt.1
    have hF : F (Complex.polarCoord.symm p) = 1 := by
      have hmem : Complex.polarCoord.symm p ∈ bad := hnot
      dsimp only [F]
      rw [Set.indicator_of_mem hmem]
    change ENNReal.ofReal p.1 • F (Complex.polarCoord.symm p) = 0 at hp
    rw [hF, smul_eq_mul, mul_one, ENNReal.ofReal_eq_zero] at hp
    exact (not_le_of_gt hr) hp
  rw [Complex.polarCoord_target, Measure.volume_eq_prod,
    ← Measure.prod_restrict] at hpolar
  have hset : MeasurableSet {p : ℝ × ℝ |
      f (c + Complex.polarCoord.symm p) ≤
        g (c + Complex.polarCoord.symm p)} := by
    have hsymm : Measurable
        (fun p : ℝ × ℝ => (Complex.polarCoord.symm p : ℂ)) := by
      simpa only [Complex.polarCoord_symm_apply] using
        (by fun_prop : Measurable (fun p : ℝ × ℝ =>
          (p.1 : ℂ) * (Real.cos p.2 + Real.sin p.2 * Complex.I)))
    exact measurableSet_le
      (hf.comp (measurable_const.add hsymm))
      (hg.comp (measurable_const.add hsymm))
  have haa := (Measure.ae_prod_iff_ae_ae hset).mp hpolar
  filter_upwards [haa] with r hr
  filter_upwards [hr] with θ hθ
  simpa only [Complex.polarCoord_symm_apply, circleMap,
    Complex.exp_ofReal_mul_I] using hθ

theorem circleAverage_le_of_ae_negPi_pi
    {f g : ℂ → ℝ} (c : ℂ) (R : ℝ)
    (hf : Integrable (fun θ : ℝ => f (circleMap c R θ))
      (volume.restrict (Ioo (-Real.pi) Real.pi)))
    (hg : Integrable (fun θ : ℝ => g (circleMap c R θ))
      (volume.restrict (Ioo (-Real.pi) Real.pi)))
    (hle : (fun θ : ℝ => f (circleMap c R θ)) ≤ᵐ[
      volume.restrict (Ioo (-Real.pi) Real.pi)]
        (fun θ : ℝ => g (circleMap c R θ))) :
    Real.circleAverage f c R ≤ Real.circleAverage g c R := by
  let F : ℝ → ℝ := fun θ => f (circleMap c R θ)
  let G : ℝ → ℝ := fun θ => g (circleMap c R θ)
  have hrestrict : volume.restrict (Ioo (-Real.pi) Real.pi) =
      volume.restrict (Ioc (-Real.pi) Real.pi) :=
    Measure.restrict_congr_set Ioo_ae_eq_Ioc
  have hfIoc : Integrable F (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    rw [← hrestrict]
    exact hf
  have hgIoc : Integrable G (volume.restrict (Ioc (-Real.pi) Real.pi)) := by
    rw [← hrestrict]
    exact hg
  have hleIoc : F ≤ᵐ[volume.restrict (Ioc (-Real.pi) Real.pi)] G := by
    rw [← hrestrict]
    exact hle
  have hint : (∫ θ in -Real.pi..Real.pi, F θ) ≤
      ∫ θ in -Real.pi..Real.pi, G θ := by
    rw [intervalIntegral.integral_of_le (by linarith [Real.pi_pos]),
      intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
    exact integral_mono_ae hfIoc hgIoc hleIoc
  have hperF : Function.Periodic F (2 * Real.pi) :=
    (periodic_circleMap c R).comp f
  have hperG : Function.Periodic G (2 * Real.pi) :=
    (periodic_circleMap c R).comp g
  have hfshift : (∫ θ in -Real.pi..Real.pi, F θ) =
      ∫ θ in 0..2 * Real.pi, F θ := by
    convert hperF.intervalIntegral_add_eq (-Real.pi) 0 using 1 <;> ring
  have hgshift : (∫ θ in -Real.pi..Real.pi, G θ) =
      ∫ θ in 0..2 * Real.pi, G θ := by
    convert hperG.intervalIntegral_add_eq (-Real.pi) 0 using 1 <;> ring
  rw [Real.circleAverage_def, Real.circleAverage_def, smul_eq_mul,
    smul_eq_mul, ← hfshift, ← hgshift]
  exact mul_le_mul_of_nonneg_left hint (inv_nonneg.mpr
    (mul_nonneg (by norm_num) Real.pi_pos.le))

theorem circleAverage_logKernel_eq_max_of_ne
    (c a : ℂ) (R : ℝ) (hR : 0 < R) (hca : c ≠ a) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - a‖) c R =
      max (Real.log R) (Real.log ‖c - a‖) := by
  by_cases hle : ‖c - a‖ ≤ R
  · rw [circleAverage_log_norm_sub_const_of_mem_closedBall
      (c := c) (R := R) (a := a)]
    · rw [max_eq_left]
      exact Real.log_le_log (norm_sub_pos_iff.mpr hca) hle
    · simpa [Metric.mem_closedBall, abs_of_pos hR, dist_eq_norm']
  · have hlt : R < ‖c - a‖ := lt_of_not_ge hle
    rw [max_eq_right (Real.log_le_log hR hlt.le)]
    rw [circleAverage_log_norm_sub_const_eq_log_radius_add_posLog hR.ne']
    rw [Real.posLog_eq_log]
    · rw [Real.log_mul (inv_ne_zero hR.ne')
        (ne_of_gt (norm_sub_pos_iff.mpr hca))]
      rw [Real.log_inv]
      ring
    · rw [abs_of_pos (mul_pos (inv_pos.mpr hR) (norm_sub_pos_iff.mpr hca))]
      rw [inv_mul_eq_div, one_le_div₀ hR]
      exact hlt.le

theorem logKernel_le_circleAverage_of_ne
    (c a : ℂ) (R : ℝ) (hR : 0 < R) (hca : c ≠ a) :
    Real.log ‖c - a‖ ≤
      Real.circleAverage (fun z : ℂ => Real.log ‖z - a‖) c R := by
  rw [circleAverage_logKernel_eq_max_of_ne c a R hR hca]
  exact le_max_right _ _

theorem circleAverage_logKernel_eq_of_radius_le_norm
    (c a : ℂ) (R : ℝ) (hR : 0 < R) (hout : R ≤ ‖c - a‖) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - a‖) c R =
      Real.log ‖c - a‖ := by
  have hnorm : 0 < ‖c - a‖ := hR.trans_le hout
  rw [circleAverage_logKernel_eq_max_of_ne c a R hR
    (norm_sub_pos_iff.mp hnorm)]
  exact max_eq_right (Real.log_le_log hR hout)

theorem neg_le_circleAverage_truncatedLogKernel
    (M : ℝ) (c a : ℂ) (R : ℝ) :
    -M ≤ Real.circleAverage (fun z : ℂ => truncatedLogKernel M z a) c R := by
  rw [← Real.circleAverage_const (-M) c R]
  apply Real.circleAverage_mono (circleIntegrable_const (-M) c R)
    (by
      exact ((continuous_truncatedLogKernel_left M a).comp
        (continuous_circleMap c R)).intervalIntegrable 0 (2 * Real.pi))
  intro z _hz
  unfold truncatedLogKernel
  simpa only [Real.log_exp] using
    Real.log_le_log (Real.exp_pos (-M))
      (le_max_right ‖z - a‖ (Real.exp (-M)))

theorem circleAverage_logKernel_le_truncatedLogKernel
    (M : ℝ) (c a : ℂ) (R : ℝ) (hR : 0 < R) :
    Real.circleAverage (fun z : ℂ => Real.log ‖z - a‖) c R ≤
      Real.circleAverage (fun z : ℂ => truncatedLogKernel M z a) c R := by
  let g : ℂ → ℝ := fun z => if z = a then -M else Real.log ‖z - a‖
  have hgf : g =ᶠ[codiscreteWithin (Metric.sphere c |R|)]
      (fun z : ℂ => Real.log ‖z - a‖) := by
    filter_upwards
      [compl_singleton_mem_codiscreteWithin (s := Metric.sphere c |R|) a]
      with z hz
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
    simp [g, hz]
  have hgint : CircleIntegrable g c R :=
    CircleIntegrable.congr_codiscreteWithin hgf.symm
      (circleIntegrable_log_norm_sub_const R)
  have htrint : CircleIntegrable
      (fun z : ℂ => truncatedLogKernel M z a) c R :=
    ((continuous_truncatedLogKernel_left M a).comp
      (continuous_circleMap c R)).intervalIntegrable 0 (2 * Real.pi)
  rw [← Real.circleAverage_congr_codiscreteWithin hgf hR.ne']
  apply Real.circleAverage_mono hgint htrint
  intro z _hz
  by_cases hza : z = a
  · simp [g, hza, truncatedLogKernel_self]
  · change (if z = a then -M else Real.log ‖z - a‖) ≤
      truncatedLogKernel M z a
    split
    · rename_i h
      exact (hza h).elim
    · exact log_norm_le_truncatedLogKernel_of_ne M hza

theorem truncatedLogKernel_le_circleAverage
    (M : ℝ) (c a : ℂ) (R : ℝ) (hR : 0 < R) :
    truncatedLogKernel M c a ≤
      Real.circleAverage (fun z : ℂ => truncatedLogKernel M z a) c R := by
  by_cases hca : c = a
  · rw [hca, truncatedLogKernel_self]
    exact neg_le_circleAverage_truncatedLogKernel M a a R
  · by_cases hsmall : ‖c - a‖ ≤ Real.exp (-M)
    · unfold truncatedLogKernel
      rw [max_eq_right hsmall, Real.log_exp]
      exact neg_le_circleAverage_truncatedLogKernel M c a R
    · unfold truncatedLogKernel
      rw [max_eq_left (le_of_not_ge hsmall)]
      exact (logKernel_le_circleAverage_of_ne c a R hR hca).trans
        (circleAverage_logKernel_le_truncatedLogKernel M c a R hR)

theorem integrable_circle_truncatedLogKernel_prod
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (M : ℝ) (c : ℂ) (R : ℝ) :
    Integrable
      (Function.uncurry fun θ : ℝ => fun a : K =>
        truncatedLogKernel M (circleMap c R θ) (a : ℂ))
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hcont : Continuous (fun p : ℝ × K =>
      truncatedLogKernel M (circleMap c R p.1) (p.2 : ℂ)) :=
    (continuous_truncatedLogKernel M).comp
      ((continuous_circleMap c R).comp continuous_fst |>.prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hintIcc : IntegrableOn (fun p : ℝ × K =>
      truncatedLogKernel M (circleMap c R p.1) (p.2 : ℂ))
      (Icc 0 (2 * Real.pi) ×ˢ (Set.univ : Set K)) (volume.prod μ) :=
    hcont.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)
  have hsub : uIoc 0 (2 * Real.pi) ×ˢ (Set.univ : Set K) ⊆
      Icc 0 (2 * Real.pi) ×ˢ (Set.univ : Set K) := by
    rw [uIoc_of_le (mul_nonneg (by norm_num) Real.pi_pos.le)]
    exact prod_mono Ioc_subset_Icc_self subset_rfl
  have hint := hintIcc.mono_set hsub
  rw [IntegrableOn, ← Measure.restrict_prod_eq_prod_univ] at hint
  exact hint

theorem integrable_circle_logKernel_prod_general
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R) :
    Integrable
      (Function.uncurry fun θ : ℝ => fun a : K =>
        Real.log ‖circleMap c R θ - (a : ℂ)‖)
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let ν : Measure ℝ := volume.restrict (uIoc 0 (2 * Real.pi))
  let F : ℝ × K → ℝ := fun p =>
    Real.log ‖circleMap c R p.1 - (p.2 : ℂ)‖
  let P : ℝ × K → ℝ := fun p =>
    truncatedLogKernel 0 (circleMap c R p.1) (p.2 : ℂ)
  have hFmeas : AEStronglyMeasurable F (ν.prod μ) := by
    exact (by fun_prop : Measurable F).aestronglyMeasurable
  have hPint : Integrable P (ν.prod μ) := by
    change Integrable
      (Function.uncurry fun θ : ℝ => fun a : K =>
        truncatedLogKernel 0 (circleMap c R θ) (a : ℂ))
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod μ)
    exact integrable_circle_truncatedLogKernel_prod hK μ 0 c R
  have hPsections : Integrable (fun a : K => ∫ θ : ℝ, P (θ, a) ∂ν) μ :=
    hPint.integral_prod_right
  let B : K → ℝ := fun a =>
    (2 * Real.pi) *
      (Real.log R + Real.posLog (R⁻¹ * ‖c - (a : ℂ)‖))
  have hBcont : Continuous B := by
    dsimp only [B]
    fun_prop
  have hBint : Integrable B μ := by
    exact integrableOn_univ.mp <|
      hBcont.continuousOn.integrableOn_compact isCompact_univ
  have hsection (a : K) : Integrable (fun θ : ℝ => F (θ, a)) ν := by
    have hcircle : CircleIntegrable
        (fun z : ℂ => Real.log ‖z - (a : ℂ)‖) c R :=
      circleIntegrable_log_norm_sub_const R
    change IntegrableOn
      (fun θ : ℝ => Real.log ‖circleMap c R θ - (a : ℂ)‖)
      (uIoc 0 (2 * Real.pi)) volume
    exact hcircle.def'
  have hB (a : K) : (∫ θ : ℝ, F (θ, a) ∂ν) = B a := by
    have havg := circleAverage_log_norm_sub_const_eq_log_radius_add_posLog
      (c := c) (a := (a : ℂ)) hR.ne'
    dsimp only [F, ν, B]
    rw [uIoc_of_le Real.two_pi_pos.le,
      ← intervalIntegral.integral_of_le Real.two_pi_pos.le]
    calc
      (∫ θ in 0..2 * Real.pi,
          Real.log ‖circleMap c R θ - (a : ℂ)‖) =
          (2 * Real.pi) * Real.circleAverage
            (fun z : ℂ => Real.log ‖z - (a : ℂ)‖) c R := by
        rw [Real.circleAverage_def, smul_eq_mul]
        field_simp
      _ = (2 * Real.pi) *
          (Real.log R + Real.posLog (R⁻¹ * ‖c - (a : ℂ)‖)) := by
        rw [havg]
  have hnormEq (a : K) :
      (∫ θ : ℝ, ‖F (θ, a)‖ ∂ν) =
        2 * (∫ θ : ℝ, P (θ, a) ∂ν) - B a := by
    rw [← hB a]
    have hPsection : Integrable (fun θ : ℝ => P (θ, a)) ν := by
      change IntegrableOn
        (fun θ : ℝ => truncatedLogKernel 0 (circleMap c R θ) (a : ℂ))
        (uIoc 0 (2 * Real.pi)) volume
      exact (((continuous_truncatedLogKernel_left 0 (a : ℂ)).comp
        (continuous_circleMap c R)).intervalIntegrable 0 (2 * Real.pi)).def'
    have hpoint : (fun θ : ℝ => ‖F (θ, a)‖) =
        fun θ => 2 * P (θ, a) - F (θ, a) := by
      funext θ
      have hPpos : P (θ, a) =
          Real.posLog ‖circleMap c R θ - (a : ℂ)‖ := by
        dsimp only [P, truncatedLogKernel]
        rw [neg_zero, Real.exp_zero,
          Real.posLog_eq_log_max_one (norm_nonneg _), max_comm]
      rw [hPpos]
      dsimp only [F]
      rw [Real.norm_eq_abs]
      by_cases hlog : 0 ≤ Real.log ‖circleMap c R θ - (a : ℂ)‖
      · rw [abs_of_nonneg hlog]
        simp only [Real.posLog, max_eq_right hlog]
        ring
      · have hlog' : Real.log ‖circleMap c R θ - (a : ℂ)‖ ≤ 0 :=
          le_of_not_ge hlog
        rw [abs_of_nonpos hlog']
        simp only [Real.posLog, max_eq_left hlog']
        ring
    rw [hpoint, integral_sub (hPsection.const_mul 2) (hsection a),
      integral_const_mul]
  apply (integrable_prod_iff' hFmeas).mpr
  constructor
  · filter_upwards with a
    exact hsection a
  · have hright : Integrable
        (fun a : K => 2 * (∫ θ : ℝ, P (θ, a) ∂ν) - B a) μ :=
      hPsections.const_mul 2 |>.sub hBint
    exact hright.congr (ae_of_all _ fun a => (hnormEq a).symm)

theorem circleIntegrable_logPotential_general
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R) :
    CircleIntegrable (logPotential μ) c R := by
  have hprod := integrable_circle_logKernel_prod_general hK μ c R hR
  rw [CircleIntegrable, intervalIntegrable_iff]
  change Integrable
    (fun θ : ℝ => ∫ a : K,
      Real.log ‖circleMap c R θ - (a : ℂ)‖ ∂μ)
    (volume.restrict (uIoc 0 (2 * Real.pi)))
  exact hprod.integral_prod_left

theorem tendsto_circleAverage_truncatedLogPotential_nat
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R) :
    Tendsto (fun n : ℕ =>
      Real.circleAverage (truncatedLogPotential μ (n : ℝ)) c R)
      atTop (𝓝 (Real.circleAverage (logPotential μ) c R)) := by
  let ν : Measure ℝ := volume.restrict (uIoc 0 (2 * Real.pi))
  have hprod := integrable_circle_logKernel_prod_general hK μ c R hR
  have hsections : ∀ᵐ θ : ℝ ∂ν,
      Integrable (fun a : K =>
        Real.log ‖circleMap c R θ - (a : ℂ)‖) μ := by
    simpa only [ν, Function.uncurry_apply_pair] using hprod.prod_right_ae
  have hdiagMeas : MeasurableSet
      {p : K × ℝ | (p.1 : ℂ) ≠ circleMap c R p.2} := by
    have hclosed : IsClosed
        {p : K × ℝ | (p.1 : ℂ) = circleMap c R p.2} :=
      isClosed_eq (continuous_subtype_val.comp continuous_fst)
        ((continuous_circleMap c R).comp continuous_snd)
    have heq : {p : K × ℝ | (p.1 : ℂ) ≠ circleMap c R p.2} =
        {p : K × ℝ | (p.1 : ℂ) = circleMap c R p.2}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [heq]
    exact hclosed.isOpen_compl.measurableSet
  have hdiagLeft : ∀ᵐ a : K ∂μ, ∀ᵐ θ : ℝ ∂ν,
      (a : ℂ) ≠ circleMap c R θ := by
    filter_upwards with a
    have hvol : ∀ᵐ θ : ℝ ∂volume,
        circleMap c R θ ≠ (a : ℂ) := by
      rw [ae_iff]
      have hz :=
        ((countable_singleton (a : ℂ)).preimage_circleMap c hR.ne').measure_zero volume
      rw [show {θ : ℝ | ¬circleMap c R θ ≠ (a : ℂ)} =
          circleMap c R ⁻¹' {(a : ℂ)} by
        ext θ
        simp]
      exact hz
    exact (hvol.filter_mono (ae_mono Measure.restrict_le_self)).mono
      fun θ hθ => Ne.symm hθ
  have hdiagRight : ∀ᵐ θ : ℝ ∂ν, ∀ᵐ a : K ∂μ,
      (a : ℂ) ≠ circleMap c R θ :=
    (Measure.ae_ae_comm hdiagMeas).mp hdiagLeft
  have hpoint : ∀ᵐ θ : ℝ ∂ν,
      Tendsto (fun n : ℕ =>
        truncatedLogPotential μ (n : ℝ) (circleMap c R θ)) atTop
        (𝓝 (logPotential μ (circleMap c R θ))) := by
    filter_upwards [hsections, hdiagRight] with θ hint hdiag
    exact tendsto_truncatedLogPotential_nat_of_integrable
      hK μ (circleMap c R θ) hint hdiag
  have hnint (n : ℕ) : Integrable
      (fun θ : ℝ => truncatedLogPotential μ (n : ℝ) (circleMap c R θ)) ν := by
    change IntegrableOn
      (fun θ : ℝ => truncatedLogPotential μ (n : ℝ) (circleMap c R θ))
      (uIoc 0 (2 * Real.pi)) volume
    exact (((continuous_truncatedLogPotential hK μ (n : ℝ)).comp
      (continuous_circleMap c R)).intervalIntegrable 0 (2 * Real.pi)).def'
  have htarget : Integrable
      (fun θ : ℝ => logPotential μ (circleMap c R θ)) ν := by
    change Integrable
      (fun θ : ℝ => ∫ a : K,
        (Function.uncurry fun θ : ℝ => fun a : K =>
          Real.log ‖circleMap c R θ - (a : ℂ)‖) (θ, a) ∂μ) ν
    simpa only [ν] using hprod.integral_prod_left
  have hanti : ∀ᵐ θ : ℝ ∂ν, Antitone (fun n : ℕ =>
      truncatedLogPotential μ (n : ℝ) (circleMap c R θ)) := by
    filter_upwards with θ
    exact antitone_truncatedLogPotential_nat hK μ (circleMap c R θ)
  have hint : Tendsto (fun n : ℕ => ∫ θ : ℝ,
      truncatedLogPotential μ (n : ℝ) (circleMap c R θ) ∂ν)
      atTop (𝓝 (∫ θ : ℝ, logPotential μ (circleMap c R θ) ∂ν)) :=
    integral_tendsto_of_tendsto_of_antitone hnint htarget hanti hpoint
  have hmul := (tendsto_const_nhds.mul hint :
    Tendsto (fun n : ℕ => (2 * Real.pi)⁻¹ *
      ∫ θ : ℝ, truncatedLogPotential μ (n : ℝ) (circleMap c R θ) ∂ν)
      atTop (𝓝 ((2 * Real.pi)⁻¹ *
        ∫ θ : ℝ, logPotential μ (circleMap c R θ) ∂ν)))
  simpa only [Real.circleAverage_def, smul_eq_mul, ν,
    uIoc_of_le Real.two_pi_pos.le,
    ← intervalIntegral.integral_of_le Real.two_pi_pos.le] using hmul

theorem circleAverage_truncatedLogPotential_eq_integral
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (M : ℝ) (c : ℂ) (R : ℝ) :
    Real.circleAverage (truncatedLogPotential μ M) c R =
      ∫ a : K, Real.circleAverage
        (fun z : ℂ => truncatedLogKernel M z (a : ℂ)) c R ∂μ := by
  have hswap := integrable_circle_truncatedLogKernel_prod hK μ M c R
  unfold truncatedLogPotential
  rw [Real.circleAverage_def, intervalIntegral_integral_swap hswap]
  rw [← integral_smul]
  rfl

theorem truncatedLogPotential_le_circleAverage
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (M : ℝ) (c : ℂ) (R : ℝ) (hR : 0 < R) :
    truncatedLogPotential μ M c ≤
      Real.circleAverage (truncatedLogPotential μ M) c R := by
  rw [circleAverage_truncatedLogPotential_eq_integral hK μ M c R]
  unfold truncatedLogPotential
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hleft : Integrable
      (fun a : K => truncatedLogKernel M c (a : ℂ)) μ :=
    integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel M).comp
        (continuous_const.prodMk continuous_subtype_val)).continuousOn.integrableOn_compact
          isCompact_univ
  have hswap := integrable_circle_truncatedLogKernel_prod hK μ M c R
  have hinner : Integrable (fun a : K =>
      ∫ θ in 0..2 * Real.pi,
        truncatedLogKernel M (circleMap c R θ) (a : ℂ)) μ := by
    simpa only [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      uIoc_of_le Real.two_pi_pos.le, Function.uncurry_apply_pair] using
        hswap.integral_prod_right
  have hright : Integrable (fun a : K => Real.circleAverage
      (fun z : ℂ => truncatedLogKernel M z (a : ℂ)) c R) μ := by
    simpa only [Real.circleAverage_def, smul_eq_mul] using
      hinner.const_mul (2 * Real.pi)⁻¹
  apply integral_mono hleft hright
  intro a
  exact truncatedLogKernel_le_circleAverage M c (a : ℂ) R hR

noncomputable def regularizedCircleMeanE {K : Set ℂ} (μ : Measure K)
    (c : ℂ) (R : ℝ) : EReal :=
  ⨅ n : ℕ,
    ((Real.circleAverage (truncatedLogPotential μ (n : ℝ)) c R : ℝ) : EReal)

theorem logPotentialE_le_regularizedCircleMeanE
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R) :
    logPotentialE μ c ≤ regularizedCircleMeanE μ c R := by
  unfold logPotentialE regularizedCircleMeanE
  apply le_iInf
  intro n
  exact (iInf_le _ n).trans <| EReal.coe_le_coe_iff.mpr <|
    truncatedLogPotential_le_circleAverage hK μ (n : ℝ) c R hR

theorem antitone_circleAverage_truncatedLogPotential_nat
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) :
    Antitone (fun n : ℕ =>
      Real.circleAverage (truncatedLogPotential μ (n : ℝ)) c R) := by
  intro n m hnm
  apply Real.circleAverage_mono
  · exact ((continuous_truncatedLogPotential hK μ (m : ℝ)).comp
      (continuous_circleMap c R)).intervalIntegrable 0 (2 * Real.pi)
  · exact ((continuous_truncatedLogPotential hK μ (n : ℝ)).comp
      (continuous_circleMap c R)).intervalIntegrable 0 (2 * Real.pi)
  · intro z _hz
    exact antitone_truncatedLogPotential_nat hK μ z hnm

theorem regularizedCircleMeanE_eq_coe_circleAverage
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R) :
    regularizedCircleMeanE μ c R =
      ((Real.circleAverage (logPotential μ) c R : ℝ) : EReal) := by
  have hreal := tendsto_circleAverage_truncatedLogPotential_nat
    hK μ c R hR
  have hinf : Tendsto (fun n : ℕ =>
      ((Real.circleAverage (truncatedLogPotential μ (n : ℝ)) c R : ℝ) : EReal))
      atTop (𝓝 (regularizedCircleMeanE μ c R)) := by
    unfold regularizedCircleMeanE
    exact tendsto_atTop_iInf fun n m hnm => EReal.coe_le_coe_iff.mpr
      (antitone_circleAverage_truncatedLogPotential_nat hK μ c R hnm)
  have hcoe : Tendsto (fun n : ℕ =>
      ((Real.circleAverage (truncatedLogPotential μ (n : ℝ)) c R : ℝ) : EReal))
      atTop (𝓝 ((Real.circleAverage (logPotential μ) c R : ℝ) : EReal)) :=
    continuous_coe_real_ereal.continuousAt.tendsto.comp hreal
  exact tendsto_nhds_unique hinf hcoe

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory

theorem circleAverage_normSq (c : ℂ) (R : ℝ) :
    Real.circleAverage (fun z : ℂ => Complex.normSq z) c R =
      Complex.normSq c + R ^ 2 := by
  have hpoint (θ : ℝ) :
      Complex.normSq (circleMap c R θ) =
        Complex.normSq c + R ^ 2 +
          2 * R * (c.re * Real.cos θ + c.im * Real.sin θ) := by
    simp only [circleMap, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.exp_re, Complex.exp_im, Complex.I_re, Complex.I_im,
      zero_mul, sub_zero, mul_zero, Real.exp_zero, one_mul, mul_one, add_zero]
    nlinarith [Real.sin_sq_add_cos_sq θ]
  rw [Real.circleAverage_def]
  simp_rw [hpoint]
  have hconst : IntervalIntegrable
      (fun _θ : ℝ => Complex.normSq c + R ^ 2) volume 0 (2 * Real.pi) :=
    continuous_const.intervalIntegrable _ _
  have hcos : IntervalIntegrable
      (fun θ : ℝ => (2 * R * c.re) * Real.cos θ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_cos).intervalIntegrable _ _
  have hsin : IntervalIntegrable
      (fun θ : ℝ => (2 * R * c.im) * Real.sin θ) volume 0 (2 * Real.pi) :=
    (continuous_const.mul Real.continuous_sin).intervalIntegrable _ _
  have htotal :
      (∫ θ in 0..2 * Real.pi,
        Complex.normSq c + R ^ 2 +
          2 * R * (c.re * Real.cos θ + c.im * Real.sin θ)) =
        (2 * Real.pi) * (Complex.normSq c + R ^ 2) := by
    calc
      _ = ∫ θ in 0..2 * Real.pi,
          (Complex.normSq c + R ^ 2) +
            ((2 * R * c.re) * Real.cos θ +
              (2 * R * c.im) * Real.sin θ) := by
          apply intervalIntegral.integral_congr
          intro θ _hθ
          ring
      _ = (∫ _θ in 0..2 * Real.pi, Complex.normSq c + R ^ 2) +
          ((∫ θ in 0..2 * Real.pi, (2 * R * c.re) * Real.cos θ) +
            ∫ θ in 0..2 * Real.pi, (2 * R * c.im) * Real.sin θ) := by
          rw [intervalIntegral.integral_add hconst (hcos.add hsin),
            intervalIntegral.integral_add hcos hsin]
      _ = (2 * Real.pi) * (Complex.normSq c + R ^ 2) := by
          simp
          ring
  rw [htotal]
  change (2 * Real.pi)⁻¹ *
    ((2 * Real.pi) * (Complex.normSq c + R ^ 2)) = _
  field_simp [Real.pi_ne_zero]

theorem weak_minimum_principle_of_circleAverage_le
    {U : Set ℂ} (hUopen : IsOpen U) (hUbounded : Bornology.IsBounded U)
    {f : ℂ → ℝ} {m : ℝ}
    (hf : ContinuousOn f (closure U))
    (hmean : ∀ c ∈ U, ∀ R : ℝ, 0 < R → Metric.closedBall c R ⊆ U →
      Real.circleAverage f c R ≤ f c)
    (hfrontier : ∀ z ∈ frontier U, m ≤ f z) :
    ∀ z ∈ closure U, m ≤ f z := by
  intro z hz
  by_contra hnz
  have hzm : f z < m := lt_of_not_ge hnz
  have hcompact : IsCompact (closure U) := hUbounded.isCompact_closure
  have hnonempty : (closure U).Nonempty := ⟨z, hz⟩
  obtain ⟨q, hq, hqmax⟩ := hcompact.exists_isMaxOn hnonempty
    Complex.continuous_normSq.continuousOn
  let Q : ℝ := Complex.normSq q + 1
  have hQ : 0 < Q := by
    dsimp [Q]
    exact lt_of_le_of_lt (Complex.normSq_nonneg q) (lt_add_one _)
  let ε : ℝ := (m - f z) / (2 * Q)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  have hεQ : ε * Q = (m - f z) / 2 := by
    dsimp [ε]
    field_simp
  let g : ℂ → ℝ := fun w => f w - ε * Complex.normSq w
  have hgcont : ContinuousOn g (closure U) := by
    exact hf.sub
      ((continuous_const.mul Complex.continuous_normSq).continuousOn)
  obtain ⟨y, hy, hymin⟩ := hcompact.exists_isMinOn hnonempty hgcont
  have hgy_le_gz : g y ≤ g z := hymin hz
  have hgz_le_fz : g z ≤ f z := by
    dsimp [g]
    have := Complex.normSq_nonneg z
    nlinarith
  have hy_not_frontier : y ∉ frontier U := by
    intro hyfrontier
    have hyq : Complex.normSq y ≤ Complex.normSq q := hqmax hy
    have hεyQ : ε * Complex.normSq y < ε * Q := by
      apply mul_lt_mul_of_pos_left _ hε
      dsimp [Q]
      linarith
    have hmy : m ≤ f y := hfrontier y hyfrontier
    have : f z < g y := by
      dsimp [g]
      nlinarith [hεQ]
    exact (not_lt_of_ge (hgy_le_gz.trans hgz_le_fz)) this
  have hyU : y ∈ U := by
    rw [closure_eq_self_union_frontier] at hy
    exact hy.resolve_right hy_not_frontier
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.mp hUopen y hyU
  let R : ℝ := r / 2
  have hR : 0 < R := by
    dsimp [R]
    positivity
  have hclosed : Metric.closedBall y R ⊆ U := by
    apply (Metric.closedBall_subset_ball ?_).trans hrU
    dsimp [R]
    linarith
  have hsphereU : Metric.sphere y R ⊆ U :=
    Metric.sphere_subset_closedBall.trans hclosed
  have hfi : CircleIntegrable f y R :=
    (hf.mono (hsphereU.trans subset_closure)).circleIntegrable hR.le
  have hni : CircleIntegrable
      (fun w : ℂ => ε * Complex.normSq w) y R :=
    ((continuous_const.mul Complex.continuous_normSq).continuousOn.mono
      (by exact subset_univ _)).circleIntegrable hR.le
  have hgi : CircleIntegrable g y R := hfi.sub hni
  have hminmean : g y ≤ Real.circleAverage g y R := by
    rw [← Real.circleAverage_const (g y) y R]
    apply Real.circleAverage_mono (circleIntegrable_const (g y) y R) hgi
    intro w hw
    have hw' : w ∈ Metric.sphere y R := by
      simpa [abs_of_pos hR] using hw
    exact hymin (subset_closure (hsphereU hw'))
  have havg_le : Real.circleAverage g y R ≤
      f y - ε * (Complex.normSq y + R ^ 2) := by
    change Real.circleAverage
      (fun w : ℂ => f w - ε * Complex.normSq w) y R ≤ _
    rw [Real.circleAverage_fun_sub hfi hni]
    have hscale : Real.circleAverage
        (fun w : ℂ => ε * Complex.normSq w) y R =
        ε * Real.circleAverage (fun w : ℂ => Complex.normSq w) y R := by
      simpa only [smul_eq_mul] using
        (Real.circleAverage_fun_smul (a := ε)
          (f := fun w : ℂ => Complex.normSq w) (c := y) (R := R))
    rw [hscale, circleAverage_normSq]
    exact sub_le_sub_right (hmean y hyU R hR hclosed) _
  have hstrict : f y - ε * (Complex.normSq y + R ^ 2) < g y := by
    dsimp [g]
    nlinarith [sq_pos_of_pos hR]
  exact (not_lt_of_ge hminmean) (havg_le.trans_lt hstrict)

theorem global_minimum_principle_of_circleAverage_le
    {S : Set ℂ} (hS : IsCompact S) {f : ℂ → ℝ} {m : ℝ}
    (hcont : ContinuousOn f Sᶜ)
    (hmean : ∀ c : ℂ, ∀ R : ℝ, 0 < R →
      Metric.closedBall c R ⊆ Sᶜ → Real.circleAverage f c R ≤ f c)
    (hboundary : ∀ δ : ℝ, 0 < δ → ∃ O : Set ℂ,
      IsOpen O ∧ S ⊆ O ∧ ∀ z ∈ O, m - δ ≤ f z)
    (hinfty : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → m ≤ f z) :
    ∀ z : ℂ, m ≤ f z := by
  intro z
  by_contra hn
  have hzm : f z < m := lt_of_not_ge hn
  let δ : ℝ := (m - f z) / 2
  have hδ : 0 < δ := by
    dsimp [δ]
    linarith
  obtain ⟨O, hOopen, hSO, hOlower⟩ := hboundary δ hδ
  obtain ⟨V, hVopen, hSV, hVclosureO, hVcompact⟩ :=
    exists_open_between_and_isCompact_closure hS hOopen hSO
  obtain ⟨R, hR, hRlower⟩ := hinfty
  let U : Set ℂ := Metric.ball 0 (R + 1) \ closure V
  have hUopen : IsOpen U :=
    Metric.isOpen_ball.sdiff hVcompact.isClosed
  have hUbounded : Bornology.IsBounded U :=
    Metric.isBounded_ball.subset sdiff_subset
  have hUsubVcompl : U ⊆ Vᶜ := by
    intro w hw
    exact fun hwV => hw.2 (subset_closure hwV)
  have hclosureUsubVcompl : closure U ⊆ Vᶜ :=
    closure_minimal hUsubVcompl (isClosed_compl_iff.mpr hVopen)
  have hVcomplsubScompl : Vᶜ ⊆ Sᶜ :=
    Set.compl_subset_compl.mpr hSV
  have hclosureUsubScompl : closure U ⊆ Sᶜ :=
    hclosureUsubVcompl.trans hVcomplsubScompl
  have hfclosure : ContinuousOn f (closure U) :=
    hcont.mono hclosureUsubScompl
  have hUmean : ∀ c ∈ U, ∀ r : ℝ, 0 < r →
      Metric.closedBall c r ⊆ U → Real.circleAverage f c r ≤ f c := by
    intro c _hc r hr hball
    apply hmean c r hr
    exact hball.trans (subset_closure.trans hclosureUsubScompl)
  have hUsubBall : U ⊆ Metric.ball 0 (R + 1) := sdiff_subset
  have hclosureUsubClosedBall : closure U ⊆ Metric.closedBall 0 (R + 1) :=
    closure_minimal (hUsubBall.trans Metric.ball_subset_closedBall)
      Metric.isClosed_closedBall
  have hfrontier : ∀ w ∈ frontier U, m - δ ≤ f w := by
    intro w hw
    have hw' := hw
    rw [hUopen.frontier_eq] at hw'
    rcases hw' with ⟨hwclosure, hw_notU⟩
    by_cases hwV : w ∈ closure V
    · exact hOlower w (hVclosureO hwV)
    · have hw_notBall : w ∉ Metric.ball 0 (R + 1) := by
        intro hwBall
        exact hw_notU ⟨hwBall, hwV⟩
      have hwClosedBall := hclosureUsubClosedBall hwclosure
      have hnorm_le : ‖w‖ ≤ R + 1 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hwClosedBall
      have hnorm_ge : R + 1 ≤ ‖w‖ := by
        simpa only [Metric.mem_ball, dist_zero_right, not_lt] using hw_notBall
      exact (sub_le_self m hδ.le).trans (hRlower w (by linarith))
  have hz_notO : z ∉ O := by
    intro hzO
    have := hOlower z hzO
    dsimp [δ] at this
    linarith
  have hz_notClosureV : z ∉ closure V :=
    fun hzV => hz_notO (hVclosureO hzV)
  have hz_norm_lt : ‖z‖ < R := by
    by_contra h
    exact (not_lt_of_ge (hRlower z (le_of_not_gt h))) hzm
  have hzU : z ∈ U := by
    constructor
    · rw [Metric.mem_ball, dist_zero_right]
      linarith
    · exact hz_notClosureV
  have hlower := weak_minimum_principle_of_circleAverage_le
    hUopen hUbounded hfclosure hUmean hfrontier z (subset_closure hzU)
  dsimp [δ] at hlower
  linarith

theorem global_minimum_principle_of_circleAverage
    {S : Set ℂ} (hS : IsCompact S) {f : ℂ → ℝ} {m : ℝ}
    (hcont : ContinuousOn f Sᶜ)
    (hmean : ∀ c : ℂ, ∀ R : ℝ, 0 < R →
      Metric.closedBall c R ⊆ Sᶜ → Real.circleAverage f c R = f c)
    (hboundary : ∀ δ : ℝ, 0 < δ → ∃ O : Set ℂ,
      IsOpen O ∧ S ⊆ O ∧ ∀ z ∈ O, m - δ ≤ f z)
    (hinfty : ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → m ≤ f z) :
    ∀ z : ℂ, m ≤ f z := by
  apply global_minimum_principle_of_circleAverage_le hS hcont
  · intro c R hR hclosed
    exact (hmean c R hR hclosed).le
  · exact hboundary
  · exact hinfty

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter
open scoped ENNReal

noncomputable def perturbProbabilityMeasure
    {K : Set ℂ} (μ : ProbabilityMeasure K) (f : K → ℝ)
    (hf : Integrable f μ.toMeasure) (hmean : ∫ a, f a ∂μ.toMeasure = 0)
    (t : ℝ) (hpos : ∀ a, 0 ≤ 1 + t * f a) : ProbabilityMeasure K :=
  ⟨perturbMeasure μ.toMeasure f t,
    isProbabilityMeasure_perturbMeasure μ.toMeasure f hf hmean t hpos⟩

@[simp]
theorem perturbProbabilityMeasure_toMeasure
    {K : Set ℂ} (μ : ProbabilityMeasure K) (f : K → ℝ)
    (hf : Integrable f μ.toMeasure) (hmean : ∫ a, f a ∂μ.toMeasure = 0)
    (t : ℝ) (hpos : ∀ a, 0 ≤ 1 + t * f a) :
    (perturbProbabilityMeasure μ f hf hmean t hpos).toMeasure =
      perturbMeasure μ.toMeasure f t := rfl

theorem integrable_logKernel_prod_perturbProbabilityMeasure
    {K : Set ℂ} (μ : ProbabilityMeasure K)
    (hbase : Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.toMeasure.prod μ.toMeasure))
    (f : K → ℝ) (hfmeas : Measurable f)
    (hfbound : ∃ C : ℝ, ∀ a, |f a| ≤ C)
    (hf : Integrable f μ.toMeasure) (hmean : ∫ a, f a ∂μ.toMeasure = 0)
    (t : ℝ) (hpos : ∀ a, 0 ≤ 1 + t * f a) :
    Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      ((perturbProbabilityMeasure μ f hf hmean t hpos).prod
        (perturbProbabilityMeasure μ f hf hmean t hpos) : Measure (K × K)) := by
  obtain ⟨C, hC⟩ := hfbound
  let d : K → ℝ≥0∞ := fun a => ENNReal.ofReal (1 + t * f a)
  have hdmeas : Measurable d := by
    dsimp only [d]
    fun_prop
  have hDmeas : Measurable (fun p : K × K => d p.1 * d p.2) :=
    (hdmeas.comp measurable_fst).mul (hdmeas.comp measurable_snd)
  have hDtop : ∀ᵐ p : K × K ∂(μ.toMeasure.prod μ.toMeasure),
      d p.1 * d p.2 < ∞ := by
    filter_upwards with p
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hfactor (a : K) : |1 + t * f a| ≤ 1 + |t| * |C| := by
    calc
      |1 + t * f a| ≤ |(1 : ℝ)| + |t * f a| := abs_add_le _ _
      _ = 1 + |t| * |f a| := by rw [abs_one, abs_mul]
      _ ≤ 1 + |t| * |C| := by
        simpa only [add_comm] using add_le_add_left
          (mul_le_mul_of_nonneg_left ((hC a).trans (le_abs_self C)) (abs_nonneg t)) 1
  have hweighted : Integrable
      (fun p : K × K =>
        Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖ *
          ((1 + t * f p.1) * (1 + t * f p.2)))
      (μ.toMeasure.prod μ.toMeasure) := by
    apply hbase.mul_bdd
    · fun_prop
    · apply ae_of_all
      intro p
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hfactor p.1) (hfactor p.2) (abs_nonneg _)
        (by positivity)
  change Integrable
    (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
    ((perturbMeasure μ.toMeasure f t).prod
      (perturbMeasure μ.toMeasure f t))
  unfold perturbMeasure
  rw [prod_withDensity hdmeas hdmeas]
  apply (integrable_withDensity_iff hDmeas hDtop).2
  simpa only [ENNReal.toReal_mul, d,
    ENNReal.toReal_ofReal (hpos _), smul_eq_mul] using hweighted

theorem integral_logKernel_perturbProbabilityMeasure_eq
    {K : Set ℂ} (μ : ProbabilityMeasure K)
    (hbase : Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.toMeasure.prod μ.toMeasure))
    (f : K → ℝ) (hfmeas : Measurable f)
    (hfbound : ∃ C : ℝ, ∀ a, |f a| ≤ C)
    (hf : Integrable f μ.toMeasure) (hmean : ∫ a, f a ∂μ.toMeasure = 0)
    (t : ℝ) (hpos : ∀ a, 0 ≤ 1 + t * f a) :
    ∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂((perturbProbabilityMeasure μ f hf hmean t hpos).prod
          (perturbProbabilityMeasure μ f hf hmean t hpos) : Measure (K × K)) =
      (∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.toMeasure.prod μ.toMeasure)) +
      2 * t * (∫ p : K × K,
        f p.1 * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.toMeasure.prod μ.toMeasure)) +
      t ^ 2 * (∫ p : K × K,
        (f p.1 * f p.2) * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.toMeasure.prod μ.toMeasure)) := by
  obtain ⟨C, hC⟩ := hfbound
  let k : K × K → ℝ := fun p =>
    Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
  let d : K → ℝ≥0∞ := fun a => ENNReal.ofReal (1 + t * f a)
  have hdmeas : Measurable d := by
    dsimp only [d]
    fun_prop
  have hDmeas : Measurable (fun p : K × K => d p.1 * d p.2) :=
    (hdmeas.comp measurable_fst).mul (hdmeas.comp measurable_snd)
  have hDtop : ∀ᵐ p : K × K ∂(μ.toMeasure.prod μ.toMeasure),
      d p.1 * d p.2 < ∞ := by
    filter_upwards with p
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hfabs (a : K) : |f a| ≤ |C| := (hC a).trans (le_abs_self C)
  have hfmeas_fst : Measurable (fun p : K × K => f p.1) :=
    hfmeas.comp measurable_fst
  have hfmeas_snd : Measurable (fun p : K × K => f p.2) :=
    hfmeas.comp measurable_snd
  have hfx : Integrable (fun p : K × K => f p.1 * k p)
      (μ.toMeasure.prod μ.toMeasure) := by
    have h := hbase.mul_bdd
      hfmeas_fst.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hfabs p.1)
    simpa only [k, Pi.mul_apply, mul_comm, mul_left_comm, mul_assoc] using h
  have hfy : Integrable (fun p : K × K => f p.2 * k p)
      (μ.toMeasure.prod μ.toMeasure) := by
    have h := hbase.mul_bdd
      hfmeas_snd.aestronglyMeasurable
      (ae_of_all _ fun p => by simpa only [Real.norm_eq_abs] using hfabs p.2)
    simpa only [k, Pi.mul_apply, mul_comm, mul_left_comm, mul_assoc] using h
  have hfxy : Integrable (fun p : K × K => (f p.1 * f p.2) * k p)
      (μ.toMeasure.prod μ.toMeasure) := by
    have hbound : ∀ᵐ p : K × K ∂(μ.toMeasure.prod μ.toMeasure),
        ‖f p.1 * f p.2‖ ≤ |C| ^ 2 := by
      apply ae_of_all
      intro p
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, sq]
      exact mul_le_mul (hfabs p.1) (hfabs p.2) (abs_nonneg _) (abs_nonneg _)
    have h := hbase.mul_bdd
      (hfmeas_fst.mul hfmeas_snd).aestronglyMeasurable hbound
    simpa only [k, Pi.mul_apply, mul_comm, mul_left_comm, mul_assoc] using h
  have hswap :
      ∫ p : K × K, f p.2 * k p ∂(μ.toMeasure.prod μ.toMeasure) =
        ∫ p : K × K, f p.1 * k p ∂(μ.toMeasure.prod μ.toMeasure) := by
    calc
      ∫ p : K × K, f p.2 * k p ∂(μ.toMeasure.prod μ.toMeasure) =
          ∫ p : K × K, (fun q : K × K => f q.1 * k q) p.swap
            ∂(μ.toMeasure.prod μ.toMeasure) := by
              apply integral_congr_ae
              filter_upwards with p
              rcases p with ⟨x, y⟩
              simp only [Prod.swap_prod_mk, k]
              rw [norm_sub_rev]
      _ = ∫ p : K × K, f p.1 * k p
            ∂(μ.toMeasure.prod μ.toMeasure) :=
          integral_prod_swap (fun q : K × K => f q.1 * k q)
  change ∫ p : K × K, k p
      ∂((perturbMeasure μ.toMeasure f t).prod
        (perturbMeasure μ.toMeasure f t)) = _
  unfold perturbMeasure
  rw [prod_withDensity hdmeas hdmeas]
  rw [integral_withDensity_eq_integral_toReal_smul hDmeas hDtop]
  simp only [ENNReal.toReal_mul, d, ENNReal.toReal_ofReal (hpos _), smul_eq_mul]
  have hexpand : (fun p : K × K =>
      (1 + t * f p.1) * (1 + t * f p.2) * k p) =
      (fun p => k p + t * (f p.1 * k p) + t * (f p.2 * k p) +
        t ^ 2 * ((f p.1 * f p.2) * k p)) := by
    funext p
    ring
  rw [hexpand]
  have h01 : Integrable (fun p : K × K =>
      k p + t * (f p.1 * k p)) (μ.toMeasure.prod μ.toMeasure) := by
    exact hbase.add (hfx.const_mul t)
  have h012 : Integrable (fun p : K × K =>
      k p + t * (f p.1 * k p) + t * (f p.2 * k p))
      (μ.toMeasure.prod μ.toMeasure) := by
    exact h01.add (hfy.const_mul t)
  rw [integral_add h012 (hfxy.const_mul (t ^ 2))]
  rw [integral_add h01 (hfy.const_mul t)]
  rw [integral_add hbase (hfx.const_mul t)]
  simp only [integral_const_mul, hswap]
  ring

theorem integral_logKernel_perturbProbabilityMeasure_le
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ)
    (f : K → ℝ) (hfmeas : Measurable f)
    (hfbound : ∃ C : ℝ, ∀ a, |f a| ≤ C)
    (hf : Integrable f μ.toMeasure) (hmean : ∫ a, f a ∂μ.toMeasure = 0)
    (t : ℝ) (hpos : ∀ a, 0 ≤ 1 + t * f a) :
    ∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂((perturbProbabilityMeasure μ f hf hmean t hpos).prod
          (perturbProbabilityMeasure μ f hf hmean t hpos) : Measure (K × K)) ≤
      ∫ p : K × K, Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
        ∂(μ.toMeasure.prod μ.toMeasure) := by
  let ρ := perturbProbabilityMeasure μ f hf hmean t hpos
  have hbase : Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.toMeasure.prod μ.toMeasure) := by
    simpa only [MeasureTheory.ProbabilityMeasure.toMeasure_prod] using
      integrable_logKernel_prod_of_nonnegative_logEnergy hK μ henergy
  have hρint : Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (ρ.prod ρ : Measure (K × K)) := by
    simpa only [ρ, MeasureTheory.ProbabilityMeasure.toMeasure_prod] using
      integrable_logKernel_prod_perturbProbabilityMeasure μ hbase f hfmeas
        hfbound hf hmean t hpos
  let _ : NullSingletonClass μ.toMeasure :=
    nullSingletonClass_of_nonnegative_logEnergy hK μ henergy
  let _ : NullSingletonClass ρ.toMeasure := by
    dsimp only [ρ, perturbProbabilityMeasure, perturbMeasure]
    exact nullSingletonClass_withDensity
      (μ := μ.toMeasure) (fun a => ENNReal.ofReal (1 + t * f a))
  have hle := hmax ρ
  rw [logEnergy_eq_coe_integral_logKernel_of_integrable hK ρ hρint,
    logEnergy_eq_coe_integral_logKernel hK μ henergy] at hle
  exact EReal.coe_le_coe_iff.mp hle

theorem integral_fst_mul_logKernel_eq_zero_of_equilibrium
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ)
    (f : K → ℝ) (hfmeas : Measurable f)
    (hfbound : ∃ C : ℝ, ∀ a, |f a| ≤ C)
    (hf : Integrable f μ.toMeasure) (hmean : ∫ a, f a ∂μ.toMeasure = 0) :
    ∫ p : K × K, f p.1 * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
      ∂(μ.toMeasure.prod μ.toMeasure) = 0 := by
  obtain ⟨C, hC⟩ := hfbound
  let s : ℝ := 1 / (|C| + 1)
  let u : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let δ : ℕ → ℝ := fun n => s * u n
  let J : ℝ := ∫ p : K × K,
    f p.1 * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
      ∂(μ.toMeasure.prod μ.toMeasure)
  let Q : ℝ := ∫ p : K × K,
    (f p.1 * f p.2) * Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
      ∂(μ.toMeasure.prod μ.toMeasure)
  have hspos : 0 < s := by dsimp only [s]; positivity
  have hu_pos (n : ℕ) : 0 < u n := by dsimp only [u]; positivity
  have hu_le_one (n : ℕ) : u n ≤ 1 := by
    dsimp only [u]
    exact (div_le_one (by positivity)).mpr (by
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith)
  have hδpos (n : ℕ) : 0 < δ n := mul_pos hspos (hu_pos n)
  have hsC : s * |C| ≤ 1 := by
    dsimp only [s]
    rw [one_div, inv_mul_eq_div]
    exact (div_le_one (by positivity)).mpr (by linarith [abs_nonneg C])
  have hδf (n : ℕ) (a : K) : |δ n * f a| ≤ 1 := by
    rw [abs_mul]
    calc
      |δ n| * |f a| = (s * u n) * |f a| := by
        rw [abs_of_pos (hδpos n)]
      _ ≤ (s * 1) * |f a| := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hu_le_one n) hspos.le) (abs_nonneg _)
      _ ≤ (s * 1) * |C| := by
        exact mul_le_mul_of_nonneg_left
          ((hC a).trans (le_abs_self C)) (mul_nonneg hspos.le zero_le_one)
      _ ≤ 1 := by simpa only [mul_one] using hsC
  have hpos (n : ℕ) (a : K) : 0 ≤ 1 + δ n * f a := by
    linarith [(abs_le.mp (hδf n a)).1]
  have hneg (n : ℕ) (a : K) : 0 ≤ 1 + (-δ n) * f a := by
    linarith [(abs_le.mp (hδf n a)).2]
  have hbase : Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.toMeasure.prod μ.toMeasure) := by
    simpa only [MeasureTheory.ProbabilityMeasure.toMeasure_prod] using
      integrable_logKernel_prod_of_nonnegative_logEnergy hK μ henergy
  have hplus (n : ℕ) : 2 * J + δ n * Q ≤ 0 := by
    have hle := integral_logKernel_perturbProbabilityMeasure_le
      hK μ hmax henergy f hfmeas ⟨C, hC⟩ hf hmean (δ n) (hpos n)
    have heq := integral_logKernel_perturbProbabilityMeasure_eq
      μ hbase f hfmeas ⟨C, hC⟩ hf hmean (δ n) (hpos n)
    rw [heq] at hle
    dsimp only [J, Q]
    have ht := hδpos n
    nlinarith
  have hminus (n : ℕ) : -2 * J + δ n * Q ≤ 0 := by
    have hle := integral_logKernel_perturbProbabilityMeasure_le
      hK μ hmax henergy f hfmeas ⟨C, hC⟩ hf hmean (-δ n) (hneg n)
    have heq := integral_logKernel_perturbProbabilityMeasure_eq
      μ hbase f hfmeas ⟨C, hC⟩ hf hmean (-δ n) (hneg n)
    rw [heq] at hle
    dsimp only [J, Q]
    have ht := hδpos n
    nlinarith
  have hδtend : Tendsto δ atTop (𝓝 0) := by
    dsimp only [δ, u]
    simpa only [mul_zero] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul s
  have hJle : 2 * J ≤ 0 := by
    have ht : Tendsto (fun n => 2 * J + δ n * Q) atTop
        (𝓝 (2 * J + 0 * Q)) :=
      tendsto_const_nhds.add (hδtend.mul_const Q)
    have h := le_of_tendsto' ht hplus
    simpa only [zero_mul, add_zero] using h
  have hJge : -2 * J ≤ 0 := by
    have ht : Tendsto (fun n => -2 * J + δ n * Q) atTop
        (𝓝 (-2 * J + 0 * Q)) :=
      tendsto_const_nhds.add (hδtend.mul_const Q)
    have h := le_of_tendsto' ht hminus
    simpa only [zero_mul, add_zero] using h
  have : J = 0 := by linarith
  exact this

theorem integral_mul_logPotential_eq_zero_of_equilibrium
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ)
    (f : K → ℝ) (hfmeas : Measurable f)
    (hfbound : ∃ C : ℝ, ∀ a, |f a| ≤ C)
    (hf : Integrable f μ.toMeasure) (hmean : ∫ a, f a ∂μ.toMeasure = 0) :
    ∫ a : K, f a * logPotential μ.toMeasure (a : ℂ) ∂μ.toMeasure = 0 := by
  obtain ⟨C, hC⟩ := hfbound
  let k : K × K → ℝ := fun p =>
    Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖
  have hbase : Integrable k (μ.toMeasure.prod μ.toMeasure) := by
    simpa only [k, MeasureTheory.ProbabilityMeasure.toMeasure_prod] using
      integrable_logKernel_prod_of_nonnegative_logEnergy hK μ henergy
  have hweighted : Integrable (fun p : K × K => f p.1 * k p)
      (μ.toMeasure.prod μ.toMeasure) := by
    have hmul := hbase.mul_bdd
      (hfmeas.comp measurable_fst).aestronglyMeasurable
      (ae_of_all _ fun p => by
        simpa only [Function.comp_apply, Real.norm_eq_abs] using hC p.1)
    simpa only [k, Function.comp_apply, mul_comm] using hmul
  have hfubini := integral_prod (fun p : K × K => f p.1 * k p) hweighted
  have hzero := integral_fst_mul_logKernel_eq_zero_of_equilibrium
    hK μ hmax henergy f hfmeas ⟨C, hC⟩ hf hmean
  rw [hzero] at hfubini
  unfold logPotential
  calc
    ∫ a : K, f a * (∫ b : K,
        Real.log ‖(a : ℂ) - (b : ℂ)‖ ∂μ.toMeasure) ∂μ.toMeasure =
        ∫ a : K, ∫ b : K, f a * k (a, b) ∂μ.toMeasure ∂μ.toMeasure := by
          apply integral_congr_ae
          filter_upwards with a
          rw [integral_const_mul]
    _ = 0 := hfubini.symm

theorem ae_logPotential_eq_logEnergy_toReal_of_equilibrium
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ) :
    (fun a : K => logPotential μ.toMeasure (a : ℂ)) =ᵐ[μ.toMeasure]
      (fun _ => (logEnergy μ).toReal) := by
  have hg := integrable_logPotential_on_support_of_nonnegative_logEnergy hK μ henergy
  have hae := ae_eq_integral_of_bounded_meanZero_orthogonal μ.toMeasure
    (fun a : K => logPotential μ.toMeasure (a : ℂ)) hg (by
      intro f hfmeas hfbound hfmean
      obtain ⟨C, hC⟩ := hfbound
      have hfint : Integrable f μ.toMeasure :=
        Integrable.of_bound hfmeas.aestronglyMeasurable C <|
          ae_of_all _ fun a => by simpa only [Real.norm_eq_abs] using hC a
      exact integral_mul_logPotential_eq_zero_of_equilibrium
        hK μ hmax henergy f hfmeas ⟨C, hC⟩ hfint hfmean)
  rw [integral_logPotential_eq_logEnergy_toReal hK μ henergy] at hae
  exact hae

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter

def complexMeasureSupport {K : Set ℂ} (μ : Measure K) : Set ℂ :=
  (fun a : K => (a : ℂ)) '' μ.support

theorem isCompact_complexMeasureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) :
    IsCompact (complexMeasureSupport μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact μ.isClosed_support.isCompact.image continuous_subtype_val

theorem mem_complexMeasureSupport {K : Set ℂ} (μ : Measure K)
    {a : K} (ha : a ∈ μ.support) : (a : ℂ) ∈ complexMeasureSupport μ :=
  ⟨a, ha, rfl⟩

theorem le_of_ae_eq_of_mem_measureSupport_of_upperSemicontinuous
    {α : Type*} [TopologicalSpace α] [MeasurableSpace α]
    (μ : Measure α) {f : α → EReal} {c : EReal}
    (hf : UpperSemicontinuous f)
    (hae : f =ᵐ[μ] fun _ => c) {z : α} (hz : z ∈ μ.support) :
    c ≤ f z := by
  by_contra hn
  have hlt : f z < c := lt_of_not_ge hn
  let V : Set α := f ⁻¹' Iio c
  have hVopen : IsOpen V := hf.isOpen_preimage c
  have hzV : z ∈ V := hlt
  have hVpos : 0 < μ V :=
    (Measure.mem_support_iff_forall z).mp hz V (hVopen.mem_nhds hzV)
  have hVzero : μ V = 0 := by
    apply measure_mono_null (t := {x | f x ≠ c})
    · intro x hxV
      dsimp [V] at hxV
      exact ne_of_lt hxV
    · apply ae_iff.mp
      exact hae
  exact (ne_of_gt hVpos) hVzero

theorem ae_logPotentialE_eq_logEnergy_toReal_of_equilibrium
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ) :
    (fun a : K => logPotentialE μ.toMeasure (a : ℂ)) =ᵐ[μ.toMeasure]
      (fun _ => ((logEnergy μ).toReal : EReal)) := by
  let _ : NullSingletonClass μ.toMeasure :=
    nullSingletonClass_of_nonnegative_logEnergy hK μ henergy
  have hpair : Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.toMeasure.prod μ.toMeasure) := by
    simpa only [MeasureTheory.ProbabilityMeasure.toMeasure_prod] using
      integrable_logKernel_prod_of_nonnegative_logEnergy hK μ henergy
  have hreal :=
    ae_logPotential_eq_logEnergy_toReal_of_equilibrium hK μ hmax henergy
  filter_upwards [hpair.prod_right_ae, hreal] with a hint ha
  calc
    logPotentialE μ.toMeasure (a : ℂ) =
        (logPotential μ.toMeasure (a : ℂ) : EReal) :=
      logPotentialE_eq_coe_logPotential_of_integrable hK μ.toMeasure
        (a : ℂ) hint (ae_subtype_coe_ne μ.toMeasure (a : ℂ))
    _ = ((logEnergy μ).toReal : EReal) := by rw [ha]

theorem logEnergy_toReal_le_logPotentialE_on_measureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ)
    {a : K} (ha : a ∈ μ.toMeasure.support) :
    ((logEnergy μ).toReal : EReal) ≤
      logPotentialE μ.toMeasure (a : ℂ) := by
  apply le_of_ae_eq_of_mem_measureSupport_of_upperSemicontinuous
    (μ := μ.toMeasure)
    (f := fun a : K => logPotentialE μ.toMeasure (a : ℂ))
    (c := ((logEnergy μ).toReal : EReal))
  · change UpperSemicontinuous
      (logPotentialE μ.toMeasure ∘ fun a : K => (a : ℂ))
    exact (upperSemicontinuous_logPotentialE hK μ.toMeasure).comp
      continuous_subtype_val
  · exact ae_logPotentialE_eq_logEnergy_toReal_of_equilibrium
      hK μ hmax henergy
  · exact ha

theorem integrable_logKernel_of_ne_measureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (z : ℂ)
    (hz : ∀ a : K, a ∈ μ.support → z ≠ (a : ℂ)) :
    Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hScompact : IsCompact μ.support := μ.isClosed_support.isCompact
  have hSnonempty : μ.support.Nonempty := μ.nonempty_support hμ
  obtain ⟨q, hq, hqmin⟩ := hScompact.exists_isMinOn hSnonempty
    ((continuous_const.sub continuous_subtype_val).norm.continuousOn)
  let d : ℝ := ‖z - (q : ℂ)‖
  have hd : 0 < d := by
    dsimp [d]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr (hz q hq))
  let M : ℝ := -Real.log (d / 2)
  have hfloor : Real.exp (-M) = d / 2 := by
    dsimp [M]
    rw [neg_neg, Real.exp_log]
    positivity
  have htrunc : Integrable
      (fun a : K => truncatedLogKernel M z (a : ℂ)) μ :=
    integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel M).comp
        (continuous_const.prodMk continuous_subtype_val)).continuousOn.integrableOn_compact
          isCompact_univ
  apply htrunc.congr
  filter_upwards [Measure.support_mem_ae] with a ha
  have hda : d ≤ ‖z - (a : ℂ)‖ := hqmin ha
  have hexp : Real.exp (-M) ≤ ‖z - (a : ℂ)‖ := by
    rw [hfloor]
    exact (half_le_self hd.le).trans hda
  unfold truncatedLogKernel
  rw [max_eq_left hexp]

theorem integrable_circle_logKernel_prod_of_measureSupport_separated
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hsep : ∀ a : K, a ∈ μ.support → R < ‖c - (a : ℂ)‖) :
    Integrable
      (Function.uncurry fun θ : ℝ => fun a : K =>
        Real.log ‖circleMap c R θ - (a : ℂ)‖)
      ((volume.restrict (uIoc 0 (2 * Real.pi))).prod μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let S : Set K := μ.support
  have hScompact : IsCompact S := μ.isClosed_support.isCompact
  have hne : ∀ p ∈ Icc (0 : ℝ) (2 * Real.pi) ×ˢ S,
      ‖circleMap c R p.1 - (p.2 : ℂ)‖ ≠ 0 := by
    intro p hp hzero
    have heq : circleMap c R p.1 = (p.2 : ℂ) :=
      sub_eq_zero.mp (norm_eq_zero.mp hzero)
    have hsphere := circleMap_mem_sphere c hR.le p.1
    rw [Metric.mem_sphere, heq, dist_comm] at hsphere
    exact (ne_of_lt (hsep p.2 hp.2)) <| by
      simpa only [dist_eq_norm', norm_sub_rev] using hsphere.symm
  have hcont : ContinuousOn (fun p : ℝ × K =>
      Real.log ‖circleMap c R p.1 - (p.2 : ℂ)‖)
      (Icc (0 : ℝ) (2 * Real.pi) ×ˢ S) := by
    apply ContinuousOn.log (by fun_prop)
    exact hne
  have hintIcc : IntegrableOn (fun p : ℝ × K =>
      Real.log ‖circleMap c R p.1 - (p.2 : ℂ)‖)
      (Icc 0 (2 * Real.pi) ×ˢ S) (volume.prod μ) :=
    hcont.integrableOn_compact (isCompact_Icc.prod hScompact)
  have hsub : uIoc 0 (2 * Real.pi) ×ˢ S ⊆
      Icc 0 (2 * Real.pi) ×ˢ S := by
    rw [uIoc_of_le (mul_nonneg (by norm_num) Real.pi_pos.le)]
    exact prod_mono Ioc_subset_Icc_self subset_rfl
  have hint := hintIcc.mono_set hsub
  rw [IntegrableOn, ← Measure.prod_restrict] at hint
  have hres : μ.restrict S = μ := by
    apply Measure.restrict_eq_self_of_ae_mem
    change ∀ᵐ a : K ∂μ, a ∈ μ.support
    exact Measure.support_mem_ae
  rw [hres] at hint
  exact hint

theorem circleAverage_logPotential_eq_of_measureSupport_separated
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hsep : ∀ a : K, a ∈ μ.support → R < ‖c - (a : ℂ)‖) :
    Real.circleAverage (logPotential μ) c R = logPotential μ c := by
  have hswap :=
    integrable_circle_logKernel_prod_of_measureSupport_separated
      hK μ c R hR hsep
  unfold logPotential
  rw [Real.circleAverage_def, intervalIntegral_integral_swap hswap]
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [Measure.support_mem_ae] with a ha
  exact circleAverage_logKernel_eq_of_radius_le_norm c (a : ℂ) R hR
    (hsep a ha).le

theorem continuousOn_logPotential_compl_complexMeasureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) :
    ContinuousOn (logPotential μ) (complexMeasureSupport μ)ᶜ := by
  intro z hz
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hScompact : IsCompact μ.support := μ.isClosed_support.isCompact
  have hSnonempty : μ.support.Nonempty := μ.nonempty_support hμ
  obtain ⟨q, hq, hqmin⟩ := hScompact.exists_isMinOn hSnonempty
    ((continuous_const.sub continuous_subtype_val).norm.continuousOn)
  let d : ℝ := ‖z - (q : ℂ)‖
  have hzq : z ≠ (q : ℂ) := by
    intro heq
    apply hz
    exact heq ▸ mem_complexMeasureSupport μ hq
  have hd : 0 < d := by
    dsimp [d]
    exact norm_pos_iff.mpr (sub_ne_zero.mpr hzq)
  let M : ℝ := -Real.log (d / 4)
  have hfloor : Real.exp (-M) = d / 4 := by
    dsimp [M]
    rw [neg_neg, Real.exp_log]
    positivity
  have hevent : logPotential μ =ᶠ[𝓝 z]
      truncatedLogPotential μ M := by
    filter_upwards [Metric.ball_mem_nhds z (half_pos hd)] with x hx
    unfold logPotential truncatedLogPotential
    apply integral_congr_ae
    filter_upwards [Measure.support_mem_ae] with a ha
    have hda : d ≤ ‖z - (a : ℂ)‖ := hqmin ha
    have hzx : ‖z - x‖ < d / 2 := by
      simpa only [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx
    have htri : ‖z - (a : ℂ)‖ ≤ ‖z - x‖ + ‖x - (a : ℂ)‖ := by
      calc
        ‖z - (a : ℂ)‖ = ‖(z - x) + (x - (a : ℂ))‖ := by ring_nf
        _ ≤ ‖z - x‖ + ‖x - (a : ℂ)‖ := norm_add_le _ _
    have hdist : d / 4 ≤ ‖x - (a : ℂ)‖ := by linarith
    unfold truncatedLogKernel
    rw [max_eq_left]
    rwa [hfloor]
  exact ((continuous_truncatedLogPotential hK μ M).continuousAt
    |>.congr_of_eventuallyEq hevent).continuousWithinAt

theorem circleAverage_logPotential_eq_of_closedBall_subset_compl_support
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (c : ℂ) (R : ℝ) (hR : 0 < R)
    (hclosed : Metric.closedBall c R ⊆ (complexMeasureSupport μ)ᶜ) :
    Real.circleAverage (logPotential μ) c R = logPotential μ c := by
  apply circleAverage_logPotential_eq_of_measureSupport_separated
    hK μ c R hR
  intro a ha
  apply lt_of_not_ge
  intro hle
  have hball : (a : ℂ) ∈ Metric.closedBall c R := by
    rw [Metric.mem_closedBall, dist_eq_norm]
    simpa only [norm_sub_rev] using hle
  exact hclosed hball (mem_complexMeasureSupport μ ha)

theorem log_kernel_compare_of_nearest (z q a : ℂ)
    (hza : z ≠ a) (hqa : q ≠ a)
    (hnearest : ‖z - q‖ ≤ ‖z - a‖) :
    Real.log ‖q - a‖ ≤ Real.log 2 + Real.log ‖z - a‖ := by
  have hzpos : 0 < ‖z - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hza)
  have hqpos : 0 < ‖q - a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hqa)
  have htri : ‖q - a‖ ≤ 2 * ‖z - a‖ := by
    calc
      ‖q - a‖ = ‖(q - z) + (z - a)‖ := by ring_nf
      _ ≤ ‖q - z‖ + ‖z - a‖ := norm_add_le _ _
      _ = ‖z - q‖ + ‖z - a‖ := by rw [norm_sub_rev]
      _ ≤ 2 * ‖z - a‖ := by linarith
  calc
    Real.log ‖q - a‖ ≤ Real.log (2 * ‖z - a‖) :=
      Real.log_le_log hqpos htri
    _ = Real.log 2 + Real.log ‖z - a‖ := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hzpos)]

theorem exists_nearest_measureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) (z : ℂ) :
    ∃ q : K, q ∈ μ.support ∧
      ∀ a : K, a ∈ μ.support → ‖z - (q : ℂ)‖ ≤ ‖z - (a : ℂ)‖ := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hScompact : IsCompact μ.support := μ.isClosed_support.isCompact
  have hSnonempty : μ.support.Nonempty := μ.nonempty_support hμ
  obtain ⟨q, hq, hqmin⟩ := hScompact.exists_isMinOn hSnonempty
    ((continuous_const.sub continuous_subtype_val).norm.continuousOn)
  exact ⟨q, hq, fun a ha => hqmin ha⟩

theorem continuous_setIntegral_truncatedLogKernel
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (M : ℝ) {S : Set K} (hS : IsClosed S) :
    Continuous (fun z : ℂ =>
      ∫ a : K in S, truncatedLogKernel M z (a : ℂ) ∂μ) := by
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hK
  apply continuous_parametric_integral_of_continuous
    (μ := μ) (s := S)
  · exact continuous_truncatedLogKernel_uncurry M
  · exact hS.isCompact

theorem exists_isOpen_measureReal_lt_of_singleton_null
    {K : Set ℂ} (μ : Measure K) [IsFiniteMeasure μ]
    {x : K} (hnull : μ {x} = 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ V : Set K, x ∈ V ∧ IsOpen V ∧ μ.real V < ε := by
  have htarget : μ ({x} : Set K) < ENNReal.ofReal ε := by
    rw [hnull]
    exact ENNReal.ofReal_pos.mpr hε
  obtain ⟨V, hxV, hVopen, hVmeasure⟩ :=
    Set.exists_isOpen_lt_of_lt ({x} : Set K) (ENNReal.ofReal ε) htarget
  refine ⟨V, hxV (mem_singleton x), hVopen, ?_⟩
  have hto := (ENNReal.toReal_lt_toReal (measure_ne_top μ V)
    ENNReal.ofReal_ne_top).mpr hVmeasure
  simpa [Measure.real, ENNReal.toReal_ofReal hε.le] using hto

theorem logPotential_lower_of_le_logPotentialE
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (z : ℂ) (m : ℝ)
    (hlower : (m : EReal) ≤ logPotentialE μ.toMeasure z) :
    m ≤ logPotential μ.toMeasure z := by
  have heq := logPotentialE_eq_coe_logPotential_of_le hK μ z m hlower
  rw [heq] at hlower
  exact EReal.coe_le_coe_iff.mp hlower

theorem truncatedLogKernel_eq_of_near_open
    {K : Set ℂ} {V : Set K} {x : K} {r : ℝ}
    (hr : 0 < r) (hball : Metric.ball x r ⊆ V)
    {w : ℂ} (hw : dist w (x : ℂ) < r / 4)
    {a : K} (ha : a ∈ Vᶜ) :
    truncatedLogKernel (-Real.log (r / 2)) w (a : ℂ) =
      Real.log ‖w - (a : ℂ)‖ := by
  have hxa : r ≤ dist x a := by
    apply le_of_not_gt
    intro hlt
    exact ha (hball (Metric.mem_ball.mpr (by simpa [dist_comm] using hlt)))
  have hwa : r / 2 ≤ dist w (a : ℂ) := by
    have htri : dist (x : ℂ) (a : ℂ) ≤
        dist (x : ℂ) w + dist w (a : ℂ) := dist_triangle _ _ _
    rw [← Subtype.dist_eq] at htri
    have hxw : dist (x : ℂ) w < r / 4 := by simpa [dist_comm] using hw
    linarith
  unfold truncatedLogKernel
  rw [max_eq_left]
  rw [neg_neg, Real.exp_log (by positivity)]
  simpa only [Complex.dist_eq] using hwa

theorem eventually_logPotential_lower_at_measureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    [NullSingletonClass μ.toMeasure] (m : ℝ)
    (hsupport : ∀ q : K, q ∈ μ.toMeasure.support →
      (m : EReal) ≤ logPotentialE μ.toMeasure (q : ℂ))
    {x : K} (hx : x ∈ μ.toMeasure.support) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ z : ℂ in 𝓝 (x : ℂ),
      m - δ ≤ logPotential μ.toMeasure z := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ε : ℝ := δ / (4 * Real.log 2)
  have hε : 0 < ε := by
    dsimp [ε]
    positivity
  obtain ⟨V, hxV, hVopen, hVmeasure⟩ :=
    exists_isOpen_measureReal_lt_of_singleton_null μ.toMeasure
      (measure_singleton x) hε
  have hnearCost : Real.log 2 * μ.toMeasure.real V < δ / 4 := by
    have hmain := (lt_div_iff₀ (by positivity : 0 < 4 * Real.log 2)).mp hVmeasure
    nlinarith
  obtain ⟨r, hr, hball⟩ := (Metric.isOpen_iff.mp hVopen) x hxV
  let M : ℝ := -Real.log (r / 2)
  let T : ℂ → ℝ := fun w =>
    ∫ a : K in Vᶜ, truncatedLogKernel M w (a : ℂ) ∂μ.toMeasure
  have hTcont : Continuous T := by
    dsimp only [T]
    exact continuous_setIntegral_truncatedLogKernel hK μ.toMeasure M
      hVopen.isClosed_compl
  have hTcontinuousAt : ContinuousAt T (x : ℂ) := hTcont.continuousAt
  obtain ⟨η, hη, hTη⟩ := (Metric.continuousAt_iff.mp hTcontinuousAt)
    (δ / 8) (by positivity)
  let ρ : ℝ := min (r / 16) (η / 4)
  have hρ : 0 < ρ := by
    dsimp [ρ]
    exact lt_min (by positivity) (by positivity)
  have hμne : μ.toMeasure ≠ 0 := by
    intro hzero
    have hzero_univ : μ.toMeasure Set.univ = 0 := by rw [hzero]; rfl
    have hone_univ : μ.toMeasure Set.univ = 1 := measure_univ
    rw [hone_univ] at hzero_univ
    exact one_ne_zero hzero_univ
  filter_upwards [Metric.ball_mem_nhds (x : ℂ) hρ] with z hz
  have hzxρ : dist z (x : ℂ) < ρ := Metric.mem_ball.mp hz
  by_cases hzS : z ∈ complexMeasureSupport μ.toMeasure
  · rcases hzS with ⟨a, ha, rfl⟩
    have hma : m ≤ logPotential μ.toMeasure (a : ℂ) :=
      logPotential_lower_of_le_logPotentialE hK μ (a : ℂ) m
        (hsupport a ha)
    linarith
  · obtain ⟨q, hq, hqmin⟩ :=
      exists_nearest_measureSupport hK μ.toMeasure hμne z
    have hzxnorm : ‖z - (x : ℂ)‖ < ρ := by
      simpa only [Complex.dist_eq] using hzxρ
    have hqxnorm : ‖(q : ℂ) - (x : ℂ)‖ < 2 * ρ := by
      calc
        ‖(q : ℂ) - (x : ℂ)‖ ≤
            ‖(q : ℂ) - z‖ + ‖z - (x : ℂ)‖ := by
          simpa only [sub_add_sub_cancel] using
            norm_add_le ((q : ℂ) - z) (z - (x : ℂ))
        _ = ‖z - (q : ℂ)‖ + ‖z - (x : ℂ)‖ := by
          rw [norm_sub_rev]
        _ ≤ 2 * ‖z - (x : ℂ)‖ := by
          have := hqmin x hx
          linarith
        _ < 2 * ρ := by linarith
    have hzr : dist z (x : ℂ) < r / 4 := by
      have hρr : ρ ≤ r / 16 := min_le_left _ _
      linarith
    have hqr : dist (q : ℂ) (x : ℂ) < r / 4 := by
      rw [Complex.dist_eq]
      have hρr : ρ ≤ r / 16 := min_le_left _ _
      linarith
    have hzη : dist z (x : ℂ) < η := by
      have hρη : ρ ≤ η / 4 := min_le_right _ _
      linarith
    have hqη : dist (q : ℂ) (x : ℂ) < η := by
      rw [Complex.dist_eq]
      have hρη : ρ ≤ η / 4 := min_le_right _ _
      linarith
    have hTzabs : |T z - T (x : ℂ)| < δ / 8 := by
      simpa only [Real.dist_eq] using hTη hzη
    have hTqabs : |T (q : ℂ) - T (x : ℂ)| < δ / 8 := by
      simpa only [Real.dist_eq] using hTη hqη
    have hTtail : T (q : ℂ) < T z + δ / 4 := by
      have hqupper : T (q : ℂ) - T (x : ℂ) < δ / 8 :=
        (abs_lt.mp hTqabs).2
      have hzlower : -(δ / 8) < T z - T (x : ℂ) :=
        (abs_lt.mp hTzabs).1
      linarith
    have hqint : Integrable
        (fun a : K => Real.log ‖(q : ℂ) - (a : ℂ)‖) μ.toMeasure :=
      integrable_logKernel_of_le_logPotentialE hK μ (q : ℂ) m
        (hsupport q hq)
    have hzint : Integrable
        (fun a : K => Real.log ‖z - (a : ℂ)‖) μ.toMeasure := by
      apply integrable_logKernel_of_ne_measureSupport hK μ.toMeasure hμne z
      intro a ha hza
      apply hzS
      exact ⟨a, ha, hza.symm⟩
    have hnear :
        (∫ a : K in V, Real.log ‖(q : ℂ) - (a : ℂ)‖ ∂μ.toMeasure) ≤
          Real.log 2 * μ.toMeasure.real V +
            ∫ a : K in V, Real.log ‖z - (a : ℂ)‖ ∂μ.toMeasure := by
      have hmono :
          (∫ a : K in V, Real.log ‖(q : ℂ) - (a : ℂ)‖ ∂μ.toMeasure) ≤
            ∫ a : K in V,
              (Real.log 2 + Real.log ‖z - (a : ℂ)‖) ∂μ.toMeasure := by
        apply setIntegral_mono_on_ae hqint.integrableOn
          ((integrable_const (Real.log 2)).add hzint).integrableOn
          hVopen.measurableSet
        filter_upwards [Measure.support_mem_ae,
          ae_subtype_coe_ne μ.toMeasure (q : ℂ)] with a haS haq
        intro _haV
        apply log_kernel_compare_of_nearest z (q : ℂ) (a : ℂ)
        · intro hza
          exact hzS ⟨a, haS, hza.symm⟩
        · exact Ne.symm haq
        · exact hqmin a haS
      calc
        _ ≤ _ := hmono
        _ = Real.log 2 * μ.toMeasure.real V +
            ∫ a : K in V, Real.log ‖z - (a : ℂ)‖ ∂μ.toMeasure := by
          rw [integral_add (integrable_const (Real.log 2)) hzint.integrableOn,
            setIntegral_const]
          simp only [smul_eq_mul]
          ring
    have hTqeq : T (q : ℂ) =
        ∫ a : K in Vᶜ, Real.log ‖(q : ℂ) - (a : ℂ)‖ ∂μ.toMeasure := by
      dsimp only [T]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hVopen.isClosed_compl.measurableSet] with a ha
      dsimp only [M]
      exact truncatedLogKernel_eq_of_near_open hr hball hqr ha
    have hTzeq : T z =
        ∫ a : K in Vᶜ, Real.log ‖z - (a : ℂ)‖ ∂μ.toMeasure := by
      dsimp only [T]
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem hVopen.isClosed_compl.measurableSet] with a ha
      dsimp only [M]
      exact truncatedLogKernel_eq_of_near_open hr hball hzr ha
    have htail :
        (∫ a : K in Vᶜ, Real.log ‖(q : ℂ) - (a : ℂ)‖ ∂μ.toMeasure) ≤
          (∫ a : K in Vᶜ, Real.log ‖z - (a : ℂ)‖ ∂μ.toMeasure) + δ / 4 := by
      rw [← hTqeq, ← hTzeq]
      exact hTtail.le
    have hqdecomp := integral_add_compl hVopen.measurableSet hqint
    have hzdecomp := integral_add_compl hVopen.measurableSet hzint
    have hqlower : m ≤ logPotential μ.toMeasure (q : ℂ) :=
      logPotential_lower_of_le_logPotentialE hK μ (q : ℂ) m
        (hsupport q hq)
    unfold logPotential at hqlower
    rw [← hqdecomp] at hqlower
    unfold logPotential
    rw [← hzdecomp]
    linarith

theorem exists_open_logPotential_lower_near_measureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    [NullSingletonClass μ.toMeasure] (m : ℝ)
    (hsupport : ∀ q : K, q ∈ μ.toMeasure.support →
      (m : EReal) ≤ logPotentialE μ.toMeasure (q : ℂ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ O : Set ℂ, IsOpen O ∧ complexMeasureSupport μ.toMeasure ⊆ O ∧
      ∀ z ∈ O, m - δ ≤ logPotential μ.toMeasure z := by
  let A : Set ℂ := {z | m - δ ≤ logPotential μ.toMeasure z}
  refine ⟨interior A, isOpen_interior, ?_, ?_⟩
  intro z hz
  rcases hz with ⟨x, hx, rfl⟩
  apply mem_interior_iff_mem_nhds.mpr
  exact eventually_logPotential_lower_at_measureSupport hK μ m hsupport hx hδ
  intro z hz
  have hzA : z ∈ A := interior_subset hz
  exact hzA

theorem exists_logPotential_lower_at_infinity
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K)
    [IsProbabilityMeasure μ] (m : ℝ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ → m ≤ logPotential μ z := by
  obtain ⟨B, hKB⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hKne : Nonempty K := nonempty_of_isProbabilityMeasure μ
  obtain ⟨a₀⟩ := hKne
  have hB : 0 ≤ B := by
    have ha₀ := hKB a₀.property
    rw [Metric.mem_closedBall, dist_zero_right] at ha₀
    exact (norm_nonneg (a₀ : ℂ)).trans ha₀
  refine ⟨B + Real.exp m + 1, by positivity, ?_⟩
  intro z hz
  have hzB : B < ‖z‖ := by
    have := Real.exp_pos m
    linarith
  have hbound : ∀ a ∈ K, ‖a‖ ≤ B := by
    intro a ha
    simpa only [Metric.mem_closedBall, dist_zero_right] using hKB ha
  have hint := integrable_logKernel_of_norm_gt hK μ B hbound hzB
  unfold logPotential
  calc
    m = ∫ _a : K, m ∂μ := by simp
    _ ≤ ∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂μ := by
      apply integral_mono (integrable_const m) hint
      intro a
      have hlower := norm_sub_coe_lower_bound B hbound z a
      have hexp : Real.exp m < ‖z - (a : ℂ)‖ := by linarith
      exact (by simpa only [Real.log_exp] using
        Real.log_lt_log (Real.exp_pos m) hexp :
          m < Real.log ‖z - (a : ℂ)‖).le

theorem logPotential_lower_everywhere_of_measureSupport
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    [NullSingletonClass μ.toMeasure] (m : ℝ)
    (hsupport : ∀ q : K, q ∈ μ.toMeasure.support →
      (m : EReal) ≤ logPotentialE μ.toMeasure (q : ℂ)) :
    ∀ z : ℂ, m ≤ logPotential μ.toMeasure z := by
  have hμne : μ.toMeasure ≠ 0 := by
    intro hzero
    have hzero_univ : μ.toMeasure Set.univ = 0 := by rw [hzero]; rfl
    have hone_univ : μ.toMeasure Set.univ = 1 := measure_univ
    rw [hone_univ] at hzero_univ
    exact one_ne_zero hzero_univ
  apply global_minimum_principle_of_circleAverage
    (S := complexMeasureSupport μ.toMeasure)
    (f := logPotential μ.toMeasure) (m := m)
    (isCompact_complexMeasureSupport hK μ.toMeasure)
  · exact continuousOn_logPotential_compl_complexMeasureSupport
      hK μ.toMeasure hμne
  · intro c R hR hclosed
    exact circleAverage_logPotential_eq_of_closedBall_subset_compl_support
      hK μ.toMeasure c R hR hclosed
  · intro δ hδ
    exact exists_open_logPotential_lower_near_measureSupport
      hK μ m hsupport hδ
  · exact exists_logPotential_lower_at_infinity hK μ.toMeasure m

theorem logEnergy_toReal_le_logPotential_of_equilibrium
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ) :
    ∀ z : ℂ, (logEnergy μ).toReal ≤ logPotential μ.toMeasure z := by
  let _ : NullSingletonClass μ.toMeasure :=
    nullSingletonClass_of_nonnegative_logEnergy hK μ henergy
  apply logPotential_lower_everywhere_of_measureSupport hK μ
    (logEnergy μ).toReal
  intro q hq
  exact logEnergy_toReal_le_logPotentialE_on_measureSupport
    hK μ hmax henergy hq

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter

theorem ae_logPotentialE_eq_coe_logPotential_of_prod_integrable
    {K E : Set ℂ} (hE : IsCompact E)
    (μ : Measure K) [IsFiniteMeasure μ] [NullSingletonClass μ]
    (σ : Measure E) [IsFiniteMeasure σ]
    (hprod : Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ)) :
    (fun a : K => logPotentialE σ (a : ℂ)) =ᵐ[μ]
      (fun a => (logPotential σ (a : ℂ) : EReal)) := by
  have hdiagMeas : MeasurableSet
      {p : E × K | (p.1 : ℂ) ≠ (p.2 : ℂ)} := by
    have hclosed : IsClosed {p : E × K | (p.1 : ℂ) = (p.2 : ℂ)} :=
      isClosed_eq (continuous_subtype_val.comp continuous_fst)
        (continuous_subtype_val.comp continuous_snd)
    have heq : {p : E × K | (p.1 : ℂ) ≠ (p.2 : ℂ)} =
        {p : E × K | (p.1 : ℂ) = (p.2 : ℂ)}ᶜ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
    rw [heq]
    exact hclosed.isOpen_compl.measurableSet
  have hdiagLeft : ∀ᵐ z : E ∂σ, ∀ᵐ a : K ∂μ,
      (z : ℂ) ≠ (a : ℂ) := by
    filter_upwards with z
    exact (ae_subtype_coe_ne μ (z : ℂ)).mono fun a ha => Ne.symm ha
  have hdiagRight : ∀ᵐ a : K ∂μ, ∀ᵐ z : E ∂σ,
      (z : ℂ) ≠ (a : ℂ) :=
    (Measure.ae_ae_comm hdiagMeas).mp hdiagLeft
  filter_upwards [hprod.prod_left_ae, hdiagRight] with a hint hdiag
  apply logPotentialE_eq_coe_logPotential_of_integrable hE σ (a : ℂ)
  · simpa only [norm_sub_rev] using hint
  · exact hdiag

theorem exists_logPotential_sub_truncatedLogPotential_lower_at_infinity
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (M : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      -δ ≤ logPotential μ z - truncatedLogPotential σ M z := by
  obtain ⟨BK, hKBK⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨BE, hEBE⟩ := hE.isBounded.subset_closedBall (0 : ℂ)
  let B : ℝ := max (max BK BE) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hKbound : ∀ a ∈ K, ‖a‖ ≤ B := by
    intro a ha
    have ha' := hKBK ha
    rw [Metric.mem_closedBall, dist_zero_right] at ha'
    exact ha'.trans (le_max_left _ _ |>.trans (le_max_left _ _))
  have hEbound : ∀ a ∈ E, ‖a‖ ≤ B := by
    intro a ha
    have ha' := hEBE ha
    rw [Metric.mem_closedBall, dist_zero_right] at ha'
    exact ha'.trans (le_max_right _ _ |>.trans (le_max_left _ _))
  let t : ℝ := Real.exp δ - 1
  have ht : 0 < t := by
    dsimp [t]
    exact sub_pos.mpr (Real.one_lt_exp_iff.mpr hδ)
  let A : ℝ := 2 * B / t + 1
  have hA : 0 < A := by
    dsimp [A]
    have : 0 ≤ 2 * B / t := div_nonneg (mul_nonneg (by norm_num) hB) ht.le
    linarith
  let C : ℝ := Real.exp (-M) + 1
  have hC : 0 < C := by dsimp [C]; positivity
  let R : ℝ := B + max A C + 1
  have hR : 0 < R := by
    dsimp [R]
    have := hA.trans_le (le_max_left A C)
    linarith
  refine ⟨R, hR, ?_⟩
  intro z hz
  let r : ℝ := ‖z‖
  have hgapA : A < r - B := by
    dsimp [R, r] at hz
    have hmax : A ≤ max A C := le_max_left _ _
    linarith
  have hgapC : C < r - B := by
    dsimp [R, r] at hz
    have hmax : C ≤ max A C := le_max_right _ _
    linarith
  have hgap : 0 < r - B := hA.trans (hgapA)
  have hrB : B < r := sub_pos.mp hgap
  have hsum : 0 < r + B := by linarith
  have hfloor : Real.exp (-M) ≤ r - B := by
    dsimp [C] at hgapC
    linarith
  have htwo_div_gap : 2 * B / (r - B) ≤ t := by
    have htwo_div_t : 2 * B / t ≤ r - B := by
      dsimp [A] at hgapA
      linarith
    have hmul : 2 * B ≤ (r - B) * t :=
      (div_le_iff₀ ht).mp htwo_div_t
    apply (div_le_iff₀ hgap).mpr
    nlinarith
  have hratio_eq : (r + B) / (r - B) = 1 + 2 * B / (r - B) := by
    field_simp [ne_of_gt hgap]
    ring
  have hratio : (r + B) / (r - B) ≤ Real.exp δ := by
    rw [hratio_eq]
    dsimp [t] at htwo_div_gap
    linarith
  have hratio_pos : 0 < (r + B) / (r - B) := div_pos hsum hgap
  have hlogratio := Real.log_le_log hratio_pos hratio
  rw [Real.log_div (ne_of_gt hsum) (ne_of_gt hgap), Real.log_exp] at hlogratio
  have hlogbound : -δ ≤ Real.log (r - B) - Real.log (r + B) := by
    linarith
  have hμint : Integrable
      (fun a : K => Real.log ‖z - (a : ℂ)‖) μ :=
    integrable_logKernel_of_norm_gt hK μ B hKbound hrB
  have hμlower : Real.log (r - B) ≤ logPotential μ z := by
    unfold logPotential
    calc
      Real.log (r - B) = ∫ _a : K, Real.log (r - B) ∂μ := by simp
      _ ≤ ∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂μ := by
        apply integral_mono (integrable_const _) hμint
        intro a
        have hlower := norm_sub_coe_lower_bound B hKbound z a
        apply Real.log_le_log hgap
        simpa only [r] using hlower
  have hσint : Integrable
      (fun a : E => truncatedLogKernel M z (a : ℂ)) σ := by
    let _ : CompactSpace E := isCompact_iff_compactSpace.mp hE
    exact integrableOn_univ.mp <|
      ((continuous_truncatedLogKernel M).comp
        (continuous_const.prodMk continuous_subtype_val)).continuousOn.integrableOn_compact
          isCompact_univ
  have hσupper : truncatedLogPotential σ M z ≤ Real.log (r + B) := by
    unfold truncatedLogPotential
    calc
      (∫ a : E, truncatedLogKernel M z (a : ℂ) ∂σ) ≤
          ∫ _a : E, Real.log (r + B) ∂σ := by
        apply integral_mono hσint (integrable_const _)
        intro a
        have hlower := norm_sub_coe_lower_bound B hEbound z a
        have hnormlower : Real.exp (-M) ≤ ‖z - (a : ℂ)‖ :=
          hfloor.trans (by simpa only [r] using hlower)
        have hnormupper : ‖z - (a : ℂ)‖ ≤ r + B := by
          calc
            ‖z - (a : ℂ)‖ ≤ ‖z‖ + ‖(a : ℂ)‖ := norm_sub_le _ _
            _ ≤ r + B := by
              simpa only [r] using
                (add_le_add_right (hEbound a a.property) ‖z‖)
        unfold truncatedLogKernel
        change Real.log (max ‖z - (a : ℂ)‖ (Real.exp (-M))) ≤
          Real.log (r + B)
        rw [max_eq_left hnormlower]
        exact Real.log_le_log
          (lt_of_lt_of_le (Real.exp_pos (-M)) hnormlower) hnormupper
      _ = Real.log (r + B) := by simp
  linarith

theorem exists_logPotential_sub_logPotential_lower_at_infinity
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ z : ℂ, R ≤ ‖z‖ →
      -δ ≤ logPotential μ z - logPotential σ z := by
  obtain ⟨R₀, hR₀, hbase⟩ :=
    exists_logPotential_sub_truncatedLogPotential_lower_at_infinity
      hK hE μ σ 0 hδ
  obtain ⟨B, hEB⟩ := hE.isBounded.subset_closedBall (0 : ℂ)
  have hEbound : ∀ a ∈ E, ‖a‖ ≤ B := by
    intro a ha
    simpa only [Metric.mem_closedBall, dist_zero_right] using hEB ha
  let R : ℝ := max R₀ (B + 1)
  have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hzR₀ : R₀ ≤ ‖z‖ := (le_max_left R₀ (B + 1)).trans hz
  have hzB : B + 1 ≤ ‖z‖ := (le_max_right R₀ (B + 1)).trans hz
  have heq : truncatedLogPotential σ 0 z = logPotential σ z := by
    unfold truncatedLogPotential logPotential
    apply integral_congr_ae
    filter_upwards [] with a
    have hlower := norm_sub_coe_lower_bound B hEbound z a
    have hone : 1 ≤ ‖z - (a : ℂ)‖ := by linarith
    unfold truncatedLogKernel
    rw [neg_zero, Real.exp_zero, max_eq_left hone]
  have hzbase := hbase z hzR₀
  rw [heq] at hzbase
  exact hzbase

end Erdos1040

namespace Erdos1040

open Set MeasureTheory TopologicalSpace
open scoped Distributions LineDeriv

theorem integrableOn_logNorm_closedBall_one :
    IntegrableOn (fun z : ℂ => Real.log ‖z‖) (Metric.closedBall 0 1) volume := by
  let I : Set ℝ := Icc (-1) 1
  let Q : Set (ℝ × ℝ) := I ×ˢ I
  let e : ℂ ≃ᵐ ℝ × ℝ := Complex.measurableEquivRealProd
  let f : ℝ × ℝ → ℝ := fun p => Real.log ‖e.symm p‖
  let g : ℝ × ℝ → ℝ := fun p => |Real.log p.1| + |Real.log 2|
  have hlogI : IntegrableOn Real.log I volume := by
    apply (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp
    exact intervalIntegral.intervalIntegrable_log'
  have hlogAbs : Integrable (fun x : ℝ => |Real.log x|)
      (volume.restrict I) := by
    exact hlogI.abs
  have hg : Integrable g ((volume.restrict I).prod (volume.restrict I)) := by
    exact (hlogAbs.comp_fst (volume.restrict I)).add (integrable_const _)
  have hfmeas : AEStronglyMeasurable f
      ((volume.restrict I).prod (volume.restrict I)) := by
    apply Measurable.aestronglyMeasurable
    dsimp [f]
    fun_prop
  have hImeas : MeasurableSet I := by
    dsimp [I]
    exact measurableSet_Icc
  have hboundMeas : MeasurableSet {p : ℝ × ℝ | ‖f p‖ ≤ g p} := by
    apply measurableSet_le
    · dsimp [f]
      fun_prop
    · dsimp [g]
      fun_prop
  have hbound : ∀ᵐ p ∂((volume.restrict I).prod (volume.restrict I)),
      ‖f p‖ ≤ g p := by
    rw [Measure.ae_prod_iff_ae_ae hboundMeas]
    filter_upwards [ae_restrict_mem hImeas,
      (volume.restrict I).ae_ne (0 : ℝ)] with x hxI hx
    filter_upwards [ae_restrict_mem hImeas] with y hyI
    let z : ℂ := e.symm (x, y)
    have hzx : z.re = x := by rfl
    have hzy : z.im = y := by rfl
    have hz0 : z ≠ 0 := by
      intro hz
      have : z.re = 0 := by rw [hz]; rfl
      exact hx (hzx ▸ this)
    have hxn : |x| ≤ ‖z‖ := by simpa only [hzx] using Complex.abs_re_le_norm z
    have hzn : ‖z‖ ≤ 2 := by
      calc
        ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
        _ ≤ 2 := by
          have hxabs : |x| ≤ 1 := by simpa only [I, mem_Icc] using abs_le.mpr hxI
          have hyabs : |y| ≤ 1 := by simpa only [I, mem_Icc] using abs_le.mpr hyI
          calc
            |z.re| + |z.im| = |x| + |y| := by rw [hzx, hzy]
            _ ≤ 1 + 1 := add_le_add hxabs hyabs
            _ = 2 := by norm_num
    have hlogLower : Real.log |x| ≤ Real.log ‖z‖ :=
      Real.log_le_log (abs_pos.mpr hx) hxn
    have hlogUpper : Real.log ‖z‖ ≤ Real.log 2 :=
      Real.log_le_log (norm_pos_iff.mpr hz0) hzn
    change |Real.log ‖z‖| ≤ |Real.log x| + |Real.log 2|
    rw [← Real.log_abs x]
    apply abs_le.mpr
    constructor
    · calc
        -(|Real.log (|x|)| + |Real.log 2|) ≤ -|Real.log (|x|)| := by
          linarith [abs_nonneg (Real.log 2)]
        _ ≤ Real.log (|x|) := neg_abs_le _
        _ ≤ Real.log ‖z‖ := by simpa only using hlogLower
    · calc
        Real.log ‖z‖ ≤ Real.log 2 := hlogUpper
        _ ≤ |Real.log 2| := le_abs_self _
        _ ≤ |Real.log (|x|)| + |Real.log 2| := by
          linarith [abs_nonneg (Real.log (|x|))]
  have hfQ : IntegrableOn f Q (volume.prod volume) := by
    rw [IntegrableOn, ← Measure.prod_restrict]
    exact hg.mono' hfmeas hbound
  have hfe : IntegrableOn (f ∘ e) (e ⁻¹' Q) volume :=
    (Complex.volume_preserving_equiv_real_prod.integrableOn_comp_preimage
      e.measurableEmbedding).mpr hfQ
  have hball : Metric.closedBall (0 : ℂ) 1 ⊆ e ⁻¹' Q := by
    intro z hz
    have hnorm : ‖z‖ ≤ 1 := by simpa [Metric.mem_closedBall] using hz
    have hre : |z.re| ≤ 1 := (Complex.abs_re_le_norm z).trans hnorm
    have him : |z.im| ≤ 1 := (Complex.abs_im_le_norm z).trans hnorm
    change (z.re, z.im) ∈ I ×ˢ I
    exact ⟨by simpa only [I, mem_Icc] using abs_le.mp hre,
      by simpa only [I, mem_Icc] using abs_le.mp him⟩
  have hfinal := hfe.mono_set hball
  simpa [f, e, Function.comp_def] using hfinal

theorem integrableOn_logKernel_closedBall_one (a : ℂ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z - a‖)
      (Metric.closedBall a 1) volume := by
  let τ : ℂ → ℂ := fun z => z + a
  have hτ : MeasurePreserving τ volume volume :=
    measurePreserving_add_right volume a
  have hemb : MeasurableEmbedding τ :=
    (Homeomorph.addRight a).isClosedEmbedding.measurableEmbedding
  apply (hτ.integrableOn_comp_preimage hemb).mp
  simpa [τ, Function.comp_def]
    using integrableOn_logNorm_closedBall_one

theorem integrableOn_logKernel_closedBall (a : ℂ) (R : ℝ) :
    IntegrableOn (fun z : ℂ => Real.log ‖z - a‖)
      (Metric.closedBall a R) volume := by
  by_cases hR : R ≤ 1
  · exact (integrableOn_logKernel_closedBall_one a).mono_set
      (Metric.closedBall_subset_closedBall hR)
  · have hR' : 1 < R := lt_of_not_ge hR
    let A : Set ℂ := Metric.closedBall a R \ Metric.ball a (1 / 2 : ℝ)
    have hAcompact : IsCompact A :=
      (isCompact_closedBall a R).diff Metric.isOpen_ball
    have hAcont : ContinuousOn (fun z : ℂ => Real.log ‖z - a‖) A := by
      apply ContinuousOn.log
      · fun_prop
      · intro z hz
        have hdist : 1 / 2 ≤ dist z a := by
          apply le_of_not_gt
          intro hlt
          exact hz.2 (Metric.mem_ball.mpr hlt)
        intro hzero
        have hza : z = a := sub_eq_zero.mp (norm_eq_zero.mp hzero)
        linarith [dist_eq_zero.mpr hza]
    have hAint : IntegrableOn (fun z : ℂ => Real.log ‖z - a‖) A volume :=
      hAcont.integrableOn_compact hAcompact
    have hcover : Metric.closedBall a R ⊆ Metric.closedBall a 1 ∪ A := by
      intro z hz
      by_cases hz1 : z ∈ Metric.closedBall a 1
      · exact Or.inl hz1
      · apply Or.inr
        refine ⟨hz, ?_⟩
        have hdist : 1 < dist z a := by
          simpa only [Metric.mem_closedBall, not_le] using hz1
        intro hzball
        have := Metric.mem_ball.mp hzball
        linarith
    exact ((integrableOn_logKernel_closedBall_one a).union hAint).mono_set hcover

theorem locallyIntegrable_logKernel (a : ℂ) :
    LocallyIntegrable (fun z : ℂ => Real.log ‖z - a‖) volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hKR⟩ := hK.isBounded.subset_closedBall a
  exact (integrableOn_logKernel_closedBall a R).mono_set hKR

abbrev complexPlane : Opens ℂ := ⟨Set.univ, isOpen_univ⟩

noncomputable def logKernelDistribution (a : ℂ) : 𝓓'(complexPlane, ℝ) :=
  TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℝ ℝ) volume (fun z : ℂ => Real.log ‖z - a‖)

noncomputable def testFunctionLaplacian (φ : 𝓓(complexPlane, ℝ)) :
    𝓓(complexPlane, ℝ) :=
  ∂_{(1 : ℂ)} (∂_{(1 : ℂ)} φ) +
    ∂_{Complex.I} (∂_{Complex.I} φ)

noncomputable def distributionLaplacian (T : 𝓓'(complexPlane, ℝ)) :
    𝓓'(complexPlane, ℝ) :=
  ∂_{(1 : ℂ)} (∂_{(1 : ℂ)} T) +
    ∂_{Complex.I} (∂_{Complex.I} T)

theorem distributionLaplacian_apply
    (T : 𝓓'(complexPlane, ℝ)) (φ : 𝓓(complexPlane, ℝ)) :
    distributionLaplacian T φ = T (testFunctionLaplacian φ) := by
  simp [distributionLaplacian, testFunctionLaplacian,
    Distribution.lineDerivOp_apply_apply]

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology Module Bornology

noncomputable def radialLogMollifier (ε r : ℝ) : ℝ :=
  2 * ε ^ 2 * r / (r ^ 2 + ε ^ 2) ^ 2

theorem integral_Ioi_radialLogMollifier {ε : ℝ} (hε : 0 < ε) :
    ∫ r in Ioi (0 : ℝ), radialLogMollifier ε r = 1 := by
  let F : ℝ → ℝ := (fun _ => -(ε ^ 2)) / fun r => r ^ 2 + ε ^ 2
  have hden : ∀ r : ℝ, r ^ 2 + ε ^ 2 ≠ 0 := by
    intro r
    positivity
  have hderiv : ∀ r ∈ Ici (0 : ℝ),
      HasDerivAt F (radialLogMollifier ε r) r := by
    intro r _hr
    have hraw : HasDerivAt F
        ((0 * (r ^ 2 + ε ^ 2) - (-(ε ^ 2)) * (2 * r ^ (2 - 1))) /
          (r ^ 2 + ε ^ 2) ^ 2) r := by
      simpa only [F, Pi.div_apply, Pi.add_apply, Pi.pow_apply, id_eq,
        Nat.cast_ofNat, mul_one] using
        ((hasDerivAt_const r (-(ε ^ 2))).div
          ((hasDerivAt_id r).pow 2 |>.add_const (ε ^ 2)) (hden r))
    convert hraw using 1
    dsimp [radialLogMollifier]
    norm_num
    ring
  have hnonneg : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ radialLogMollifier ε r := by
    intro r hr
    dsimp [radialLogMollifier]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg ε)) hr.le)
      (sq_nonneg _)
  have hlim : Tendsto F atTop (𝓝 0) := by
    dsimp [F]
    apply tendsto_const_nhds.neg.div_atTop
    exact tendsto_atTop_add_const_right atTop (ε ^ 2)
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0))
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hderiv hnonneg hlim
  simpa [F, radialLogMollifier, hε.ne'] using h

noncomputable def planarLogMollifier (ε : ℝ) (z : ℂ) : ℝ :=
  2 * ε ^ 2 / (‖z‖ ^ 2 + ε ^ 2) ^ 2

noncomputable def realPlanarLogMollifier (ε : ℝ) (p : ℝ × ℝ) : ℝ :=
  2 * ε ^ 2 / (p.1 ^ 2 + p.2 ^ 2 + ε ^ 2) ^ 2

theorem integral_planarLogMollifier {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℂ, planarLogMollifier ε z ∂volume = 2 * Real.pi := by
  rw [← Complex.integral_comp_polarCoord_symm]
  rw [polarCoord_target]
  have heq : EqOn
      (fun p : ℝ × ℝ => p.1 • planarLogMollifier ε (Complex.polarCoord.symm p))
      (fun p : ℝ × ℝ => radialLogMollifier ε p.1)
      (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi) := by
    intro p hp
    change p.1 * (2 * ε ^ 2 / (‖Complex.polarCoord.symm p‖ ^ 2 + ε ^ 2) ^ 2) =
      2 * ε ^ 2 * p.1 / (p.1 ^ 2 + ε ^ 2) ^ 2
    rw [Complex.norm_polarCoord_symm, abs_of_pos hp.1]
    ring
  rw [setIntegral_congr_fun
    (measurableSet_Ioi.prod measurableSet_Ioo) heq]
  calc
    (∫ p : ℝ × ℝ in Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
        radialLogMollifier ε p.1 ∂(volume.prod volume)) =
        (∫ r in Ioi (0 : ℝ), radialLogMollifier ε r) *
          ∫ _θ : ℝ in Ioo (-Real.pi) Real.pi, 1 := by
      simpa only [mul_one] using
        (setIntegral_prod_mul (radialLogMollifier ε) (fun _θ : ℝ => (1 : ℝ))
          (Ioi (0 : ℝ)) (Ioo (-Real.pi) Real.pi))
    _ = 1 * (2 * Real.pi) := by
      rw [integral_Ioi_radialLogMollifier hε]
      simp [Real.volume_real_Ioo, Real.pi_pos.le]
      ring
    _ = 2 * Real.pi := one_mul _

noncomputable def unitPlanarLogMollifier (z : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * planarLogMollifier 1 z

theorem unitPlanarLogMollifier_nonneg (z : ℂ) :
    0 ≤ unitPlanarLogMollifier z := by
  dsimp [unitPlanarLogMollifier, planarLogMollifier]
  positivity

theorem integral_unitPlanarLogMollifier :
    ∫ z : ℂ, unitPlanarLogMollifier z ∂volume = 1 := by
  rw [show unitPlanarLogMollifier =
      fun z : ℂ => (2 * Real.pi)⁻¹ * planarLogMollifier 1 z by rfl]
  rw [integral_const_mul, integral_planarLogMollifier (by norm_num)]
  field_simp [Real.pi_ne_zero]

theorem tendsto_unitPlanarLogMollifier_decay :
    Tendsto
      (fun z : ℂ => ‖z‖ ^ finrank ℝ ℂ * unitPlanarLogMollifier z)
      (cobounded ℂ) (𝓝 0) := by
  have hu : Tendsto (fun r : ℝ => (r ^ 2)⁻¹) atTop (𝓝 0) :=
    (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)).inv_tendsto_atTop
  have hden : Tendsto
      (fun r : ℝ => Real.pi * (1 + (r ^ 2)⁻¹) ^ 2)
      atTop (𝓝 (Real.pi * (1 + 0) ^ 2)) :=
    tendsto_const_nhds.mul ((tendsto_const_nhds.add hu).pow 2)
  have hquot : Tendsto
      (fun r : ℝ => (r ^ 2)⁻¹ / (Real.pi * (1 + (r ^ 2)⁻¹) ^ 2))
      atTop (𝓝 0) := by
    convert hu.div hden (by positivity [Real.pi_pos]) using 1
    · rfl
    · norm_num [Real.pi_ne_zero]
  have hscalar : Tendsto
      (fun r : ℝ => r ^ 2 * ((2 * Real.pi)⁻¹ *
        (2 * 1 ^ 2 / (r ^ 2 + 1 ^ 2) ^ 2)))
      atTop (𝓝 0) := by
    apply hquot.congr'
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with r hr
    have hr0 : r ≠ 0 := ne_of_gt hr
    field_simp [hr0, Real.pi_ne_zero]
  convert hscalar.comp (tendsto_norm_cobounded_atTop (E := ℂ)) using 1
  · funext z
    rw [Complex.finrank_real_complex]
    rfl

theorem tendsto_scaled_unitPlanarLogMollifier
    {g : ℂ → ℝ} (hg : Integrable g volume) (hcg : ContinuousAt g 0) :
    Tendsto
      (fun c : ℝ => ∫ z : ℂ,
        (c ^ 2 * unitPlanarLogMollifier (c • z)) * g z ∂volume)
      atTop (𝓝 (g 0)) := by
  simpa only [Complex.finrank_real_complex, smul_eq_mul] using
    (tendsto_integral_comp_smul_smul_of_integrable
      unitPlanarLogMollifier_nonneg integral_unitPlanarLogMollifier
      tendsto_unitPlanarLogMollifier_decay hg hcg)

theorem planarLogMollifier_inv_eq_scaled {c : ℝ} (hc : c ≠ 0) (z : ℂ) :
    planarLogMollifier c⁻¹ z =
      (2 * Real.pi) * (c ^ 2 * unitPlanarLogMollifier (c • z)) := by
  dsimp [planarLogMollifier, unitPlanarLogMollifier]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hc, Real.pi_ne_zero]

theorem tendsto_integral_planarLogMollifier_inv_mul
    {g : ℂ → ℝ} (hg : Integrable g volume) (hcg : ContinuousAt g 0) :
    Tendsto
      (fun c : ℝ => ∫ z : ℂ, planarLogMollifier c⁻¹ z * g z ∂volume)
      atTop (𝓝 ((2 * Real.pi) * g 0)) := by
  have hpeak := tendsto_scaled_unitPlanarLogMollifier hg hcg
  have hmul : Tendsto
      (fun c : ℝ => (2 * Real.pi) *
        ∫ z : ℂ, (c ^ 2 * unitPlanarLogMollifier (c • z)) * g z ∂volume)
      atTop (𝓝 ((2 * Real.pi) * g 0)) :=
    tendsto_const_nhds.mul hpeak
  apply hmul.congr'
  filter_upwards [Ioi_mem_atTop (0 : ℝ)] with c hc
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  rw [planarLogMollifier_inv_eq_scaled hc.ne']
  ring

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

noncomputable local instance regularizedRealAddCommGroup : AddCommGroup ℝ :=
  Real.normedAddCommGroup.toAddCommGroup

noncomputable local instance regularizedRealModule : Module ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toModule

noncomputable local instance regularizedRealNormedSpace : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

noncomputable def normSqFDeriv (z : ℂ) : ℂ →L[ℝ] ℝ :=
  2 • innerSL ℝ z

noncomputable def regularizedLogKernel (ε : ℝ) (z : ℂ) : ℝ :=
  (1 / 2 : ℝ) • Real.log (Complex.normSq z + ε ^ 2)

noncomputable def regularizedLogKernelLineDeriv (ε : ℝ) (z v : ℂ) : ℝ :=
  (1 / 2 : ℝ) • (2 * ⟪z, v⟫ / (Complex.normSq z + ε ^ 2))

theorem hasLineDerivAt_regularizedLogKernel {ε : ℝ} (hε : ε ≠ 0) (z v : ℂ) :
    HasLineDerivAt ℝ (regularizedLogKernel ε)
      (regularizedLogKernelLineDeriv ε z v) z v := by
  have hden : Complex.normSq z + ε ^ 2 ≠ 0 := by
    nlinarith [Complex.normSq_nonneg z, sq_pos_of_ne_zero hε]
  rw [HasLineDerivAt]
  have hpath : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hsq : HasDerivAt (fun t : ℝ => ‖z + t • v‖ ^ 2)
      (2 * ⟪z, v⟫) 0 := by
    simpa using hpath.norm_sq
  have hnormSq : HasDerivAt (fun t : ℝ => Complex.normSq (z + t • v))
      (2 * ⟪z, v⟫) 0 := by
    simpa only [Complex.normSq_eq_norm_sq] using hsq
  have hinner := hnormSq.add_const (ε ^ 2)
  have hlog := hinner.log (by simpa using hden)
  have hmul := hlog.const_smul (1 / 2 : ℝ)
  simp only [regularizedLogKernelLineDeriv]
  convert hmul using 1
  · ext t
    rfl
  · rw [zero_smul, add_zero]

noncomputable def regularizedLogKernelSecondLineDeriv (ε : ℝ) (z v : ℂ) : ℝ :=
  (1 / 2 : ℝ) •
    (((2 * ⟪v, v⟫) * (Complex.normSq z + ε ^ 2) -
        (2 * ⟪z, v⟫) * (2 * ⟪z, v⟫)) /
      (Complex.normSq z + ε ^ 2) ^ 2)

theorem hasLineDerivAt_regularizedLogKernelLineDeriv
    {ε : ℝ} (hε : ε ≠ 0) (z v : ℂ) :
    HasLineDerivAt ℝ (fun w => regularizedLogKernelLineDeriv ε w v)
      (regularizedLogKernelSecondLineDeriv ε z v) z v := by
  have hden : Complex.normSq z + ε ^ 2 ≠ 0 := by
    nlinarith [Complex.normSq_nonneg z, sq_pos_of_ne_zero hε]
  rw [HasLineDerivAt]
  have hpath : HasDerivAt (fun t : ℝ => z + t • v) v 0 := by
    simpa only [id_eq, one_smul] using
      ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add z
  have hconst : HasDerivAt (fun _t : ℝ => v) 0 0 := hasDerivAt_const _ _
  have hinner : HasDerivAt (fun t : ℝ => ⟪z + t • v, v⟫) ⟪v, v⟫ 0 := by
    simpa only [inner_zero_right, zero_add] using hpath.inner ℝ hconst
  have hnum : HasDerivAt (fun t : ℝ => 2 * ⟪z + t • v, v⟫)
      (2 * ⟪v, v⟫) 0 := hinner.const_mul 2
  have hsq : HasDerivAt (fun t : ℝ => ‖z + t • v‖ ^ 2)
      (2 * ⟪z, v⟫) 0 := by
    simpa using hpath.norm_sq
  have hnormSq : HasDerivAt (fun t : ℝ => Complex.normSq (z + t • v))
      (2 * ⟪z, v⟫) 0 := by
    simpa only [Complex.normSq_eq_norm_sq] using hsq
  have hdenPath := hnormSq.add_const (ε ^ 2)
  have hquot := hnum.div hdenPath (by simpa using hden)
  have hmul := hquot.const_smul (1 / 2 : ℝ)
  simp only [regularizedLogKernelSecondLineDeriv]
  convert hmul using 1
  · ext t
    rfl
  · rw [zero_smul, add_zero]

theorem regularizedLogKernel_secondLineDeriv_sum
    {ε : ℝ} (hε : ε ≠ 0) (z : ℂ) :
    regularizedLogKernelSecondLineDeriv ε z 1 +
        regularizedLogKernelSecondLineDeriv ε z Complex.I =
      planarLogMollifier ε z := by
  have hden : Complex.normSq z + ε ^ 2 ≠ 0 := by
    nlinarith [Complex.normSq_nonneg z, sq_pos_of_ne_zero hε]
  simp only [regularizedLogKernelSecondLineDeriv, planarLogMollifier]
  rw [show ‖z‖ ^ 2 = Complex.normSq z by
    exact (Complex.normSq_eq_norm_sq z).symm]
  norm_num [RCLike.inner_apply, Complex.normSq_apply]
  field_simp
  ring

theorem continuous_regularizedLogKernel {ε : ℝ} (hε : ε ≠ 0) :
    Continuous (regularizedLogKernel ε) := by
  have hden : ∀ z : ℂ, Complex.normSq z + ε ^ 2 ≠ 0 := by
    intro z
    nlinarith [Complex.normSq_nonneg z, sq_pos_of_ne_zero hε]
  have h := ((Complex.continuous_normSq.add continuous_const).log hden).const_mul
    (1 / 2 : ℝ)
  convert h using 1
  ext z
  rfl

theorem continuous_regularizedLogKernelLineDeriv
    {ε : ℝ} (hε : ε ≠ 0) (v : ℂ) :
    Continuous (fun z => regularizedLogKernelLineDeriv ε z v) := by
  have hden : ∀ z : ℂ, Complex.normSq z + ε ^ 2 ≠ 0 := by
    intro z
    nlinarith [Complex.normSq_nonneg z, sq_pos_of_ne_zero hε]
  have hi : Continuous (fun z : ℂ => ⟪z, v⟫) := by fun_prop
  have hnum : Continuous (fun z : ℂ => 2 * ⟪z, v⟫) := hi.const_mul 2
  have h := (hnum.div
    (Complex.continuous_normSq.add continuous_const) hden).const_mul (1 / 2 : ℝ)
  convert h using 1
  ext z
  rfl

theorem continuous_regularizedLogKernelSecondLineDeriv
    {ε : ℝ} (hε : ε ≠ 0) (v : ℂ) :
    Continuous (fun z => regularizedLogKernelSecondLineDeriv ε z v) := by
  have hden : ∀ z : ℂ, Complex.normSq z + ε ^ 2 ≠ 0 := by
    intro z
    nlinarith [Complex.normSq_nonneg z, sq_pos_of_ne_zero hε]
  have hi : Continuous (fun z : ℂ => ⟪z, v⟫) := by fun_prop
  have hD : Continuous (fun z : ℂ => Complex.normSq z + ε ^ 2) :=
    Complex.continuous_normSq.add continuous_const
  have hq : Continuous (fun z : ℂ =>
      ((2 * ⟪v, v⟫) * (Complex.normSq z + ε ^ 2) -
          (2 * ⟪z, v⟫) * (2 * ⟪z, v⟫)) /
        (Complex.normSq z + ε ^ 2) ^ 2) := by
    apply Continuous.div
    · fun_prop
    · exact hD.pow 2
    · intro z
      exact pow_ne_zero _ (hden z)
  simpa only [regularizedLogKernelSecondLineDeriv, smul_eq_mul] using
    hq.const_mul (1 / 2 : ℝ)

theorem logNorm_eq_half_log_normSq (z : ℂ) :
    Real.log ‖z‖ = (1 / 2 : ℝ) * Real.log (Complex.normSq z) := by
  rw [Complex.normSq_eq_norm_sq, Real.log_pow]
  ring

theorem logNorm_le_regularizedLogKernel (ε : ℝ) (z : ℂ) (hz : z ≠ 0) :
    Real.log ‖z‖ ≤ regularizedLogKernel ε z := by
  rw [regularizedLogKernel, smul_eq_mul, logNorm_eq_half_log_normSq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log
  · exact Complex.normSq_pos.mpr hz
  · exact le_add_of_nonneg_right (sq_nonneg ε)

theorem regularizedLogKernel_le_one
    {ε : ℝ} (hε0 : ε ≠ 0) (hε : ε ^ 2 ≤ 1) (z : ℂ) :
    regularizedLogKernel ε z ≤ regularizedLogKernel 1 z := by
  rw [regularizedLogKernel, regularizedLogKernel, smul_eq_mul]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Real.log_le_log
  · nlinarith [Complex.normSq_nonneg z, sq_pos_of_ne_zero hε0]
  · norm_num at hε ⊢
    linarith

theorem tendsto_regularizedLogKernel_inv (z : ℂ) (hz : z ≠ 0) :
    Tendsto (fun c : ℝ => regularizedLogKernel c⁻¹ z) atTop
      (𝓝 (Real.log ‖z‖)) := by
  have hi : Tendsto (fun c : ℝ => c⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero
  have ha : Tendsto (fun c : ℝ => Complex.normSq z + c⁻¹ ^ 2) atTop
      (𝓝 (Complex.normSq z)) := by
    simpa using tendsto_const_nhds.add (hi.pow 2)
  have hlog : Tendsto
      (fun c : ℝ => Real.log (Complex.normSq z + c⁻¹ ^ 2)) atTop
      (𝓝 (Real.log (Complex.normSq z))) := by
    simpa [Function.comp_def] using
      (Real.continuousAt_log (Complex.normSq_pos.mpr hz).ne').tendsto.comp ha
  convert (tendsto_const_nhds.mul hlog :
      Tendsto (fun c : ℝ => (1 / 2 : ℝ) *
        Real.log (Complex.normSq z + c⁻¹ ^ 2)) atTop
        (𝓝 ((1 / 2 : ℝ) * Real.log (Complex.normSq z)))) using 1
  · ext c
    rfl
  · rw [Complex.normSq_eq_norm_sq, Real.log_pow]
    ring

theorem testFunction_hasLineDerivAt
    (φ : TestFunction complexPlane ℝ ⊤) (z v : ℂ) :
    HasLineDerivAt ℝ (φ : ℂ → ℝ)
      ((TestFunction.lineDerivCLM ℝ v φ : TestFunction complexPlane ℝ ⊤) z) z v := by
  have hd : DifferentiableAt ℝ (φ : ℂ → ℝ) z :=
    (φ.contDiff.differentiable (by simp)).differentiableAt
  rw [show (TestFunction.lineDerivCLM ℝ v φ : TestFunction complexPlane ℝ ⊤) z =
      fderiv ℝ (φ : ℂ → ℝ) z v by
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp), hd.lineDeriv_eq_fderiv]]
  exact hd.hasFDerivAt.hasLineDerivAt v

theorem integrable_mul_testFunction_of_continuous
    {f : ℂ → ℝ} (hf : Continuous f)
    (φ : TestFunction complexPlane ℝ ⊤) :
    Integrable (fun z => f z * φ z) volume := by
  exact (hf.mul φ.continuous).integrable_of_hasCompactSupport
    φ.hasCompactSupport.mul_left

theorem integrable_logNorm_mul_testFunction
    (φ : TestFunction complexPlane ℝ ⊤) :
    Integrable (fun z : ℂ => Real.log ‖z‖ * φ z) volume := by
  simpa only [sub_zero, smul_eq_mul] using
    (locallyIntegrable_logKernel 0).integrable_smul_right_of_hasCompactSupport
      φ.continuous φ.hasCompactSupport

theorem regularizedLogKernel_integrationByParts_once
    {ε : ℝ} (hε : ε ≠ 0) (v : ℂ)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, regularizedLogKernel ε z *
        ((TestFunction.lineDerivCLM ℝ v φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) =
      -∫ z : ℂ, regularizedLogKernelLineDeriv ε z v * φ z ∂volume := by
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := v)
  · exact integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernelLineDeriv hε v) φ
  · exact integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernel hε)
      (TestFunction.lineDerivCLM ℝ v φ)
  · exact integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernel hε) φ
  · intro z _hz
    exact hasLineDerivAt_regularizedLogKernel hε z v
  · intro z _hz
    exact testFunction_hasLineDerivAt φ z v

theorem regularizedLogKernelLineDeriv_integrationByParts_once
    {ε : ℝ} (hε : ε ≠ 0) (v : ℂ)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, regularizedLogKernelLineDeriv ε z v *
        ((TestFunction.lineDerivCLM ℝ v φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) =
      -∫ z : ℂ, regularizedLogKernelSecondLineDeriv ε z v * φ z ∂volume := by
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := v)
  · exact integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernelSecondLineDeriv hε v) φ
  · exact integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernelLineDeriv hε v)
      (TestFunction.lineDerivCLM ℝ v φ)
  · exact integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernelLineDeriv hε v) φ
  · intro z _hz
    exact hasLineDerivAt_regularizedLogKernelLineDeriv hε z v
  · intro z _hz
    exact testFunction_hasLineDerivAt φ z v

theorem regularizedLogKernel_integrationByParts_twice
    {ε : ℝ} (hε : ε ≠ 0) (v : ℂ)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, regularizedLogKernel ε z *
        ((TestFunction.lineDerivCLM ℝ v
          (TestFunction.lineDerivCLM ℝ v φ :
            TestFunction complexPlane ℝ ⊤) :
            TestFunction complexPlane ℝ ⊤) z) ∂volume) =
      ∫ z : ℂ, regularizedLogKernelSecondLineDeriv ε z v * φ z ∂volume := by
  rw [regularizedLogKernel_integrationByParts_once hε v
    (TestFunction.lineDerivCLM ℝ v φ)]
  rw [regularizedLogKernelLineDeriv_integrationByParts_once hε v φ]
  simp

theorem integral_regularizedLogKernel_mul_laplacian
    {ε : ℝ} (hε : ε ≠ 0)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, regularizedLogKernel ε z * testFunctionLaplacian φ z ∂volume) =
      ∫ z : ℂ, planarLogMollifier ε z * φ z ∂volume := by
  let D1 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) φ
  let D11 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) D1
  let DI : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I φ
  let DII : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I DI
  have hlap (z : ℂ) : testFunctionLaplacian φ z = D11 z + DII z := by
    rw [testFunctionLaplacian]
    rfl
  have hregD11 : Integrable (fun z : ℂ => regularizedLogKernel ε z * D11 z) volume :=
    integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernel hε) D11
  have hregDII : Integrable (fun z : ℂ => regularizedLogKernel ε z * DII z) volume :=
    integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernel hε) DII
  have hsecond1 : Integrable (fun z : ℂ =>
      regularizedLogKernelSecondLineDeriv ε z 1 * φ z) volume :=
    integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernelSecondLineDeriv hε 1) φ
  have hsecondI : Integrable (fun z : ℂ =>
      regularizedLogKernelSecondLineDeriv ε z Complex.I * φ z) volume :=
    integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernelSecondLineDeriv hε Complex.I) φ
  calc
    (∫ z : ℂ, regularizedLogKernel ε z * testFunctionLaplacian φ z ∂volume) =
        ∫ z : ℂ, (regularizedLogKernel ε z * D11 z +
          regularizedLogKernel ε z * DII z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hlap]
      ring
    _ = (∫ z : ℂ, regularizedLogKernel ε z * D11 z ∂volume) +
        ∫ z : ℂ, regularizedLogKernel ε z * DII z ∂volume := by
      rw [integral_add hregD11 hregDII]
    _ = (∫ z : ℂ, regularizedLogKernelSecondLineDeriv ε z 1 * φ z ∂volume) +
        ∫ z : ℂ, regularizedLogKernelSecondLineDeriv ε z Complex.I * φ z ∂volume := by
      rw [show D11 = TestFunction.lineDerivCLM ℝ (1 : ℂ)
          (TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
            TestFunction complexPlane ℝ ⊤) by rfl,
        show DII = TestFunction.lineDerivCLM ℝ Complex.I
          (TestFunction.lineDerivCLM ℝ Complex.I φ :
            TestFunction complexPlane ℝ ⊤) by rfl,
        regularizedLogKernel_integrationByParts_twice hε 1 φ,
        regularizedLogKernel_integrationByParts_twice hε Complex.I φ]
    _ = ∫ z : ℂ, (regularizedLogKernelSecondLineDeriv ε z 1 * φ z +
        regularizedLogKernelSecondLineDeriv ε z Complex.I * φ z) ∂volume := by
      rw [integral_add hsecond1 hsecondI]
    _ = ∫ z : ℂ, planarLogMollifier ε z * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [← add_mul, regularizedLogKernel_secondLineDeriv_sum hε]

theorem tendsto_integral_regularizedLogKernel_inv_mul
    (φ : TestFunction complexPlane ℝ ⊤) :
    Tendsto
      (fun c : ℝ => ∫ z : ℂ, regularizedLogKernel c⁻¹ z * φ z ∂volume)
      atTop (𝓝 (∫ z : ℂ, Real.log ‖z‖ * φ z ∂volume)) := by
  let bound : ℂ → ℝ := fun z =>
    ‖Real.log ‖z‖ * φ z‖ +
      ‖(regularizedLogKernel 1 z - Real.log ‖z‖) * φ z‖
  have hlog : Integrable (fun z : ℂ => Real.log ‖z‖ * φ z) volume :=
    integrable_logNorm_mul_testFunction φ
  have hreg1 : Integrable (fun z : ℂ => regularizedLogKernel 1 z * φ z) volume :=
    integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernel one_ne_zero) φ
  have hdiff : Integrable (fun z : ℂ =>
      (regularizedLogKernel 1 z - Real.log ‖z‖) * φ z) volume := by
    apply (hreg1.sub hlog).congr
    filter_upwards [] with z
    dsimp
    ring
  have hbound : Integrable bound volume := hlog.norm.add hdiff.norm
  apply tendsto_integral_filter_of_dominated_convergence bound
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with c hc
    have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    exact (integrable_mul_testFunction_of_continuous
      (continuous_regularizedLogKernel (inv_ne_zero hcpos.ne')) φ).aestronglyMeasurable
  · filter_upwards [Ici_mem_atTop (1 : ℝ)] with c hc
    filter_upwards [(volume : Measure ℂ).ae_ne (0 : ℂ)] with z hz
    have hcpos : 0 < c := lt_of_lt_of_le zero_lt_one hc
    have hlow : Real.log ‖z‖ ≤ regularizedLogKernel c⁻¹ z :=
      logNorm_le_regularizedLogKernel c⁻¹ z hz
    have hinv : c⁻¹ ≤ 1 := (inv_le_one₀ hcpos).mpr hc
    have hinvnonneg : 0 ≤ c⁻¹ := inv_nonneg.mpr hcpos.le
    have hinvsq : c⁻¹ ^ 2 ≤ 1 := by nlinarith
    have hupp : regularizedLogKernel c⁻¹ z ≤ regularizedLogKernel 1 z :=
      regularizedLogKernel_le_one (inv_ne_zero hcpos.ne') hinvsq z
    have hdiffnonneg : 0 ≤ regularizedLogKernel c⁻¹ z - Real.log ‖z‖ :=
      sub_nonneg.mpr hlow
    have hdiffle : regularizedLogKernel c⁻¹ z - Real.log ‖z‖ ≤
        regularizedLogKernel 1 z - Real.log ‖z‖ := sub_le_sub_right hupp _
    have hdiff1nonneg : 0 ≤ regularizedLogKernel 1 z - Real.log ‖z‖ :=
      hdiffnonneg.trans hdiffle
    dsimp only [bound]
    rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
    calc
      |regularizedLogKernel c⁻¹ z| * |φ z| ≤
          (|Real.log ‖z‖| +
            |regularizedLogKernel c⁻¹ z - Real.log ‖z‖|) * |φ z| := by
        gcongr
        calc
          |regularizedLogKernel c⁻¹ z| =
              |Real.log ‖z‖ +
                (regularizedLogKernel c⁻¹ z - Real.log ‖z‖)| := by ring_nf
          _ ≤ _ := abs_add_le _ _
      _ ≤ (|Real.log ‖z‖| +
            |regularizedLogKernel 1 z - Real.log ‖z‖|) * |φ z| := by
        gcongr
      _ = |Real.log ‖z‖| * |φ z| +
          |regularizedLogKernel 1 z - Real.log ‖z‖| * |φ z| := by ring
  · exact hbound
  · filter_upwards [(volume : Measure ℂ).ae_ne (0 : ℂ)] with z hz
    exact (tendsto_regularizedLogKernel_inv z hz).mul_const (φ z)

theorem integral_logNorm_mul_testFunctionLaplacian
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, Real.log ‖z‖ * testFunctionLaplacian φ z ∂volume) =
      (2 * Real.pi) * φ 0 := by
  have hleft := tendsto_integral_regularizedLogKernel_inv_mul
    (testFunctionLaplacian φ)
  have hφint : Integrable (φ : ℂ → ℝ) volume :=
    φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport
  have hright := tendsto_integral_planarLogMollifier_inv_mul
    hφint φ.continuous.continuousAt
  have heq : ∀ᶠ c : ℝ in atTop,
      (∫ z : ℂ, regularizedLogKernel c⁻¹ z *
        testFunctionLaplacian φ z ∂volume) =
      ∫ z : ℂ, planarLogMollifier c⁻¹ z * φ z ∂volume := by
    filter_upwards [Ici_mem_atTop (1 : ℝ)] with c hc
    exact integral_regularizedLogKernel_mul_laplacian
      (inv_ne_zero (lt_of_lt_of_le zero_lt_one hc).ne') φ
  exact tendsto_nhds_unique (hleft.congr' heq) hright

noncomputable def translateTestFunction (a : ℂ)
    (φ : TestFunction complexPlane ℝ ⊤) :
    TestFunction complexPlane ℝ ⊤ where
  toFun z := φ (z + a)
  contDiff' := φ.contDiff.comp (contDiff_id.add contDiff_const)
  hasCompactSupport' := φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight a)
  tsupport_subset' := subset_univ _

@[simp] theorem translateTestFunction_apply (a z : ℂ)
    (φ : TestFunction complexPlane ℝ ⊤) :
    translateTestFunction a φ z = φ (z + a) := rfl

theorem lineDerivCLM_translateTestFunction_apply
    (a z v : ℂ) (φ : TestFunction complexPlane ℝ ⊤) :
    (TestFunction.lineDerivCLM ℝ v (translateTestFunction a φ) :
      TestFunction complexPlane ℝ ⊤) z =
      (TestFunction.lineDerivCLM ℝ v φ :
        TestFunction complexPlane ℝ ⊤) (z + a) := by
  have hφ := testFunction_hasLineDerivAt φ (z + a) v
  have hcomp : HasLineDerivAt ℝ (fun w : ℂ => φ (w + a))
      ((TestFunction.lineDerivCLM ℝ v φ :
        TestFunction complexPlane ℝ ⊤) (z + a)) z v := by
    rw [HasLineDerivAt] at hφ ⊢
    convert hφ using 1
    funext t
    apply congrArg φ
    module
  exact (testFunction_hasLineDerivAt (translateTestFunction a φ) z v).unique hcomp

theorem lineDerivCLM_translateTestFunction
    (a v : ℂ) (φ : TestFunction complexPlane ℝ ⊤) :
    (TestFunction.lineDerivCLM ℝ v (translateTestFunction a φ) :
      TestFunction complexPlane ℝ ⊤) =
      translateTestFunction a
        (TestFunction.lineDerivCLM ℝ v φ :
          TestFunction complexPlane ℝ ⊤) := by
  ext z
  exact lineDerivCLM_translateTestFunction_apply a z v φ

theorem testFunctionLaplacian_translateTestFunction
    (a z : ℂ) (φ : TestFunction complexPlane ℝ ⊤) :
    testFunctionLaplacian (translateTestFunction a φ) z =
      testFunctionLaplacian φ (z + a) := by
  rw [testFunctionLaplacian, testFunctionLaplacian]
  change
    (TestFunction.lineDerivCLM ℝ (1 : ℂ)
      (TestFunction.lineDerivCLM ℝ (1 : ℂ) (translateTestFunction a φ) :
        TestFunction complexPlane ℝ ⊤) :
        TestFunction complexPlane ℝ ⊤) z +
    (TestFunction.lineDerivCLM ℝ Complex.I
      (TestFunction.lineDerivCLM ℝ Complex.I (translateTestFunction a φ) :
        TestFunction complexPlane ℝ ⊤) :
        TestFunction complexPlane ℝ ⊤) z = _
  rw [lineDerivCLM_translateTestFunction a (1 : ℂ) φ]
  rw [lineDerivCLM_translateTestFunction a (1 : ℂ)
    (TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
      TestFunction complexPlane ℝ ⊤)]
  rw [lineDerivCLM_translateTestFunction a Complex.I φ]
  rw [lineDerivCLM_translateTestFunction a Complex.I
    (TestFunction.lineDerivCLM ℝ Complex.I φ :
      TestFunction complexPlane ℝ ⊤)]
  rfl

theorem integral_logKernel_mul_testFunctionLaplacian
    (a : ℂ) (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, Real.log ‖z - a‖ * testFunctionLaplacian φ z ∂volume) =
      (2 * Real.pi) * φ a := by
  have hmp : MeasurePreserving (fun z : ℂ => z + a) volume volume :=
    measurePreserving_add_right volume a
  calc
    (∫ z : ℂ, Real.log ‖z - a‖ * testFunctionLaplacian φ z ∂volume) =
        ∫ z : ℂ, Real.log ‖(z + a) - a‖ *
          testFunctionLaplacian φ (z + a) ∂volume := by
      symm
      exact hmp.integral_comp (Homeomorph.addRight a).measurableEmbedding
        (fun z : ℂ => Real.log ‖z - a‖ * testFunctionLaplacian φ z)
    _ = ∫ z : ℂ, Real.log ‖z‖ *
          testFunctionLaplacian (translateTestFunction a φ) z ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [testFunctionLaplacian_translateTestFunction]
      ring_nf
    _ = (2 * Real.pi) * translateTestFunction a φ 0 :=
      integral_logNorm_mul_testFunctionLaplacian (translateTestFunction a φ)
    _ = (2 * Real.pi) * φ a := by
      change (2 * Real.pi) * φ (0 + a) = _
      rw [zero_add]

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace Distributions

noncomputable local instance potentialRealAddCommGroup : AddCommGroup ℝ :=
  Real.normedAddCommGroup.toAddCommGroup

noncomputable local instance potentialRealModule : Module ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toModule

noncomputable local instance potentialRealNormedSpace : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

theorem integral_closedBall_norm_logKernel_eq
    (a : ℂ) (R : ℝ) :
    (∫ z : ℂ in Metric.closedBall a R, ‖Real.log ‖z - a‖‖ ∂volume) =
      ∫ z : ℂ in Metric.closedBall 0 R, ‖Real.log ‖z‖‖ ∂volume := by
  have hmp : MeasurePreserving (fun z : ℂ => z + a) volume volume :=
    measurePreserving_add_right volume a
  have h := hmp.integral_comp (Homeomorph.addRight a).measurableEmbedding
    ((Metric.closedBall a R).indicator (fun z : ℂ => ‖Real.log ‖z - a‖‖))
  rw [← integral_indicator measurableSet_closedBall,
    ← integral_indicator measurableSet_closedBall]
  rw [← h]
  apply integral_congr_ae
  filter_upwards [] with z
  by_cases hz : z ∈ Metric.closedBall 0 R
  · have hza : z + a ∈ Metric.closedBall a R := by
      simpa [Metric.mem_closedBall] using hz
    simp only [Set.indicator_of_mem hz, Set.indicator_of_mem hza]
    congr 3
    module
  · have hza : z + a ∉ Metric.closedBall a R := by
      simpa [Metric.mem_closedBall] using hz
    simp only [Set.indicator_of_notMem hz, Set.indicator_of_notMem hza]

theorem integrable_logKernel_compact_prod
    {K L : Set ℂ} (hK : IsCompact K) (hL : IsCompact L)
    (μ : Measure K) [IsFiniteMeasure μ] :
    Integrable (fun p : ℂ × K => Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict L).prod μ) := by
  obtain ⟨RL, hRLsub⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  obtain ⟨RK, hRKsub⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max (max RL RK) 0 + 1
  have hRL : RL ≤ R := by
    dsimp [R]
    linarith [le_max_left RL RK, le_max_left (max RL RK) 0]
  have hRK : RK ≤ R := by
    dsimp [R]
    linarith [le_max_right RL RK, le_max_left (max RL RK) 0]
  have hRpos : 0 < R := by
    dsimp [R]
    linarith [le_max_right (max RL RK) 0]
  have hLnorm {z : ℂ} (hz : z ∈ L) : ‖z‖ ≤ R := by
    have := hRLsub hz
    simpa only [Metric.mem_closedBall, dist_zero_right] using this.trans hRL
  have hKnorm (a : K) : ‖(a : ℂ)‖ ≤ R := by
    have := hRKsub a.property
    simpa only [Metric.mem_closedBall, dist_zero_right] using this.trans hRK
  have hLball (a : K) : L ⊆ Metric.closedBall (a : ℂ) (2 * R) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm]
    calc
      ‖z - (a : ℂ)‖ ≤ ‖z‖ + ‖(a : ℂ)‖ := norm_sub_le z a
      _ ≤ R + R := add_le_add (hLnorm hz) (hKnorm a)
      _ = 2 * R := by ring
  let C : ℝ := ∫ z : ℂ in Metric.closedBall 0 (2 * R), ‖Real.log ‖z‖‖ ∂volume
  have hmeas : StronglyMeasurable
      (fun p : ℂ × K => Real.log ‖p.1 - (p.2 : ℂ)‖) := by
    exact (by fun_prop : Measurable
      (fun p : ℂ × K => Real.log ‖p.1 - (p.2 : ℂ)‖)).stronglyMeasurable
  apply (integrable_prod_iff' hmeas.aestronglyMeasurable).mpr
  constructor
  · filter_upwards [] with a
    exact (integrableOn_logKernel_closedBall (a : ℂ) (2 * R)).mono_set (hLball a)
  · apply Integrable.of_bound
      (hmeas.norm.integral_prod_left').aestronglyMeasurable C
    filter_upwards [] with a
    have hbig : IntegrableOn (fun z : ℂ => ‖Real.log ‖z - (a : ℂ)‖‖)
        (Metric.closedBall (a : ℂ) (2 * R)) volume :=
      (integrableOn_logKernel_closedBall (a : ℂ) (2 * R)).norm
    have hnonneg : 0 ≤ ∫ z : ℂ in L, ‖Real.log ‖z - (a : ℂ)‖‖ ∂volume :=
      integral_nonneg (fun _ => norm_nonneg _)
    rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
    calc
      (∫ z : ℂ in L, ‖Real.log ‖z - (a : ℂ)‖‖ ∂volume) ≤
          ∫ z : ℂ in Metric.closedBall (a : ℂ) (2 * R),
            ‖Real.log ‖z - (a : ℂ)‖‖ ∂volume := by
        apply setIntegral_mono_set hbig
        · filter_upwards [] with z
          exact norm_nonneg _
        · filter_upwards [] with z hz
          exact hLball a hz
      _ = C := integral_closedBall_norm_logKernel_eq (a : ℂ) (2 * R)

theorem locallyIntegrable_logPotential
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ] :
    LocallyIntegrable (logPotential μ) volume := by
  rw [locallyIntegrable_iff]
  intro L hL
  have hpair := integrable_logKernel_compact_prod hK hL μ
  change Integrable
    (fun z : ℂ => ∫ a : K, Real.log ‖z - (a : ℂ)‖ ∂μ)
    (volume.restrict L)
  exact hpair.integral_prod_left

noncomputable def logPotentialDistribution
    {K : Set ℂ} (μ : Measure K) : 𝓓'(complexPlane, ℝ) :=
  TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℝ ℝ) volume (logPotential μ)

theorem logPotentialDistribution_apply
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (φ : TestFunction complexPlane ℝ ⊤) :
    logPotentialDistribution μ φ =
      ∫ z : ℂ, φ z * logPotential μ z ∂volume := by
  apply TestFunction.integralAgainstBilinCLM_eq_integral
  change LocallyIntegrableOn (logPotential μ) univ volume
  exact (locallyIntegrable_logPotential hK μ).locallyIntegrableOn univ

theorem distributionLaplacian_logPotentialDistribution_apply
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (φ : TestFunction complexPlane ℝ ⊤) :
    distributionLaplacian (logPotentialDistribution μ) φ =
      (2 * Real.pi) * ∫ a : K, φ (a : ℂ) ∂μ := by
  let ψ : TestFunction complexPlane ℝ ⊤ := testFunctionLaplacian φ
  let L : Set ℂ := tsupport ψ
  have hL : IsCompact L := ψ.hasCompactSupport
  have hkernel := integrable_logKernel_compact_prod hK hL μ
  have hψmeas : AEStronglyMeasurable (fun p : ℂ × K => ψ p.1)
      ((volume.restrict L).prod μ) := by
    fun_prop
  have hψbound : ∀ᵐ p : ℂ × K ∂((volume.restrict L).prod μ),
      ‖ψ p.1‖ ≤ ‖(ψ : BoundedContinuousFunction ℂ ℝ)‖ := by
    filter_upwards [] with p
    exact BoundedContinuousFunction.norm_coe_le_norm
      (ψ : BoundedContinuousFunction ℂ ℝ) p.1
  have hweighted : Integrable
      (fun p : ℂ × K => ψ p.1 * Real.log ‖p.1 - (p.2 : ℂ)‖)
      ((volume.restrict L).prod μ) :=
    hkernel.bdd_mul hψmeas hψbound
  rw [distributionLaplacian_apply,
    logPotentialDistribution_apply hK μ]
  change (∫ z : ℂ, ψ z * (∫ a : K,
    Real.log ‖z - (a : ℂ)‖ ∂μ) ∂volume) = _
  calc
    (∫ z : ℂ, ψ z * (∫ a : K,
        Real.log ‖z - (a : ℂ)‖ ∂μ) ∂volume) =
        ∫ z : ℂ in L, ψ z * (∫ a : K,
          Real.log ‖z - (a : ℂ)‖ ∂μ) ∂volume := by
      symm
      apply setIntegral_eq_integral_of_forall_compl_eq_zero
      intro z hz
      rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
    _ = ∫ z : ℂ in L, ∫ a : K,
          ψ z * Real.log ‖z - (a : ℂ)‖ ∂μ ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [integral_const_mul]
    _ = ∫ a : K, ∫ z : ℂ in L,
          ψ z * Real.log ‖z - (a : ℂ)‖ ∂volume ∂μ := by
      exact integral_integral_swap hweighted
    _ = ∫ a : K, (2 * Real.pi) * φ (a : ℂ) ∂μ := by
      apply integral_congr_ae
      filter_upwards [] with a
      have hremove : (∫ z : ℂ in L,
          ψ z * Real.log ‖z - (a : ℂ)‖ ∂volume) =
          ∫ z : ℂ, ψ z * Real.log ‖z - (a : ℂ)‖ ∂volume := by
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport hz, zero_mul]
      rw [hremove]
      simpa only [ψ, mul_comm] using
        integral_logKernel_mul_testFunctionLaplacian (a : ℂ) φ
    _ = (2 * Real.pi) * ∫ a : K, φ (a : ℂ) ∂μ := by
      rw [integral_const_mul]

end Erdos1040

open Set MeasureTheory Filter Topology Function
open scoped ContDiff Convolution Distributions CompactlySupported

namespace Erdos1040

noncomputable local instance positiveRealAddCommGroup : AddCommGroup ℝ :=
  Real.normedAddCommGroup.toAddCommGroup

noncomputable local instance positiveRealModule : Module ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toModule

noncomputable local instance positiveRealNormedSpace : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

def IsPositiveDistribution (T : 𝓓'(complexPlane, ℝ)) : Prop :=
  ∀ φ : TestFunction complexPlane ℝ ⊤, (∀ x, 0 ≤ φ x) → 0 ≤ T φ

noncomputable def closedBallCutoff (R : ℝ) (hR : 0 < R) :
    TestFunction complexPlane ℝ ⊤ :=
  let χ : ContDiffBump (0 : ℂ) := ⟨R, R + 1, hR, lt_add_one R⟩
  ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩

theorem closedBallCutoff_nonneg (R : ℝ) (hR : 0 < R) (x : ℂ) :
    0 ≤ closedBallCutoff R hR x := by
  exact (⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)).nonneg

theorem closedBallCutoff_eq_one (R : ℝ) (hR : 0 < R)
    {x : ℂ} (hx : x ∈ Metric.closedBall 0 R) :
    closedBallCutoff R hR x = 1 := by
  exact (⟨R, R + 1, hR, lt_add_one R⟩ : ContDiffBump (0 : ℂ)).one_of_mem_closedBall hx

theorem IsPositiveDistribution.abs_apply_le_closedBall
    {T : 𝓓'(complexPlane, ℝ)} (hT : IsPositiveDistribution T)
    {R : ℝ} (hR : 0 < R) (φ : TestFunction complexPlane ℝ ⊤)
    (hφ : tsupport φ ⊆ Metric.closedBall 0 R) :
    |T φ| ≤ T (closedBallCutoff R hR) * ‖(φ : BoundedContinuousFunction ℂ ℝ)‖ := by
  let χ := closedBallCutoff R hR
  let M : ℝ := ‖(φ : BoundedContinuousFunction ℂ ℝ)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hχ : ∀ x, 0 ≤ χ x := closedBallCutoff_nonneg R hR
  have hTχ : 0 ≤ T χ := hT χ hχ
  have hupperPoint : ∀ x, φ x ≤ M * χ x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall 0 R
    · rw [closedBallCutoff_eq_one R hR hx, mul_one]
      exact le_trans (le_abs_self (φ x))
        (BoundedContinuousFunction.norm_coe_le_norm (φ : BoundedContinuousFunction ℂ ℝ) x)
    · have hxt : x ∉ tsupport φ := fun h => hx (hφ h)
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport hxt]
      exact mul_nonneg hM (hχ x)
  have hlowerPoint : ∀ x, -(M * χ x) ≤ φ x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall 0 R
    · rw [closedBallCutoff_eq_one R hR hx, mul_one]
      exact neg_le_of_abs_le (BoundedContinuousFunction.norm_coe_le_norm
        (φ : BoundedContinuousFunction ℂ ℝ) x)
    · have hxt : x ∉ tsupport φ := fun h => hx (hφ h)
      rw [show φ x = 0 from image_eq_zero_of_notMem_tsupport hxt]
      exact neg_nonpos.mpr (mul_nonneg hM (hχ x))
  have hup : T φ ≤ M * T χ := by
    have hp : ∀ x, 0 ≤ (M • χ - φ) x := by
      intro x
      simpa [sub_nonneg, smul_eq_mul, mul_comm] using hupperPoint x
    have := hT (M • χ - φ) hp
    simpa [map_sub, map_smul, smul_eq_mul] using this
  have hlo : -(M * T χ) ≤ T φ := by
    have hp : ∀ x, 0 ≤ (φ + M • χ) x := by
      intro x
      have := hlowerPoint x
      simp only [add_apply, smul_apply, smul_eq_mul]
      nlinarith
    have := hT (φ + M • χ) hp
    simp only [map_add, map_smul, smul_eq_mul] at this
    linarith
  rw [abs_le]
  constructor
  · simpa [mul_comm] using hlo
  · simpa [mul_comm] using hup

noncomputable def positiveApproxRadius (n : ℕ) : ℝ :=
  ((n : ℝ) + 1)⁻¹

theorem positiveApproxRadius_pos (n : ℕ) : 0 < positiveApproxRadius n := by
  dsimp [positiveApproxRadius]
  positivity

theorem positiveApproxRadius_le_one (n : ℕ) : positiveApproxRadius n ≤ 1 := by
  dsimp [positiveApproxRadius]
  rw [inv_le_one₀ (by positivity)]
  norm_num

theorem tendsto_positiveApproxRadius :
    Tendsto positiveApproxRadius atTop (𝓝 0) := by
  rw [show positiveApproxRadius = (fun n : ℕ => 1 / ((n : ℝ) + 1)) by
    funext n
    simp [positiveApproxRadius, one_div]]
  exact tendsto_one_div_add_atTop_nhds_zero_nat

noncomputable def positiveApproxBump (n : ℕ) : ContDiffBump (0 : ℂ) :=
  ⟨positiveApproxRadius n / 2, positiveApproxRadius n,
    half_pos (positiveApproxRadius_pos n), half_lt_self (positiveApproxRadius_pos n)⟩

@[simp] theorem positiveApproxBump_rOut (n : ℕ) :
    (positiveApproxBump n).rOut = positiveApproxRadius n := rfl

noncomputable def mollifyCompactlySupported (f : C_c(ℂ, ℝ)) (n : ℕ) :
    TestFunction complexPlane ℝ ⊤ := by
  let ρ := positiveApproxBump n
  let g : ℂ → ℝ :=
    ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : ℂ → ℝ)
  have hgdiff : ContDiff ℝ (⊤ : ℕ∞) g :=
    ρ.hasCompactSupport_normed.contDiff_convolution_left
      (ContinuousLinearMap.lsmul ℝ ℝ) ρ.contDiff_normed
        (f.continuous.locallyIntegrable (μ := volume))
  have hgcompact : HasCompactSupport g :=
    ρ.hasCompactSupport_normed.convolution
      (ContinuousLinearMap.lsmul ℝ ℝ) f.hasCompactSupport
  exact ⟨g, hgdiff, hgcompact, subset_univ _⟩

theorem mollifyCompactlySupported_apply (f : C_c(ℂ, ℝ)) (n : ℕ) (x : ℂ) :
    mollifyCompactlySupported f n x =
      ((positiveApproxBump n).normed volume ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : ℂ → ℝ)) x := rfl

theorem tendsto_mollifyCompactlySupported (f : C_c(ℂ, ℝ)) :
    Tendsto
      (fun n => (mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ))
      atTop (𝓝 f.toBoundedContinuousFunction) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hfu : UniformContinuous f :=
    f.hasCompactSupport.uniformContinuous_of_continuous f.continuous
  rcases Metric.uniformContinuous_iff.mp hfu (ε / 2) (half_pos hε) with ⟨δ, hδ, hfδ⟩
  have hr := tendsto_positiveApproxRadius.eventually (gt_mem_nhds hδ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hr
  refine ⟨N, fun n hnN => ?_⟩
  have hn := hN n hnN
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [BoundedContinuousFunction.norm_le (half_pos hε).le]
  intro x
  rw [show ((mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ) -
      f.toBoundedContinuousFunction) x = mollifyCompactlySupported f n x - f x by rfl]
  rw [Real.norm_eq_abs, abs_sub_comm, ← Real.dist_eq]
  have hlocal : ∀ y ∈ Metric.ball x (positiveApproxBump n).rOut,
      dist (f y) (f x) ≤ ε / 2 := by
    intro y hy
    exact (hfδ (hy.trans hn)).le
  change dist (f.toContinuousMap x)
    (((positiveApproxBump n).normed volume ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] (f.toContinuousMap : ℂ → ℝ)) x) ≤ ε / 2
  rw [dist_comm]
  exact (positiveApproxBump n).dist_normed_convolution_le (μ := volume)
    f.continuous.aestronglyMeasurable hlocal

theorem tsupport_mollifyCompactlySupported_subset_closedBall
    (f : C_c(ℂ, ℝ)) {R : ℝ} (_hR : 0 ≤ R)
    (hf : tsupport f ⊆ Metric.closedBall 0 R) (n : ℕ) :
    tsupport (mollifyCompactlySupported f n) ⊆ Metric.closedBall 0 (1 + R) := by
  apply closure_minimal
  · intro x hx
    have hxsum := support_convolution_subset_swap
      (ContinuousLinearMap.lsmul ℝ ℝ) hx
    rcases hxsum with ⟨a, ha, b, hb, rfl⟩
    rw [(positiveApproxBump n).support_normed_eq] at hb
    have ha' : ‖a‖ ≤ R := by
      have hat : a ∈ tsupport f := subset_closure ha
      simpa [Metric.mem_closedBall] using hf hat
    have hb' : ‖b‖ ≤ 1 := by
      exact (le_of_lt (by simpa [Metric.mem_ball] using hb)).trans
        (positiveApproxRadius_le_one n)
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_add_le a b).trans (by linarith)
  · exact Metric.isClosed_closedBall

theorem mollifyCompactlySupported_add (f g : C_c(ℂ, ℝ)) (n : ℕ) :
    mollifyCompactlySupported (f + g) n =
      mollifyCompactlySupported f n + mollifyCompactlySupported g n := by
  apply TestFunction.ext
  intro x
  let ρ := positiveApproxBump n
  have hfconv : ConvolutionExists (ρ.normed volume : ℂ → ℝ) (f : ℂ → ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.contDiff_normed (n := ⊤)).continuous
        (f.continuous.locallyIntegrable (μ := volume))
  have hgconv : ConvolutionExists (ρ.normed volume : ℂ → ℝ) (g : ℂ → ℝ)
      (ContinuousLinearMap.lsmul ℝ ℝ) volume :=
    ρ.hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ) (ρ.contDiff_normed (n := ⊤)).continuous
        (g.continuous.locallyIntegrable (μ := volume))
  change ((ρ.normed volume : ℂ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      ((f : ℂ → ℝ) + (g : ℂ → ℝ))) x =
    ((ρ.normed volume : ℂ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (f : ℂ → ℝ)) x +
    ((ρ.normed volume : ℂ → ℝ) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
      (g : ℂ → ℝ)) x
  exact congrFun (hfconv.distrib_add hgconv) x

theorem mollifyCompactlySupported_smul (c : ℝ) (f : C_c(ℂ, ℝ)) (n : ℕ) :
    mollifyCompactlySupported (c • f) n = c • mollifyCompactlySupported f n := by
  apply TestFunction.ext
  intro x
  change (((positiveApproxBump n).normed volume : ℂ → ℝ) ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] (c • (f : ℂ → ℝ))) x =
    c • ((((positiveApproxBump n).normed volume : ℂ → ℝ) ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] (f : ℂ → ℝ)) x)
  exact congrFun (convolution_smul (μ := volume)
    (L := ContinuousLinearMap.lsmul ℝ ℝ)) x

theorem mollifyCompactlySupported_nonneg
    {f : C_c(ℂ, ℝ)} (hf : ∀ x, 0 ≤ f x) (n : ℕ) (x : ℂ) :
    0 ≤ mollifyCompactlySupported f n x := by
  rw [mollifyCompactlySupported_apply, convolution_def]
  apply integral_nonneg
  intro y
  exact mul_nonneg ((positiveApproxBump n).nonneg_normed (μ := volume) y) (hf (x - y))

theorem IsPositiveDistribution.cauchySeq_mollify_apply
    {T : 𝓓'(complexPlane, ℝ)} (hT : IsPositiveDistribution T)
    (f : C_c(ℂ, ℝ)) :
    CauchySeq (fun n => T (mollifyCompactlySupported f n)) := by
  obtain ⟨R₀, hfR₀⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 0
  have hR : 0 ≤ R := le_max_right _ _
  have hfR : tsupport f ⊆ Metric.closedBall 0 R := by
    exact hfR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let χ := closedBallCutoff (1 + R) (by linarith : 0 < 1 + R)
  let C : ℝ := T χ
  have hC : 0 ≤ C := hT χ (closedBallCutoff_nonneg (1 + R) (by linarith))
  have hu : CauchySeq
      (fun n => (mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ)) :=
    (tendsto_mollifyCompactlySupported f).cauchySeq
  rw [Metric.cauchySeq_iff]
  intro ε hε
  have hδ : 0 < ε / (C + 1) := div_pos hε (by linarith)
  rcases Metric.cauchySeq_iff.mp hu (ε / (C + 1)) hδ with ⟨N, hN⟩
  refine ⟨N, fun n hn m hm => ?_⟩
  have hsupp : tsupport (mollifyCompactlySupported f n - mollifyCompactlySupported f m) ⊆
      Metric.closedBall 0 (1 + R) :=
    (tsupport_sub _ _).trans (union_subset
      (tsupport_mollifyCompactlySupported_subset_closedBall f hR hfR n)
      (tsupport_mollifyCompactlySupported_subset_closedBall f hR hfR m))
  have hbound := hT.abs_apply_le_closedBall (by linarith : 0 < 1 + R)
    (mollifyCompactlySupported f n - mollifyCompactlySupported f m) hsupp
  have hdist := hN n hn m hm
  rw [Real.dist_eq, ← map_sub]
  have hnormeq :
      ‖((mollifyCompactlySupported f n - mollifyCompactlySupported f m :
        TestFunction complexPlane ℝ ⊤) : BoundedContinuousFunction ℂ ℝ)‖ =
      dist (mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ)
        (mollifyCompactlySupported f m : BoundedContinuousFunction ℂ ℝ) := by
    rw [dist_eq_norm]
    rfl
  rw [hnormeq] at hbound
  calc
    |T (mollifyCompactlySupported f n - mollifyCompactlySupported f m)| ≤
        C * dist (mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ)
          (mollifyCompactlySupported f m : BoundedContinuousFunction ℂ ℝ) := by
      simpa [C, χ, mul_comm] using hbound
    _ ≤ (C + 1) * dist (mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ)
          (mollifyCompactlySupported f m : BoundedContinuousFunction ℂ ℝ) := by
      gcongr
      linarith
    _ < (C + 1) * (ε / (C + 1)) := by
      exact mul_lt_mul_of_pos_left hdist (by linarith)
    _ = ε := by
      field_simp

noncomputable def positiveDistributionLinearMap
    (T : 𝓓'(complexPlane, ℝ)) (hT : IsPositiveDistribution T) :
    C_c(ℂ, ℝ) →ₗ[ℝ] ℝ where
  toFun f := limUnder atTop (fun n => T (mollifyCompactlySupported f n))
  map_add' f g := by
    apply tendsto_nhds_unique
      (hT.cauchySeq_mollify_apply (f + g)).tendsto_limUnder
    convert (hT.cauchySeq_mollify_apply f).tendsto_limUnder.add
      (hT.cauchySeq_mollify_apply g).tendsto_limUnder using 1
    ext n
    rw [mollifyCompactlySupported_add, map_add]
  map_smul' c f := by
    apply tendsto_nhds_unique
      (hT.cauchySeq_mollify_apply (c • f)).tendsto_limUnder
    convert (tendsto_const_nhds.mul
      (hT.cauchySeq_mollify_apply f).tendsto_limUnder) using 1
    ext n
    rw [mollifyCompactlySupported_smul, map_smul]
    rfl
    simp [smul_eq_mul]

theorem positiveDistributionLinearMap_tendsto
    (T : 𝓓'(complexPlane, ℝ)) (hT : IsPositiveDistribution T)
    (f : C_c(ℂ, ℝ)) :
    Tendsto (fun n => T (mollifyCompactlySupported f n)) atTop
      (𝓝 (positiveDistributionLinearMap T hT f)) :=
  (hT.cauchySeq_mollify_apply f).tendsto_limUnder

theorem positiveDistributionLinearMap_nonneg
    (T : 𝓓'(complexPlane, ℝ)) (hT : IsPositiveDistribution T)
    {f : C_c(ℂ, ℝ)} (hf : 0 ≤ f) :
    0 ≤ positiveDistributionLinearMap T hT f := by
  apply isClosed_Ici.mem_of_tendsto (positiveDistributionLinearMap_tendsto T hT f)
  exact Eventually.of_forall fun n =>
    hT (mollifyCompactlySupported f n) (mollifyCompactlySupported_nonneg hf n)

noncomputable def positiveDistributionPositiveLinearMap
    (T : 𝓓'(complexPlane, ℝ)) (hT : IsPositiveDistribution T) :
    C_c(ℂ, ℝ) →ₚ[ℝ] ℝ :=
  PositiveLinearMap.mk₀ (positiveDistributionLinearMap T hT)
    (fun _ hf => positiveDistributionLinearMap_nonneg T hT hf)

noncomputable def testFunctionToCompactlySupported
    (φ : TestFunction complexPlane ℝ ⊤) : C_c(ℂ, ℝ) :=
  ⟨⟨φ, φ.continuous⟩, φ.hasCompactSupport⟩

@[simp] theorem testFunctionToCompactlySupported_apply
    (φ : TestFunction complexPlane ℝ ⊤) (x : ℂ) :
    testFunctionToCompactlySupported φ x = φ x := rfl

noncomputable def positiveDistributionMeasure
    (T : 𝓓'(complexPlane, ℝ)) (hT : IsPositiveDistribution T) : Measure ℂ :=
  RealRMK.rieszMeasure (positiveDistributionPositiveLinearMap T hT)

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology
open scoped Convolution Distributions Laplacian CompactlySupported

noncomputable local instance maximumRealAddCommGroup : AddCommGroup ℝ :=
  Real.normedAddCommGroup.toAddCommGroup

noncomputable local instance maximumRealModule : Module ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toModule

noncomputable local instance maximumRealNormedSpace : NormedSpace ℝ ℝ :=
  RCLike.toInnerProductSpaceReal.toNormedSpace

theorem locallyIntegrable_max_real
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [LocallyCompactSpace X]
    {μ : Measure X} {u v : X → ℝ}
    (hu : LocallyIntegrable u μ) (hv : LocallyIntegrable v μ) :
    LocallyIntegrable (fun x => max (u x) (v x)) μ := by
  rw [locallyIntegrable_iff] at hu hv ⊢
  intro K hK
  have huv : IntegrableOn (u - v) K μ := (hu K hK).sub (hv K hK)
  have habs : IntegrableOn (fun x => |u x - v x|) K μ := by
    change Integrable (fun x => |u x - v x|) (μ.restrict K)
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using huv.norm
  have hsum : IntegrableOn (fun x => u x + v x + |u x - v x|) K μ :=
    ((hu K hK).add (hv K hK)).add habs
  have hhalf : IntegrableOn
      (fun x => (2 : ℝ)⁻¹ * (u x + v x + |u x - v x|)) K μ :=
    hsum.const_mul ((2 : ℝ)⁻¹)
  convert hhalf using 1
  ext x
  rw [max_def]
  by_cases h : u x ≤ v x
  · rw [if_pos h, abs_of_nonpos (sub_nonpos.mpr h)]
    ring
  · have h' : v x ≤ u x := le_of_not_ge h
    rw [if_neg h, abs_of_nonneg (sub_nonneg.mpr h')]
    ring

theorem locallyIntegrable_max_logPotential
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    LocallyIntegrable
      (fun z => max (logPotential μ z) (logPotential σ z)) volume :=
  locallyIntegrable_max_real
    (locallyIntegrable_logPotential hK μ)
    (locallyIntegrable_logPotential hE σ)

noncomputable def maxLogPotentialDistribution
    {K E : Set ℂ} (μ : Measure K) (σ : Measure E) :
    𝓓'(complexPlane, ℝ) :=
  TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℝ ℝ) volume
    (fun z => max (logPotential μ z) (logPotential σ z))

theorem maxLogPotentialDistribution_apply
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (φ : TestFunction complexPlane ℝ ⊤) :
    maxLogPotentialDistribution μ σ φ =
      ∫ z : ℂ, φ z * max (logPotential μ z) (logPotential σ z) ∂volume := by
  apply TestFunction.integralAgainstBilinCLM_eq_integral
  change LocallyIntegrableOn
    (fun z => max (logPotential μ z) (logPotential σ z)) univ volume
  exact (locallyIntegrable_max_logPotential hK hE μ σ).locallyIntegrableOn univ

noncomputable def coordinateGradientSq (f : ℂ → ℝ) (x : ℂ) : ℝ :=
  (fderiv ℝ f x 1) ^ 2 + (fderiv ℝ f x Complex.I) ^ 2

theorem laplacian_comp_real
    (g g' g'' : ℝ → ℝ) (f : ℂ → ℝ)
    (hf : ContDiff ℝ 2 f)
    (hg1 : ∀ t, HasDerivAt g (g' t) t)
    (hg2 : ∀ t, HasDerivAt g' (g'' t) t)
    (x : ℂ) :
    Δ (g ∘ f) x =
      g'' (f x) * coordinateGradientSq f x + g' (f x) * Δ f x := by
  have hfd : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hfirst : fderiv ℝ (g ∘ f) =
      fun y => (g' (f y)) • fderiv ℝ f y := by
    funext y
    have hcomp := (hg1 (f y)).hasFDerivAt.comp y hfd.differentiableAt.hasFDerivAt
    rw [hcomp.fderiv]
    ext w
    simp [mul_comm]
  have hfderiv : ContDiff ℝ 1 (fderiv ℝ f) :=
    hf.fderiv_right (by norm_num)
  have hscalar := (hg2 (f x)).hasFDerivAt.comp x
    hfd.differentiableAt.hasFDerivAt
  have hmap : HasFDerivAt (fderiv ℝ f)
      (fderiv ℝ (fderiv ℝ f) x) x :=
    (hfderiv.differentiable (by norm_num)).differentiableAt.hasFDerivAt
  have hsecond := hscalar.smul hmap
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, hfirst,
    Matrix.cons_val_zero, Matrix.cons_val_one, coordinateGradientSq]
  rw [show Δ f x = fderiv ℝ (fderiv ℝ f) x 1 1 +
      fderiv ℝ (fderiv ℝ f) x Complex.I Complex.I by
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
    simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]]
  change ((fderiv ℝ (g' ∘ f • fderiv ℝ f) x) 1) 1 +
      ((fderiv ℝ (g' ∘ f • fderiv ℝ f) x) Complex.I) Complex.I = _
  rw [hsecond.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  ring

noncomputable def regularizedAbs (δ t : ℝ) : ℝ :=
  δ * Real.log (Real.exp (t / δ) + Real.exp (-t / δ))

noncomputable def regularizedAbsDeriv (δ t : ℝ) : ℝ :=
  (Real.exp (t / δ) - Real.exp (-t / δ)) /
    (Real.exp (t / δ) + Real.exp (-t / δ))

noncomputable def regularizedAbsSecondDeriv (δ t : ℝ) : ℝ :=
  4 * Real.exp (t / δ) * Real.exp (-t / δ) /
    (δ * (Real.exp (t / δ) + Real.exp (-t / δ)) ^ 2)

theorem hasDerivAt_regularizedAbs {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (regularizedAbs δ) (regularizedAbsDeriv δ t) t := by
  have hδne : δ ≠ 0 := hδ.ne'
  have hA : HasDerivAt (fun s : ℝ => Real.exp (s / δ))
      (Real.exp (t / δ) / δ) t := by
    convert! ((hasDerivAt_id t).div_const δ).exp using 1
    simp [id_eq, div_eq_mul_inv, mul_comm]
  have hB : HasDerivAt (fun s : ℝ => Real.exp (-s / δ))
      (-Real.exp (-t / δ) / δ) t := by
    convert! ((hasDerivAt_id t).neg.div_const δ).exp using 1
    simp [id_eq, div_eq_mul_inv, mul_comm]
  have hsum := hA.add hB
  have hsumpos : 0 < Real.exp (t / δ) + Real.exp (-t / δ) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hlog := hsum.log hsumpos.ne'
  have hmul := hlog.const_smul δ
  let A : ℝ := Real.exp (t / δ)
  let B : ℝ := Real.exp (-t / δ)
  have hder : δ * ((A / δ + -B / δ) / (A + B)) = (A - B) / (A + B) := by
    field_simp [hδne, (show A + B ≠ 0 by simpa [A, B] using hsumpos.ne')]
    ring
  have hder' : δ • ((A / δ + -B / δ) / (A + B)) = (A - B) / (A + B) := by
    change δ * ((A / δ + -B / δ) / (A + B)) = (A - B) / (A + B)
    exact hder
  convert! hmul.congr_deriv (by simpa only [Pi.add_apply, A, B] using hder') using 1

theorem hasDerivAt_regularizedAbsDeriv {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    HasDerivAt (regularizedAbsDeriv δ)
      (regularizedAbsSecondDeriv δ t) t := by
  have hδne : δ ≠ 0 := hδ.ne'
  have hA : HasDerivAt (fun s : ℝ => Real.exp (s / δ))
      (Real.exp (t / δ) / δ) t := by
    convert! ((hasDerivAt_id t).div_const δ).exp using 1
    simp [id_eq, div_eq_mul_inv, mul_comm]
  have hB : HasDerivAt (fun s : ℝ => Real.exp (-s / δ))
      (-Real.exp (-t / δ) / δ) t := by
    convert! ((hasDerivAt_id t).neg.div_const δ).exp using 1
    simp [id_eq, div_eq_mul_inv, mul_comm]
  have hnum := hA.sub hB
  have hden := hA.add hB
  have hsumpos : 0 < Real.exp (t / δ) + Real.exp (-t / δ) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  have hquot := hnum.div hden hsumpos.ne'
  let A : ℝ := Real.exp (t / δ)
  let B : ℝ := Real.exp (-t / δ)
  have hAB : A + B ≠ 0 := by simpa only [A, B] using hsumpos.ne'
  have hder :
      ((A / δ - (-B / δ)) * (A + B) -
          (A - B) * (A / δ + (-B / δ))) / (A + B) ^ 2 =
        4 * A * B / (δ * (A + B) ^ 2) := by
    field_simp [hδne, hAB]
    ring
  convert! hquot.congr_deriv (by
    simpa only [regularizedAbsSecondDeriv, Pi.sub_apply, Pi.add_apply, A, B] using hder) using 1

theorem regularizedAbsDeriv_mem_Icc {δ : ℝ} (_hδ : 0 < δ) (t : ℝ) :
    regularizedAbsDeriv δ t ∈ Set.Icc (-1) 1 := by
  have hA : 0 < Real.exp (t / δ) := Real.exp_pos _
  have hB : 0 < Real.exp (-t / δ) := Real.exp_pos _
  have hsum : 0 < Real.exp (t / δ) + Real.exp (-t / δ) := add_pos hA hB
  rw [regularizedAbsDeriv, Set.mem_Icc]
  constructor
  · rw [le_div_iff₀ hsum]
    linarith
  · rw [div_le_iff₀ hsum]
    linarith

theorem regularizedAbsSecondDeriv_nonneg {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    0 ≤ regularizedAbsSecondDeriv δ t := by
  exact div_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le) (Real.exp_pos _).le)
    (mul_nonneg hδ.le (sq_nonneg _))

theorem contDiff_regularizedAbs {δ : ℝ} (_hδ : 0 < δ) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedAbs δ) := by
  have hpos : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (t / δ)) :=
    Real.contDiff_exp.comp (contDiff_id.div_const δ)
  have hneg : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => Real.exp (-t / δ)) :=
    Real.contDiff_exp.comp (contDiff_neg.div_const δ)
  have hsum : ContDiff ℝ (⊤ : ℕ∞)
      (fun t : ℝ => Real.exp (t / δ) + Real.exp (-t / δ)) := hpos.add hneg
  have hne : ∀ t : ℝ, Real.exp (t / δ) + Real.exp (-t / δ) ≠ 0 := fun t =>
    (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  have hlog := hsum.log hne
  convert! hlog.const_smul δ using 1

theorem coordinateGradientSq_nonneg (f : ℂ → ℝ) (x : ℂ) :
    0 ≤ coordinateGradientSq f x := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

noncomputable def regularizedMaxFunction (δ : ℝ) (u v : ℂ → ℝ) : ℂ → ℝ :=
  (2 : ℝ)⁻¹ • (u + v + regularizedAbs δ ∘ (u - v))

theorem contDiff_regularizedMaxFunction {δ : ℝ} (hδ : 0 < δ)
    {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) :
    ContDiff ℝ 2 (regularizedMaxFunction δ u v) := by
  have hr : ContDiff ℝ 2 (regularizedAbs δ) :=
    (contDiff_regularizedAbs hδ).of_le (by
      exact WithTop.coe_le_coe.mpr le_top)
  convert! ((hu.add hv).add (hr.comp (hu.sub hv))).const_smul ((2 : ℝ)⁻¹) using 1

theorem contDiff_top_regularizedMaxFunction {δ : ℝ} (hδ : 0 < δ)
    {u v : ℂ → ℝ} (hu : ContDiff ℝ (⊤ : ℕ∞) u)
    (hv : ContDiff ℝ (⊤ : ℕ∞) v) :
    ContDiff ℝ (⊤ : ℕ∞) (regularizedMaxFunction δ u v) := by
  convert! ((hu.add hv).add
    ((contDiff_regularizedAbs hδ).comp (hu.sub hv))).const_smul
      ((2 : ℝ)⁻¹) using 1

theorem laplacian_regularizedMaxFunction {δ : ℝ} (hδ : 0 < δ)
    {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v) (x : ℂ) :
    Δ (regularizedMaxFunction δ u v) x =
      (2 : ℝ)⁻¹ *
        ((1 + regularizedAbsDeriv δ (u x - v x)) * Δ u x +
          (1 - regularizedAbsDeriv δ (u x - v x)) * Δ v x +
          regularizedAbsSecondDeriv δ (u x - v x) *
            coordinateGradientSq (u - v) x) := by
  have hdiff : ContDiff ℝ 2 (u - v) := hu.sub hv
  have hcomp : ContDiff ℝ 2 (regularizedAbs δ ∘ (u - v)) :=
    ((contDiff_regularizedAbs hδ).of_le (by
      exact WithTop.coe_le_coe.mpr le_top)).comp hdiff
  have hcompLap := laplacian_comp_real
    (regularizedAbs δ) (regularizedAbsDeriv δ) (regularizedAbsSecondDeriv δ)
    (u - v) hdiff (hasDerivAt_regularizedAbs hδ)
      (hasDerivAt_regularizedAbsDeriv hδ) x
  have hsumLap : Δ (u + v + regularizedAbs δ ∘ (u - v)) x =
      Δ (u + v) x + Δ (regularizedAbs δ ∘ (u - v)) x :=
    (hu.add hv).contDiffAt.laplacian_add hcomp.contDiffAt
  have huvLap : Δ (u + v) x = Δ u x + Δ v x :=
    hu.contDiffAt.laplacian_add hv.contDiffAt
  have hdiffLap : Δ (u - v) x = Δ u x - Δ v x :=
    hu.contDiffAt.laplacian_sub hv.contDiffAt
  have htotal : ContDiffAt ℝ 2
      (u + v + regularizedAbs δ ∘ (u - v)) x :=
    ((hu.add hv).add hcomp).contDiffAt
  change Δ ((2 : ℝ)⁻¹ • (u + v + regularizedAbs δ ∘ (u - v))) x = _
  rw [InnerProductSpace.laplacian_smul _ htotal]
  rw [hsumLap, huvLap, hcompLap, hdiffLap]
  simp only [Pi.sub_apply, smul_eq_mul]
  ring

theorem laplacian_regularizedMaxFunction_nonneg {δ : ℝ} (hδ : 0 < δ)
    {u v : ℂ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huΔ : ∀ x, 0 ≤ Δ u x) (hvΔ : ∀ x, 0 ≤ Δ v x) (x : ℂ) :
    0 ≤ Δ (regularizedMaxFunction δ u v) x := by
  rw [laplacian_regularizedMaxFunction hδ hu hv x]
  have hr := regularizedAbsDeriv_mem_Icc hδ (u x - v x)
  have hr2 := regularizedAbsSecondDeriv_nonneg hδ (u x - v x)
  have hleft : 0 ≤ 1 + regularizedAbsDeriv δ (u x - v x) := by linarith [hr.1]
  have hright : 0 ≤ 1 - regularizedAbsDeriv δ (u x - v x) := by linarith [hr.2]
  have hgradient := coordinateGradientSq_nonneg (u - v) x
  exact mul_nonneg (by norm_num) <|
    add_nonneg
      (add_nonneg (mul_nonneg hleft (huΔ x)) (mul_nonneg hright (hvΔ x)))
      (mul_nonneg hr2 hgradient)

noncomputable def smoothByTestFunction
    (ρ : TestFunction complexPlane ℝ ⊤) (u : ℂ → ℝ) : ℂ → ℝ :=
  u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume] (ρ : ℂ → ℝ)

theorem contDiff_smoothByTestFunction
    (ρ : TestFunction complexPlane ℝ ⊤) {u : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothByTestFunction ρ u) := by
  exact ρ.hasCompactSupport.contDiff_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hu ρ.contDiff

theorem fderiv_smoothByTestFunction
    (ρ : TestFunction complexPlane ℝ ⊤) {u : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (x : ℂ) :
    fderiv ℝ (smoothByTestFunction ρ u) x =
      (u ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR ℂ, volume]
        (fderiv ℝ (ρ : ℂ → ℝ))) x := by
  exact (ρ.hasCompactSupport.hasFDerivAt_convolution_right
    (ContinuousLinearMap.mul ℝ ℝ) hu
    (ρ.contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top)) x).fderiv

theorem fderiv_smoothByTestFunction_apply
    (ρ : TestFunction complexPlane ℝ ⊤) {u : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (x v : ℂ) :
    fderiv ℝ (smoothByTestFunction ρ u) x v =
      ∫ y : ℂ, u y *
        ((TestFunction.lineDerivCLM ℝ v ρ :
          TestFunction complexPlane ℝ ⊤) (x - y)) ∂volume := by
  rw [fderiv_smoothByTestFunction ρ hu x]
  rw [MeasureTheory.convolution_precompR_apply
    (ContinuousLinearMap.mul ℝ ℝ) hu
      (ρ.hasCompactSupport.fderiv ℝ)
      ((ρ.contDiff.of_le (by exact WithTop.coe_le_coe.mpr le_top))
        |>.continuous_fderiv one_ne_zero) x v]
  simp only [MeasureTheory.convolution_def, ContinuousLinearMap.mul_apply']
  apply integral_congr_ae
  filter_upwards [] with y
  have hd : DifferentiableAt ℝ (ρ : ℂ → ℝ) (x - y) :=
    (ρ.contDiff.differentiable (by simp)).differentiableAt
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), hd.lineDeriv_eq_fderiv]

noncomputable def mulPrecompR2 :=
  ((ContinuousLinearMap.mul ℝ ℝ).precompR ℂ).precompR ℂ

theorem fderiv_fderiv_smoothByTestFunction
    (ρ : TestFunction complexPlane ℝ ⊤) {u : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (x : ℂ) :
    fderiv ℝ (fderiv ℝ (smoothByTestFunction ρ u)) x =
      MeasureTheory.convolution (𝕜 := ℝ) u
        (fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ))) mulPrecompR2 volume x := by
  have hfirst : fderiv ℝ (smoothByTestFunction ρ u) =
      u ⋆[(ContinuousLinearMap.mul ℝ ℝ).precompR ℂ, volume]
        (fderiv ℝ (ρ : ℂ → ℝ)) := by
    funext y
    exact fderiv_smoothByTestFunction ρ hu y
  rw [hfirst]
  have hfd : ContDiff ℝ 1 (fderiv ℝ (ρ : ℂ → ℝ)) :=
    ρ.contDiff.fderiv_right (by exact WithTop.coe_le_coe.mpr le_top)
  exact ((ρ.hasCompactSupport.fderiv ℝ).hasFDerivAt_convolution_right
    ((ContinuousLinearMap.mul ℝ ℝ).precompR ℂ) hu hfd x).fderiv

theorem laplacian_smoothByTestFunction
    (ρ : TestFunction complexPlane ℝ ⊤) {u : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (x : ℂ) :
    Δ (smoothByTestFunction ρ u) x =
      ∫ y : ℂ, u y * Δ (ρ : ℂ → ℝ) (x - y) ∂volume := by
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [fderiv_fderiv_smoothByTestFunction ρ hu]
  let F : ℂ → ℂ →L[ℝ] ℂ →L[ℝ] ℝ := fun y =>
    mulPrecompR2 (u y) (fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) (x - y))
  have hfd : ContDiff ℝ 1 (fderiv ℝ (ρ : ℂ → ℝ)) :=
    ρ.contDiff.fderiv_right (by exact WithTop.coe_le_coe.mpr le_top)
  have hcompact : HasCompactSupport
      (fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ))) :=
    (ρ.hasCompactSupport.fderiv ℝ).fderiv ℝ
  have hcontinuous : Continuous
      (fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ))) :=
    hfd.continuous_fderiv one_ne_zero
  have hcompact_apply (v : ℂ) : HasCompactSupport
      (fun a => fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) a v) := by
    refine hcompact.mono ?_
    intro a ha hzero
    apply ha
    simp [hzero]
  have hcontinuous_apply (v : ℂ) : Continuous
      (fun a => fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) a v) := by
    exact hcontinuous.clm_apply continuous_const
  have hcompact_apply_apply (v w : ℂ) : HasCompactSupport
      (fun a => fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) a v w) := by
    refine (hcompact_apply v).mono ?_
    intro a ha hzero
    apply ha
    simp [hzero]
  have hcontinuous_apply_apply (v w : ℂ) : Continuous
      (fun a => fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) a v w) := by
    exact (hcontinuous_apply v).clm_apply continuous_const
  have hintegrable (v w : ℂ) : Integrable
      (fun y => (ContinuousLinearMap.mul ℝ ℝ) (u y)
        (fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) (x - y) v w)) volume := by
    exact (hcompact_apply_apply v w).convolutionExists_right
      (ContinuousLinearMap.mul ℝ ℝ) hu (hcontinuous_apply_apply v w) x
  simp only [mulPrecompR2]
  rw [MeasureTheory.convolution_precompR_apply
      ((ContinuousLinearMap.mul ℝ ℝ).precompR ℂ) hu hcompact hcontinuous x 1,
    MeasureTheory.convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hu
      (hcompact_apply 1) (hcontinuous_apply 1) x 1,
    MeasureTheory.convolution_precompR_apply
      ((ContinuousLinearMap.mul ℝ ℝ).precompR ℂ) hu hcompact hcontinuous x Complex.I,
    MeasureTheory.convolution_precompR_apply (ContinuousLinearMap.mul ℝ ℝ) hu
      (hcompact_apply Complex.I) (hcontinuous_apply Complex.I) x Complex.I]
  simp only [MeasureTheory.convolution_def, Function.comp_apply]
  rw [← integral_add (hintegrable 1 1) (hintegrable Complex.I Complex.I)]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    F, mulPrecompR2, ContinuousLinearMap.precompR_apply]
  change u y * fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) (x - y) 1 1 +
      u y * fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) (x - y) Complex.I Complex.I =
    u y * (fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) (x - y) 1 1 +
      fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) (x - y) Complex.I Complex.I)
  ring

theorem testFunctionLaplacian_apply_eq_laplacian
    (ρ : TestFunction complexPlane ℝ ⊤) (x : ℂ) :
    testFunctionLaplacian ρ x = Δ (ρ : ℂ → ℝ) x := by
  rw [testFunctionLaplacian,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hfirst (v : ℂ) :
      (fun z => (TestFunction.lineDerivCLM ℝ v ρ :
        TestFunction complexPlane ℝ ⊤) z) =
        fun z => fderiv ℝ (ρ : ℂ → ℝ) z v := by
    funext z
    have hd : DifferentiableAt ℝ (ρ : ℂ → ℝ) z :=
      (ρ.contDiff.differentiable (by simp)).differentiableAt
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      hd.lineDeriv_eq_fderiv]
  have hsecond (v : ℂ) :
      (TestFunction.lineDerivCLM ℝ v
        (TestFunction.lineDerivCLM ℝ v ρ : TestFunction complexPlane ℝ ⊤) :
          TestFunction complexPlane ℝ ⊤) x =
        fderiv ℝ (fderiv ℝ (ρ : ℂ → ℝ)) x v v := by
    have hd : DifferentiableAt ℝ
        (fun z => (TestFunction.lineDerivCLM ℝ v ρ :
          TestFunction complexPlane ℝ ⊤) z) x :=
      ((TestFunction.lineDerivCLM ℝ v ρ :
        TestFunction complexPlane ℝ ⊤).contDiff.differentiable
          (by simp)).differentiableAt
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      hd.lineDeriv_eq_fderiv, hfirst]
    have hcd : ContDiff ℝ 1 (fderiv ℝ (ρ : ℂ → ℝ)) :=
      ρ.contDiff.fderiv_right (by exact WithTop.coe_le_coe.mpr le_top)
    have hc : DifferentiableAt ℝ (fderiv ℝ (ρ : ℂ → ℝ)) x :=
      (hcd.differentiable one_ne_zero).differentiableAt
    rw [fderiv_clm_apply (c := fun z => fderiv ℝ (ρ : ℂ → ℝ) z)
      (u := fun _ : ℂ => v) hc (differentiableAt_const v)]
    simp
  change
    (TestFunction.lineDerivCLM ℝ (1 : ℂ)
      (TestFunction.lineDerivCLM ℝ (1 : ℂ) ρ : TestFunction complexPlane ℝ ⊤) :
        TestFunction complexPlane ℝ ⊤) x +
    (TestFunction.lineDerivCLM ℝ Complex.I
      (TestFunction.lineDerivCLM ℝ Complex.I ρ : TestFunction complexPlane ℝ ⊤) :
        TestFunction complexPlane ℝ ⊤) x = _
  rw [hsecond 1, hsecond Complex.I]

noncomputable def reverseTranslateTestFunction (x : ℂ)
    (ρ : TestFunction complexPlane ℝ ⊤) :
    TestFunction complexPlane ℝ ⊤ where
  toFun y := ρ (x - y)
  contDiff' := ρ.contDiff.comp (contDiff_const.sub contDiff_id)
  hasCompactSupport' :=
    ρ.hasCompactSupport.comp_homeomorph (Homeomorph.subLeft x)
  tsupport_subset' := subset_univ _

@[simp] theorem reverseTranslateTestFunction_apply (x y : ℂ)
    (ρ : TestFunction complexPlane ℝ ⊤) :
    reverseTranslateTestFunction x ρ y = ρ (x - y) := rfl

theorem lineDerivCLM_reverseTranslateTestFunction_apply
    (x y v : ℂ) (ρ : TestFunction complexPlane ℝ ⊤) :
    (TestFunction.lineDerivCLM ℝ v (reverseTranslateTestFunction x ρ) :
      TestFunction complexPlane ℝ ⊤) y =
      (TestFunction.lineDerivCLM ℝ (-v) ρ :
        TestFunction complexPlane ℝ ⊤) (x - y) := by
  have hρ := testFunction_hasLineDerivAt ρ (x - y) (-v)
  have hcomp : HasLineDerivAt ℝ (fun w : ℂ => ρ (x - w))
      ((TestFunction.lineDerivCLM ℝ (-v) ρ :
        TestFunction complexPlane ℝ ⊤) (x - y)) y v := by
    rw [HasLineDerivAt] at hρ ⊢
    convert hρ using 1
    funext t
    apply congrArg ρ
    module
  exact (testFunction_hasLineDerivAt
    (reverseTranslateTestFunction x ρ) y v).unique hcomp

theorem lineDerivCLM_reverseTranslateTestFunction
    (x v : ℂ) (ρ : TestFunction complexPlane ℝ ⊤) :
    (TestFunction.lineDerivCLM ℝ v (reverseTranslateTestFunction x ρ) :
      TestFunction complexPlane ℝ ⊤) =
      reverseTranslateTestFunction x
        (TestFunction.lineDerivCLM ℝ (-v) ρ :
          TestFunction complexPlane ℝ ⊤) := by
  ext y
  exact lineDerivCLM_reverseTranslateTestFunction_apply x y v ρ

theorem testFunctionLaplacian_reverseTranslateTestFunction
    (x y : ℂ) (ρ : TestFunction complexPlane ℝ ⊤) :
    testFunctionLaplacian (reverseTranslateTestFunction x ρ) y =
      testFunctionLaplacian ρ (x - y) := by
  rw [testFunctionLaplacian, testFunctionLaplacian]
  change
    (TestFunction.lineDerivCLM ℝ (1 : ℂ)
      (TestFunction.lineDerivCLM ℝ (1 : ℂ)
        (reverseTranslateTestFunction x ρ) : TestFunction complexPlane ℝ ⊤) :
          TestFunction complexPlane ℝ ⊤) y +
    (TestFunction.lineDerivCLM ℝ Complex.I
      (TestFunction.lineDerivCLM ℝ Complex.I
        (reverseTranslateTestFunction x ρ) : TestFunction complexPlane ℝ ⊤) :
          TestFunction complexPlane ℝ ⊤) y = _
  have hnegOp (v : ℂ) :
      (TestFunction.lineDerivCLM ℝ (-v) :
        TestFunction complexPlane ℝ ⊤ →L[ℝ]
          TestFunction complexPlane ℝ ⊤) =
        -(TestFunction.lineDerivCLM ℝ v :
          TestFunction complexPlane ℝ ⊤ →L[ℝ]
            TestFunction complexPlane ℝ ⊤) := by
    rw [show -v = (-1 : ℝ) • v by simp,
      TestFunction.lineDerivCLM_smul]
    simp
  have htwoneg (v : ℂ) :
      (TestFunction.lineDerivCLM ℝ (-v)
        (TestFunction.lineDerivCLM ℝ (-v) ρ :
          TestFunction complexPlane ℝ ⊤) :
            TestFunction complexPlane ℝ ⊤) =
        (TestFunction.lineDerivCLM ℝ v
          (TestFunction.lineDerivCLM ℝ v ρ :
            TestFunction complexPlane ℝ ⊤) :
              TestFunction complexPlane ℝ ⊤) := by
    rw [hnegOp v]
    simp
  rw [lineDerivCLM_reverseTranslateTestFunction x (1 : ℂ) ρ,
    lineDerivCLM_reverseTranslateTestFunction x (1 : ℂ)
      (TestFunction.lineDerivCLM ℝ (-(1 : ℂ)) ρ :
        TestFunction complexPlane ℝ ⊤),
    lineDerivCLM_reverseTranslateTestFunction x Complex.I ρ,
    lineDerivCLM_reverseTranslateTestFunction x Complex.I
      (TestFunction.lineDerivCLM ℝ (-Complex.I) ρ :
        TestFunction complexPlane ℝ ⊤)]
  simp only [reverseTranslateTestFunction_apply]
  rw [htwoneg 1, htwoneg Complex.I]
  change
    (TestFunction.lineDerivCLM ℝ (1 : ℂ)
      (TestFunction.lineDerivCLM ℝ (1 : ℂ) ρ : TestFunction complexPlane ℝ ⊤) :
        TestFunction complexPlane ℝ ⊤) (x - y) +
    (TestFunction.lineDerivCLM ℝ Complex.I
      (TestFunction.lineDerivCLM ℝ Complex.I ρ : TestFunction complexPlane ℝ ⊤) :
        TestFunction complexPlane ℝ ⊤) (x - y) = _
  rfl

theorem laplacian_smooth_logPotential_eq
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (ρ : TestFunction complexPlane ℝ ⊤) (x : ℂ) :
    Δ (smoothByTestFunction ρ (logPotential μ)) x =
      (2 * Real.pi) * ∫ a : K, ρ (x - (a : ℂ)) ∂μ := by
  rw [laplacian_smoothByTestFunction ρ
    (locallyIntegrable_logPotential hK μ) x]
  let ψ := reverseTranslateTestFunction x ρ
  have heq :
      (∫ y : ℂ, logPotential μ y * Δ (ρ : ℂ → ℝ) (x - y) ∂volume) =
        distributionLaplacian (logPotentialDistribution μ) ψ := by
    rw [distributionLaplacian_apply,
      logPotentialDistribution_apply hK μ]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [testFunctionLaplacian_reverseTranslateTestFunction,
      testFunctionLaplacian_apply_eq_laplacian]
    ring
  rw [heq, distributionLaplacian_logPotentialDistribution_apply hK μ]
  congr 1

theorem laplacian_smooth_logPotential_nonneg
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (ρ : TestFunction complexPlane ℝ ⊤) (hρ : ∀ z, 0 ≤ ρ z) (x : ℂ) :
    0 ≤ Δ (smoothByTestFunction ρ (logPotential μ)) x := by
  rw [laplacian_smooth_logPotential_eq hK μ ρ x]
  exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
    (integral_nonneg fun a => hρ (x - (a : ℂ)))

theorem laplacian_smoothByTestFunction_nonneg_of_weak
    {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (huΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∀ z, 0 ≤ ψ z) →
        0 ≤ ∫ z : ℂ, u z * testFunctionLaplacian ψ z ∂volume)
    (ρ : TestFunction complexPlane ℝ ⊤) (hρ : ∀ z, 0 ≤ ρ z)
    (x : ℂ) :
    0 ≤ Δ (smoothByTestFunction ρ u) x := by
  rw [laplacian_smoothByTestFunction ρ hu x]
  have h := huΔ (reverseTranslateTestFunction x ρ)
    (fun z => hρ (x - z))
  have heq : (∫ z : ℂ, u z *
      testFunctionLaplacian (reverseTranslateTestFunction x ρ) z ∂volume) =
      ∫ z : ℂ, u z * Δ (ρ : ℂ → ℝ) (x - z) ∂volume := by
    apply integral_congr_ae
    filter_upwards [] with z
    rw [testFunctionLaplacian_reverseTranslateTestFunction,
      testFunctionLaplacian_apply_eq_laplacian]
  rw [← heq]
  exact h

theorem smooth_integrationByParts_once
    {w : ℂ → ℝ} (hw : ContDiff ℝ 1 w) (v : ℂ)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, w z *
        ((TestFunction.lineDerivCLM ℝ v φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) =
      -∫ z : ℂ, fderiv ℝ w z v * φ z ∂volume := by
  have hwd : Continuous (fun z => fderiv ℝ w z v) :=
    (hw.continuous_fderiv one_ne_zero).clm_apply continuous_const
  apply integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℝ) (v := v)
  · exact integrable_mul_testFunction_of_continuous hwd φ
  · exact integrable_mul_testFunction_of_continuous hw.continuous
      (TestFunction.lineDerivCLM ℝ v φ)
  · exact integrable_mul_testFunction_of_continuous hw.continuous φ
  · intro z _hz
    exact (hw.differentiable one_ne_zero z).hasFDerivAt.hasLineDerivAt v
  · intro z _hz
    exact testFunction_hasLineDerivAt φ z v

theorem smooth_integrationByParts_twice
    {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) (v : ℂ)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, w z *
        ((TestFunction.lineDerivCLM ℝ v
          (TestFunction.lineDerivCLM ℝ v φ :
            TestFunction complexPlane ℝ ⊤) :
            TestFunction complexPlane ℝ ⊤) z) ∂volume) =
      ∫ z : ℂ, fderiv ℝ (fun y => fderiv ℝ w y v) z v * φ z ∂volume := by
  have hw1 : ContDiff ℝ 1 w := hw.of_le (by norm_num)
  have hfd : ContDiff ℝ 1 (fderiv ℝ w) :=
    hw.fderiv_right (by norm_num)
  have hline : ContDiff ℝ 1 (fun y => fderiv ℝ w y v) :=
    hfd.clm_apply contDiff_const
  rw [smooth_integrationByParts_once hw1 v
    (TestFunction.lineDerivCLM ℝ v φ)]
  rw [smooth_integrationByParts_once hline v φ]
  simp

theorem secondDirectionalFDeriv_eq_iteratedFDeriv
    {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) (v : ℂ) (x : ℂ) :
    fderiv ℝ (fun y => fderiv ℝ w y v) x v =
      fderiv ℝ (fderiv ℝ w) x v v := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ w) :=
    hw.fderiv_right (by norm_num)
  have hc : DifferentiableAt ℝ (fderiv ℝ w) x :=
    (hfd.differentiable one_ne_zero).differentiableAt
  rw [fderiv_clm_apply (c := fun y => fderiv ℝ w y)
    (u := fun _ : ℂ => v) hc (differentiableAt_const v)]
  simp

theorem continuous_laplacian_of_contDiff
    {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w) :
    Continuous (Δ w) := by
  have hfd : ContDiff ℝ 1 (fderiv ℝ w) :=
    hw.fderiv_right (by norm_num)
  have hsecondContinuous (v : ℂ) : Continuous
      (fun z => fderiv ℝ (fun y => fderiv ℝ w y v) z v) := by
    have hline : ContDiff ℝ 1 (fun y => fderiv ℝ w y v) :=
      hfd.clm_apply contDiff_const
    exact (hline.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsum := (hsecondContinuous 1).add (hsecondContinuous Complex.I)
  convert hsum using 1
  funext z
  change Δ w z =
    fderiv ℝ (fun y => fderiv ℝ w y 1) z 1 +
      fderiv ℝ (fun y => fderiv ℝ w y Complex.I) z Complex.I
  rw [secondDirectionalFDeriv_eq_iteratedFDeriv hw,
    secondDirectionalFDeriv_eq_iteratedFDeriv hw,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one]

theorem smooth_laplacian_integrationByParts
    {w : ℂ → ℝ} (hw : ContDiff ℝ 2 w)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, w z * testFunctionLaplacian φ z ∂volume) =
      ∫ z : ℂ, Δ w z * φ z ∂volume := by
  let D1 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) φ
  let D11 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) D1
  let DI : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I φ
  let DII : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I DI
  have hlap (z : ℂ) : testFunctionLaplacian φ z = D11 z + DII z := by
    rw [testFunctionLaplacian]
    rfl
  have hwD11 : Integrable (fun z : ℂ => w z * D11 z) volume :=
    integrable_mul_testFunction_of_continuous hw.continuous D11
  have hwDII : Integrable (fun z : ℂ => w z * DII z) volume :=
    integrable_mul_testFunction_of_continuous hw.continuous DII
  have hfd : ContDiff ℝ 1 (fderiv ℝ w) :=
    hw.fderiv_right (by norm_num)
  have hsecondContinuous (v : ℂ) : Continuous
      (fun z => fderiv ℝ (fun y => fderiv ℝ w y v) z v) := by
    have hline : ContDiff ℝ 1 (fun y => fderiv ℝ w y v) :=
      hfd.clm_apply contDiff_const
    exact (hline.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hsecond1 : Integrable (fun z : ℂ =>
      fderiv ℝ (fun y => fderiv ℝ w y (1 : ℂ)) z 1 * φ z) volume :=
    integrable_mul_testFunction_of_continuous (hsecondContinuous 1) φ
  have hsecondI : Integrable (fun z : ℂ =>
      fderiv ℝ (fun y => fderiv ℝ w y Complex.I) z Complex.I * φ z) volume :=
    integrable_mul_testFunction_of_continuous (hsecondContinuous Complex.I) φ
  calc
    (∫ z : ℂ, w z * testFunctionLaplacian φ z ∂volume) =
        ∫ z : ℂ, (w z * D11 z + w z * DII z) ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [hlap]
      ring

    _ = (∫ z : ℂ, w z * D11 z ∂volume) +
        ∫ z : ℂ, w z * DII z ∂volume := by
      rw [integral_add hwD11 hwDII]
    _ = (∫ z : ℂ,
          fderiv ℝ (fun y => fderiv ℝ w y (1 : ℂ)) z 1 * φ z ∂volume) +
        ∫ z : ℂ,
          fderiv ℝ (fun y => fderiv ℝ w y Complex.I) z Complex.I * φ z
            ∂volume := by
      rw [show D11 = TestFunction.lineDerivCLM ℝ (1 : ℂ)
          (TestFunction.lineDerivCLM ℝ (1 : ℂ) φ) from rfl,
        show DII = TestFunction.lineDerivCLM ℝ Complex.I
          (TestFunction.lineDerivCLM ℝ Complex.I φ) from rfl,
        smooth_integrationByParts_twice hw 1 φ,
        smooth_integrationByParts_twice hw Complex.I φ]
    _ = ∫ z : ℂ,
        (fderiv ℝ (fun y => fderiv ℝ w y (1 : ℂ)) z 1 * φ z +
          fderiv ℝ (fun y => fderiv ℝ w y Complex.I) z Complex.I * φ z)
          ∂volume := by
      rw [integral_add hsecond1 hsecondI]
    _ = ∫ z : ℂ, Δ w z * φ z ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      rw [secondDirectionalFDeriv_eq_iteratedFDeriv hw,
        secondDirectionalFDeriv_eq_iteratedFDeriv hw,
        InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
      simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      ring

noncomputable def Ζa (n : ℕ) :
    TestFunction complexPlane ℝ ⊤ :=
  ⟨(positiveApproxBump n).normed volume,
    (positiveApproxBump n).contDiff_normed,
    (positiveApproxBump n).hasCompactSupport_normed,
    subset_univ _⟩

theorem positiveApproxTestFunction_nonneg (n : ℕ) (x : ℂ) :
    0 ≤ Ζa n x :=
  (positiveApproxBump n).nonneg_normed x

theorem smoothByPositiveApprox_eq (u : ℂ → ℝ) (n : ℕ) :
    smoothByTestFunction (Ζa n) u =
      (positiveApproxBump n).normed volume ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] u := by
  funext x
  rw [show smoothByTestFunction (Ζa n) u x =
      (u ⋆[ContinuousLinearMap.mul ℝ ℝ, volume]
        (positiveApproxBump n).normed volume) x from rfl]
  rw [← MeasureTheory.convolution_flip]
  have hL : (ContinuousLinearMap.mul ℝ ℝ).flip =
      ContinuousLinearMap.lsmul ℝ ℝ := by
    apply ContinuousLinearMap.ext
    intro a
    apply ContinuousLinearMap.ext
    intro b
    exact mul_comm b a
  rw [hL]

theorem smoothByPositiveApprox_const (n : ℕ) (c : ℝ) (x : ℂ) :
    smoothByTestFunction (Ζa n) (fun _ : ℂ => c) x = c := by
  rw [smoothByPositiveApprox_eq, MeasureTheory.convolution_def]
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  rw [integral_mul_const, (positiveApproxBump n).integral_normed, one_mul]

theorem smoothByPositiveApprox_mono
    (n : ℕ) {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (huv : ∀ z, u z ≤ v z) (x : ℂ) :
    smoothByTestFunction (Ζa n) u x ≤
      smoothByTestFunction (Ζa n) v x := by
  rw [smoothByPositiveApprox_eq, smoothByPositiveApprox_eq]
  apply MeasureTheory.convolution_mono_right
  · exact ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (positiveApproxBump n).continuous_normed hu) x
  · exact ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (ContinuousLinearMap.lsmul ℝ ℝ)
      (positiveApproxBump n).continuous_normed hv) x
  · exact (positiveApproxBump n).nonneg_normed
  · exact huv

theorem smoothByPositiveApprox_mono_ae
    (n : ℕ) {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (huv : u ≤ᵐ[volume] v) (x : ℂ) :
    smoothByTestFunction (Ζa n) u x ≤
      smoothByTestFunction (Ζa n) v x := by
  rw [smoothByPositiveApprox_eq, smoothByPositiveApprox_eq]
  rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
  have huInt :=
    ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((positiveApproxBump n).continuous_normed (μ := volume)) hu) x
  have hvInt :=
    ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (μ := volume)
      (ContinuousLinearMap.lsmul ℝ ℝ)
      ((positiveApproxBump n).continuous_normed (μ := volume)) hv) x
  apply integral_mono_ae huInt hvInt
  have htranslate : ∀ᵐ t : ℂ ∂volume, u (x - t) ≤ v (x - t) :=
    (quasiMeasurePreserving_sub_left_of_right_invariant volume x).tendsto_ae huv
  filter_upwards [htranslate] with t ht
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  exact mul_le_mul_of_nonneg_left ht
    ((positiveApproxBump n).nonneg_normed (μ := volume) t)

theorem smoothByPositiveApprox_sub
    (n : ℕ) {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (x : ℂ) :
    smoothByTestFunction (Ζa n) (u - v) x =
      smoothByTestFunction (Ζa n) u x -
        smoothByTestFunction (Ζa n) v x := by
  simp only [smoothByPositiveApprox_eq, MeasureTheory.convolution_def,
    Pi.sub_apply]
  have huInt :=
    ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      ((positiveApproxBump n).continuous_normed (μ := volume)) hu) x
  have hvInt :=
    ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      ((positiveApproxBump n).continuous_normed (μ := volume)) hv) x
  rw [← integral_sub huInt hvInt]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  ring

theorem tendsto_smoothByPositiveApprox_prod
    {g : ℂ → ℝ} (hg : Continuous g) (a : ℂ) :
    Tendsto
      (fun p : ℕ × ℂ =>
        smoothByTestFunction (Ζa p.1) g p.2)
      (atTop ×ˢ 𝓝 a) (𝓝 (g a)) := by
  have hconv := ContDiffBump.convolution_tendsto_right
    (μ := volume)
    (φ := fun p : ℕ × ℂ => positiveApproxBump p.1)
    (g := fun _p : ℕ × ℂ => g)
    (k := fun p : ℕ × ℂ => p.2)
    (x₀ := a) (z₀ := g a)
    (tendsto_positiveApproxRadius.comp tendsto_fst)
    (Eventually.of_forall fun _ => hg.aestronglyMeasurable)
    ((hg.tendsto a).comp tendsto_snd)
    tendsto_snd
  simpa only [positiveApproxBump_rOut, smoothByPositiveApprox_eq,
    Function.uncurry_apply_pair] using hconv

theorem smoothByPositiveApprox_le_of_le_on_ball
    (n : ℕ) {g : ℂ → ℝ} (hg : LocallyIntegrable g volume)
    (x : ℂ) (C : ℝ)
    (hle : ∀ y ∈ Metric.ball x (positiveApproxRadius n), g y ≤ C) :
    smoothByTestFunction (Ζa n) g x ≤ C := by
  rw [smoothByPositiveApprox_eq]
  have hgInt :=
    ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      ((positiveApproxBump n).continuous_normed (μ := volume)) hg) x
  have hcInt :=
    ((positiveApproxBump n).hasCompactSupport_normed.convolutionExists_left
      (μ := volume) (ContinuousLinearMap.lsmul ℝ ℝ)
      ((positiveApproxBump n).continuous_normed (μ := volume))
        (show LocallyIntegrable (fun _ : ℂ => C) volume from
          continuous_const.locallyIntegrable)) x
  have hmono :
      (((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x ≤
        (((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun _ : ℂ => C)) x := by
    rw [MeasureTheory.convolution_def, MeasureTheory.convolution_def]
    apply integral_mono hgInt hcInt
    intro t
    simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
    by_cases ht : (positiveApproxBump n).normed volume t = 0
    · simp only [ht, zero_mul]
      exact le_rfl
    · have htball : t ∈ Metric.ball 0 (positiveApproxRadius n) := by
        rw [← positiveApproxBump_rOut n,
          ← (positiveApproxBump n).support_normed_eq (μ := volume)]
        exact ht
      have hxt : x - t ∈ Metric.ball x (positiveApproxRadius n) := by
        simp only [Metric.mem_ball, dist_eq_norm, sub_zero] at htball
        simpa only [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left,
          norm_neg] using htball
      exact mul_le_mul_of_nonneg_left (hle (x - t) hxt)
        ((positiveApproxBump n).nonneg_normed (μ := volume) t)
  rw [show (((positiveApproxBump n).normed volume) ⋆[
      ContinuousLinearMap.lsmul ℝ ℝ, volume] (fun _ : ℂ => C)) x = C by
    simpa only [← smoothByPositiveApprox_eq] using
      smoothByPositiveApprox_const n C x] at hmono
  exact hmono

theorem abs_smoothByPositiveApprox_le
    (n : ℕ) {g : ℂ → ℝ} (hg : LocallyIntegrable g volume)
    (C : ℝ) (hC : 0 ≤ C) (hbound : ∀ y, |g y| ≤ C) (x : ℂ) :
    |smoothByTestFunction (Ζa n) g x| ≤ C := by
  rw [smoothByPositiveApprox_eq, MeasureTheory.convolution_def]
  calc
    |∫ t : ℂ, (ContinuousLinearMap.lsmul ℝ ℝ)
        ((positiveApproxBump n).normed volume t) (g (x - t)) ∂volume| ≤
        ∫ t : ℂ, |(positiveApproxBump n).normed volume t * g (x - t)|
          ∂volume := by
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul,
        Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun t : ℂ =>
          (ContinuousLinearMap.lsmul ℝ ℝ)
            ((positiveApproxBump n).normed volume t) (g (x - t)))
    _ ≤ ∫ t : ℂ, (positiveApproxBump n).normed volume t * C ∂volume := by
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun t => abs_nonneg _
      · exact ((positiveApproxBump n).integrable_normed (μ := volume)).mul_const C
      · filter_upwards [] with t
        rw [abs_mul,
          abs_of_nonneg ((positiveApproxBump n).nonneg_normed (μ := volume) t)]
        exact mul_le_mul_of_nonneg_left (hbound (x - t))
          ((positiveApproxBump n).nonneg_normed (μ := volume) t)
    _ = C := by
      rw [integral_mul_const, (positiveApproxBump n).integral_normed, one_mul]

theorem ae_tendsto_smoothByPositiveApprox
    {u : ℂ → ℝ} (hu : LocallyIntegrable u volume) :
    ∀ᵐ x : ℂ ∂volume,
      Tendsto (fun n => smoothByTestFunction (Ζa n) u x)
        atTop (𝓝 (u x)) := by
  have hratio : ∀ᶠ n : ℕ in atTop,
      (positiveApproxBump n).rOut ≤ 2 * (positiveApproxBump n).rIn := by
    filter_upwards [] with n
    dsimp [positiveApproxBump]
    linarith
  have h := ContDiffBump.ae_convolution_tendsto_right_of_locallyIntegrable
    (φ := positiveApproxBump) tendsto_positiveApproxRadius hratio hu
  filter_upwards [h] with x hx
  simpa only [smoothByPositiveApprox_eq] using hx

theorem abs_le_regularizedAbs {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    |t| ≤ regularizedAbs δ t := by
  have hsum : 0 < Real.exp (t / δ) + Real.exp (-t / δ) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [regularizedAbs]
  rw [mul_comm δ, ← div_le_iff₀ hδ]
  rw [Real.le_log_iff_exp_le hsum]
  by_cases ht : 0 ≤ t
  · rw [abs_of_nonneg ht]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_neg (lt_of_not_ge ht)]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

theorem regularizedAbs_le_abs_add {δ : ℝ} (hδ : 0 < δ) (t : ℝ) :
    regularizedAbs δ t ≤ |t| + δ * Real.log 2 := by
  have htdiv : t / δ ≤ |t| / δ :=
    (div_le_div_iff_of_pos_right hδ).mpr (le_abs_self t)
  have hnegdiv : -t / δ ≤ |t| / δ :=
    (div_le_div_iff_of_pos_right hδ).mpr (neg_le_abs t)
  have hsum : Real.exp (t / δ) + Real.exp (-t / δ) ≤
      2 * Real.exp (|t| / δ) := by
    have h1 := Real.exp_le_exp.mpr htdiv
    have h2 := Real.exp_le_exp.mpr hnegdiv
    linarith
  have hlog : Real.log (Real.exp (t / δ) + Real.exp (-t / δ)) ≤
      Real.log (2 * Real.exp (|t| / δ)) := by
    exact Real.log_le_log (add_pos (Real.exp_pos _) (Real.exp_pos _)) hsum
  rw [regularizedAbs]
  calc
    δ * Real.log (Real.exp (t / δ) + Real.exp (-t / δ)) ≤
        δ * Real.log (2 * Real.exp (|t| / δ)) :=
      mul_le_mul_of_nonneg_left hlog hδ.le
    _ = |t| + δ * Real.log 2 := by
      rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp]
      field_simp
      ring

theorem max_le_regularizedMax {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    max a b ≤ (2 : ℝ)⁻¹ * (a + b + regularizedAbs δ (a - b)) := by
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]
    have habs := abs_le_regularizedAbs hδ (a - b)
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at habs
    linarith
  · rw [if_neg h]
    have hba : b ≤ a := le_of_not_ge h
    have habs := abs_le_regularizedAbs hδ (a - b)
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at habs
    linarith

theorem regularizedMax_le_max_add {δ : ℝ} (hδ : 0 < δ) (a b : ℝ) :
    (2 : ℝ)⁻¹ * (a + b + regularizedAbs δ (a - b)) ≤
      max a b + δ * Real.log 2 / 2 := by
  have habs := regularizedAbs_le_abs_add hδ (a - b)
  rw [max_def]
  by_cases h : a ≤ b
  · rw [if_pos h]
    rw [abs_of_nonpos (sub_nonpos.mpr h)] at habs
    linarith
  · have hba : b ≤ a := le_of_not_ge h
    rw [if_neg h]
    rw [abs_of_nonneg (sub_nonneg.mpr hba)] at habs
    linarith

theorem integral_abs_normedBump_convolution_le
    (ρ : ContDiffBump (0 : ℂ)) {f : ℂ → ℝ} (hf : Integrable f volume) :
    (∫ x : ℂ, |((ρ.normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x| ∂volume) ≤
      ∫ x : ℂ, |f x| ∂volume := by
  have hρint : Integrable (ρ.normed volume) volume :=
    (ρ.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞) (ρ.normed volume)).continuous.integrable_of_hasCompactSupport
      ρ.hasCompactSupport_normed
  have hfabs : Integrable (fun x => |f x|) volume := by
    simpa only [Real.norm_eq_abs] using hf.norm
  have hconv : Integrable
      ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) volume :=
    hρint.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hconvabs : Integrable
      ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
        fun x => |f x|) volume :=
    hρint.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hfabs
  have hpoint (x : ℂ) :
      |((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x| ≤
        ((ρ.normed volume) ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume]
          fun y => |f y|) x := by
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    calc
      |∫ t : ℂ, ρ.normed volume t * f (x - t) ∂volume| ≤
          ∫ t : ℂ, |ρ.normed volume t * f (x - t)| ∂volume :=
        abs_integral_le_integral_abs
      _ = ∫ t : ℂ, ρ.normed volume t * |f (x - t)| ∂volume := by
        apply integral_congr_ae
        filter_upwards [] with t
        rw [abs_mul, abs_of_nonneg (ρ.nonneg_normed t)]
  calc
    (∫ x : ℂ, |((ρ.normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x| ∂volume) ≤
        ∫ x : ℂ, ((ρ.normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] fun y => |f y|) x ∂volume := by
      exact integral_mono (by simpa [Real.norm_eq_abs] using hconv.norm)
        hconvabs hpoint
    _ = (∫ x : ℂ, ρ.normed volume x ∂volume) *
        (∫ x : ℂ, |f x| ∂volume) := by
      simpa only [ContinuousLinearMap.lsmul_apply, smul_eq_mul] using
        MeasureTheory.integral_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
          hρint hfabs
    _ = ∫ x : ℂ, |f x| ∂volume := by
      rw [ρ.integral_normed, one_mul]

theorem tendsto_integral_abs_mollifyCompactlySupported
    (f : C_c(ℂ, ℝ)) :
    Tendsto (fun n => ∫ x : ℂ, |mollifyCompactlySupported f n x - f x| ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨R, hR⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
  let R' : ℝ := max R 0
  let S : Set ℂ := Metric.closedBall 0 (1 + R')
  have hR' : 0 ≤ R' := le_max_right R 0
  have hfR : tsupport f ⊆ Metric.closedBall 0 R' :=
    hR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hfS : tsupport f ⊆ S :=
    hfR.trans (Metric.closedBall_subset_closedBall (by dsimp [R']; linarith))
  have hmS (n : ℕ) : tsupport (mollifyCompactlySupported f n) ⊆ S := by
    exact tsupport_mollifyCompactlySupported_subset_closedBall f hR' hfR n
  have hScompact : IsCompact S := isCompact_closedBall 0 (1 + R')
  have hfull (n : ℕ) :
      (∫ x : ℂ, |mollifyCompactlySupported f n x - f x| ∂volume) =
        ∫ x : ℂ in S, |mollifyCompactlySupported f n x - f x| ∂volume := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    have hxm : x ∉ tsupport (mollifyCompactlySupported f n) :=
      fun h => hx (hmS n h)
    have hxf : x ∉ tsupport f := fun h => hx (hfS h)
    rw [image_eq_zero_of_notMem_tsupport hxm,
      image_eq_zero_of_notMem_tsupport hxf, sub_zero, abs_zero]
  let C : ℕ → ℝ := fun n =>
    ‖(mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ) -
      f.toBoundedContinuousFunction‖
  have hC : Tendsto C atTop (𝓝 0) := by
    have hconst : Tendsto
        (fun _ : ℕ => f.toBoundedContinuousFunction) atTop
          (𝓝 f.toBoundedContinuousFunction) := tendsto_const_nhds
    have hsub := (tendsto_mollifyCompactlySupported f).sub hconst
    have hnorm := hsub.norm
    simpa only [C, sub_self, norm_zero] using hnorm
  have hupper : Tendsto (fun n => C n * volume.real S) atTop (𝓝 0) := by
    simpa using hC.mul_const (volume.real S)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · intro n
    exact integral_nonneg fun x => abs_nonneg _
  · intro n
    change (∫ x : ℂ, |mollifyCompactlySupported f n x - f x| ∂volume) ≤
      C n * volume.real S
    rw [hfull n]
    have hbound := norm_setIntegral_le_of_norm_le_const_ae
      (μ := volume) (s := S) (f := fun x : ℂ =>
        |mollifyCompactlySupported f n x - f x|)
      hScompact.measure_lt_top
      (Eventually.of_forall fun x => by
        have hx := BoundedContinuousFunction.norm_coe_le_norm
          ((mollifyCompactlySupported f n : BoundedContinuousFunction ℂ ℝ) -
            f.toBoundedContinuousFunction) x
        change |mollifyCompactlySupported f n x - f x| ≤ C n at hx
        simpa only [Real.norm_eq_abs, abs_abs] using hx)
    have hnonneg : 0 ≤ ∫ x : ℂ in S,
        |mollifyCompactlySupported f n x - f x| ∂volume :=
      integral_nonneg fun x => abs_nonneg _
    simpa only [Real.norm_eq_abs, abs_of_nonneg hnonneg] using hbound

theorem normedBump_convolution_sub
    (ρ : ContDiffBump (0 : ℂ)) {f g : ℂ → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) :
    (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) =
      (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] f) -
        (ρ.normed volume ⋆[ContinuousLinearMap.lsmul ℝ ℝ, volume] g) := by
  funext x
  have hρcont : Continuous (ρ.normed volume) :=
    (ρ.contDiff_normed : ContDiff ℝ (⊤ : ℕ∞) (ρ.normed volume)).continuous
  have hfi := ρ.hasCompactSupport_normed.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hρcont hf.locallyIntegrable x
  have hgi := ρ.hasCompactSupport_normed.convolutionExists_left
    (ContinuousLinearMap.lsmul ℝ ℝ) hρcont hg.locallyIntegrable x
  simp only [MeasureTheory.convolution_def, Pi.sub_apply]
  rw [← integral_sub hfi hgi]
  apply integral_congr_ae
  filter_upwards [] with t
  simp only [ContinuousLinearMap.lsmul_apply, smul_eq_mul]
  ring

theorem tendsto_integral_abs_positiveApproxConvolution
    {f : ℂ → ℝ} (hf : Integrable f volume) :
    Tendsto (fun n => ∫ x : ℂ,
        |(((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x| ∂volume)
      atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨g, hgcompact, hfg, hgcont, hgint⟩ :=
    hf.exists_hasCompactSupport_integral_sub_le (ε := ε / 4) (by positivity)
  let gc : C_c(ℂ, ℝ) := ⟨⟨g, hgcont⟩, hgcompact⟩
  have hgtend := tendsto_integral_abs_mollifyCompactlySupported gc
  rw [Metric.tendsto_atTop] at hgtend
  obtain ⟨N, hN⟩ := hgtend (ε / 4) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hgn := hN n hn
  rw [Real.dist_eq] at hgn
  have hfgabs : Integrable (fun x => |f x - g x|) volume := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hf.sub hgint).norm
  have hgfabs : Integrable (fun x => |g x - f x|) volume := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hgint.sub hf).norm
  have hb : Integrable ((positiveApproxBump n).normed volume) volume :=
    by
      have hbcont : Continuous ((positiveApproxBump n).normed volume) :=
        ((positiveApproxBump n).contDiff_normed :
          ContDiff ℝ (⊤ : ℕ∞) ((positiveApproxBump n).normed volume)).continuous
      exact hbcont.integrable_of_hasCompactSupport
        (positiveApproxBump n).hasCompactSupport_normed
  have hconvf : Integrable
      (((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) volume := by
    exact hb.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
  have hconvg : Integrable
      (((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] g) volume := by
    exact hb.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hgint
  have hconvdiff : Integrable
      (((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) volume := by
    exact hb.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ)
      (hf.sub hgint)
  have hmainInt : Integrable (fun x =>
      |(((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x|) volume := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hconvf.sub hf).norm
  have hgmainInt : Integrable (fun x =>
      |(((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) volume := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using (hconvg.sub hgint).norm
  have hdiffconvInt : Integrable (fun x =>
      |(((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) x|) volume := by
    simpa only [Real.norm_eq_abs] using hconvdiff.norm
  have hsub := normedBump_convolution_sub (positiveApproxBump n) hf hgint
  have hpoint (x : ℂ) :
      |(((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x| ≤
        |(((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) x| +
        |(((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| +
        |g x - f x| := by
    have hx := congrFun hsub x
    rw [Pi.sub_apply] at hx
    calc
      |(((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x| =
          |((((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            (((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x) +
            ((((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x) +
            (g x - f x)| := by
              congr 1
              ring
      _ ≤ |(((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x -
            (((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x| +
            |(((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| +
            |g x - f x| := abs_add_three _ _ _
      _ = _ := by rw [hx]
  have hintUpper :
      (∫ x : ℂ,
        |(((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] f) x - f x| ∂volume) ≤
        (∫ x : ℂ,
          |(((positiveApproxBump n).normed volume) ⋆[
            ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) x| ∂volume) +
        (∫ x : ℂ,
          |(((positiveApproxBump n).normed volume) ⋆[
            ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| ∂volume) +
        ∫ x : ℂ, |g x - f x| ∂volume := by
    calc
      _ ≤ ∫ x : ℂ,
          (|(((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) x| +
            |(((positiveApproxBump n).normed volume) ⋆[
              ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x|) +
            |g x - f x| ∂volume :=
        integral_mono hmainInt ((hdiffconvInt.add hgmainInt).add hgfabs) hpoint
      _ = _ := by
        have hab := integral_add hdiffconvInt hgmainInt
        have habc := integral_add (hdiffconvInt.add hgmainInt) hgfabs
        calc
          _ = (∫ x : ℂ,
                |(((positiveApproxBump n).normed volume) ⋆[
                  ContinuousLinearMap.lsmul ℝ ℝ, volume] (f - g)) x| +
                |(((positiveApproxBump n).normed volume) ⋆[
                  ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| ∂volume) +
              ∫ x : ℂ, |g x - f x| ∂volume := habc
          _ = _ := by rw [hab]
  have hcontract := integral_abs_normedBump_convolution_le
    (positiveApproxBump n) (hf.sub hgint)
  simp only [Pi.sub_apply] at hcontract
  have hfg' : (∫ x : ℂ, |f x - g x| ∂volume) ≤ ε / 4 := by
    simpa only [Real.norm_eq_abs] using hfg
  have hgf' : (∫ x : ℂ, |g x - f x| ∂volume) ≤ ε / 4 := by
    simpa only [abs_sub_comm] using hfg'
  have hgn' :
      (∫ x : ℂ,
        |(((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| ∂volume) < ε / 4 := by
    change |(∫ x : ℂ,
      |(((positiveApproxBump n).normed volume) ⋆[
        ContinuousLinearMap.lsmul ℝ ℝ, volume] g) x - g x| ∂volume) - 0| <
          ε / 4 at hgn
    rw [sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)] at hgn
    exact hgn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun x => abs_nonneg _)]
  exact lt_of_le_of_lt hintUpper (by linarith)

theorem tendsto_setIntegral_abs_smoothByPositiveApprox
    {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    {L : Set ℂ} (hL : IsCompact L) :
    Tendsto (fun n => ∫ x : ℂ in L,
        |smoothByTestFunction (Ζa n) u x - u x| ∂volume)
      atTop (𝓝 0) := by
  obtain ⟨R, hLR⟩ := hL.isBounded.subset_closedBall (0 : ℂ)
  let R' : ℝ := max R 0
  let S : Set ℂ := Metric.closedBall 0 (R' + 1)
  let f : ℂ → ℝ := S.indicator u
  have hR' : 0 ≤ R' := le_max_right R 0
  have hLball : L ⊆ Metric.closedBall 0 R' :=
    hLR.trans (Metric.closedBall_subset_closedBall (le_max_left R 0))
  have hLS : L ⊆ S :=
    hLball.trans (Metric.closedBall_subset_closedBall (by linarith))
  have hScompact : IsCompact S := isCompact_closedBall 0 (R' + 1)
  have hf : Integrable f volume := by
    rw [show f = S.indicator u from rfl,
      integrable_indicator_iff hScompact.measurableSet]
    exact hu.integrableOn_isCompact hScompact
  have hsmooth (n : ℕ) {x : ℂ} (hx : x ∈ L) :
      smoothByTestFunction (Ζa n) u x =
        smoothByTestFunction (Ζa n) f x := by
    rw [smoothByPositiveApprox_eq, smoothByPositiveApprox_eq]
    simp only [MeasureTheory.convolution_def, ContinuousLinearMap.lsmul_apply,
      smul_eq_mul]
    apply integral_congr_ae
    filter_upwards [] with t
    by_cases ht : (positiveApproxBump n).normed volume t = 0
    · simp [ht]
    · have htball : t ∈ Metric.ball 0 (positiveApproxBump n).rOut := by
        rw [← (positiveApproxBump n).support_normed_eq
          (μ := (volume : Measure ℂ))]
        exact ht
      have htnorm : ‖t‖ ≤ 1 := by
        exact (le_of_lt (by simpa [Metric.mem_ball] using htball)).trans
          (positiveApproxRadius_le_one n)
      have hxnorm : ‖x‖ ≤ R' := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hLball hx
      have hxtS : x - t ∈ S := by
        rw [show S = Metric.closedBall 0 (R' + 1) from rfl,
          Metric.mem_closedBall, dist_zero_right]
        exact (norm_sub_le x t).trans (add_le_add hxnorm htnorm)
      rw [show f = S.indicator u from rfl, Set.indicator_of_mem hxtS]
  have hseteq (n : ℕ) :
      (∫ x : ℂ in L,
          |smoothByTestFunction (Ζa n) u x - u x| ∂volume) =
        ∫ x : ℂ in L,
          |smoothByTestFunction (Ζa n) f x - f x| ∂volume := by
    apply MeasureTheory.setIntegral_congr_fun hL.measurableSet
    intro x hx
    change
      |smoothByTestFunction (Ζa n) u x - u x| =
        |smoothByTestFunction (Ζa n) f x - f x|
    rw [hsmooth n hx, show f = S.indicator u from rfl,
      Set.indicator_of_mem (hLS hx)]
  have hglobalInt (n : ℕ) : Integrable (fun x : ℂ =>
      |smoothByTestFunction (Ζa n) f x - f x|) volume := by
    have hb : Integrable ((positiveApproxBump n).normed volume) volume := by
      have hbcont : Continuous ((positiveApproxBump n).normed volume) :=
        ((positiveApproxBump n).contDiff_normed :
          ContDiff ℝ (⊤ : ℕ∞) ((positiveApproxBump n).normed volume)).continuous
      exact hbcont.integrable_of_hasCompactSupport
        (positiveApproxBump n).hasCompactSupport_normed
    have hc : Integrable
        (((positiveApproxBump n).normed volume) ⋆[
          ContinuousLinearMap.lsmul ℝ ℝ, volume] f) volume :=
      hb.integrable_convolution (ContinuousLinearMap.lsmul ℝ ℝ) hf
    simpa only [smoothByPositiveApprox_eq, Pi.sub_apply, Real.norm_eq_abs] using
      (hc.sub hf).norm
  have hle (n : ℕ) :
      (∫ x : ℂ in L,
          |smoothByTestFunction (Ζa n) u x - u x| ∂volume) ≤
        ∫ x : ℂ,
          |smoothByTestFunction (Ζa n) f x - f x| ∂volume := by
    rw [hseteq n]
    exact MeasureTheory.setIntegral_le_integral (hglobalInt n)
      (Eventually.of_forall fun x => abs_nonneg _)
  have hglobal : Tendsto (fun n => ∫ x : ℂ,
      |smoothByTestFunction (Ζa n) f x - f x| ∂volume)
      atTop (𝓝 0) := by
    simpa only [smoothByPositiveApprox_eq] using
      tendsto_integral_abs_positiveApproxConvolution hf
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hglobal
  · exact fun n => integral_nonneg fun x => abs_nonneg _
  · exact hle

theorem abs_regularizedMax_sub_max_le {δ : ℝ} (hδ : 0 < δ)
    (a b c d : ℝ) :
    |(2 : ℝ)⁻¹ * (a + b + regularizedAbs δ (a - b)) - max c d| ≤
      |a - c| + |b - d| + δ * Real.log 2 / 2 := by
  let q : ℝ := (2 : ℝ)⁻¹ * (a + b + regularizedAbs δ (a - b))
  let m : ℝ := max a b
  let p : ℝ := max c d
  let e : ℝ := δ * Real.log 2 / 2
  have hmq : m ≤ q := max_le_regularizedMax hδ a b
  have hqe : q ≤ m + e := regularizedMax_le_max_add hδ a b
  have he : 0 ≤ e := by
    exact div_nonneg (mul_nonneg hδ.le (Real.log_pos one_lt_two).le) (by norm_num)
  have hqm : |q - m| ≤ e := by
    rw [abs_of_nonneg (sub_nonneg.mpr hmq)]
    linarith
  have hmp : |m - p| ≤ |a - c| + |b - d| := by
    refine (abs_max_sub_max_le_max a b c d).trans ?_
    exact max_le (le_add_of_nonneg_right (abs_nonneg _))
      (le_add_of_nonneg_left (abs_nonneg _))
  change |q - p| ≤ |a - c| + |b - d| + e
  calc
    |q - p| = |(q - m) + (m - p)| := by congr 1 <;> ring
    _ ≤ |q - m| + |m - p| := abs_add_le _ _
    _ ≤ e + (|a - c| + |b - d|) := add_le_add hqm hmp
    _ = |a - c| + |b - d| + e := by ring

noncomputable def approximatedMaximum
    (n : ℕ) (u v : ℂ → ℝ) : ℂ → ℝ :=
  regularizedMaxFunction (positiveApproxRadius n)
    (smoothByTestFunction (Ζa n) u)
    (smoothByTestFunction (Ζa n) v)

theorem contDiff_approximatedMaximum
    (n : ℕ) {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume) :
    ContDiff ℝ 2 (approximatedMaximum n u v) := by
  exact contDiff_regularizedMaxFunction (positiveApproxRadius_pos n)
    ((contDiff_smoothByTestFunction (Ζa n) hu).of_le
      (by exact WithTop.coe_le_coe.mpr le_top))
    ((contDiff_smoothByTestFunction (Ζa n) hv).of_le
      (by exact WithTop.coe_le_coe.mpr le_top))

theorem contDiff_top_approximatedMaximum
    (n : ℕ) {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume) :
    ContDiff ℝ (⊤ : ℕ∞) (approximatedMaximum n u v) := by
  exact contDiff_top_regularizedMaxFunction (positiveApproxRadius_pos n)
    (contDiff_smoothByTestFunction (Ζa n) hu)
    (contDiff_smoothByTestFunction (Ζa n) hv)

noncomputable def approximatedMaximumGap
    (n : ℕ) (u v : ℂ → ℝ) : ℂ → ℝ :=
  approximatedMaximum n u v -
    smoothByTestFunction (Ζa n) u

theorem contDiff_top_approximatedMaximumGap
    (n : ℕ) {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume) :
    ContDiff ℝ (⊤ : ℕ∞) (approximatedMaximumGap n u v) :=
  (contDiff_top_approximatedMaximum n hu hv).sub
    (contDiff_smoothByTestFunction (Ζa n) hu)

theorem approximatedMaximumGap_nonneg
    (n : ℕ) (u v : ℂ → ℝ) (x : ℂ) :
    0 ≤ approximatedMaximumGap n u v x := by
  apply sub_nonneg.mpr
  exact (le_max_left
      (smoothByTestFunction (Ζa n) u x)
      (smoothByTestFunction (Ζa n) v x)).trans
    (max_le_regularizedMax (positiveApproxRadius_pos n)
      (smoothByTestFunction (Ζa n) u x)
      (smoothByTestFunction (Ζa n) v x))

theorem approximatedMaximumGap_le
    (n : ℕ) (u v : ℂ → ℝ) (x : ℂ) :
    approximatedMaximumGap n u v x ≤
      max 0
          (smoothByTestFunction (Ζa n) v x -
            smoothByTestFunction (Ζa n) u x) +
        positiveApproxRadius n * Real.log 2 / 2 := by
  let un := smoothByTestFunction (Ζa n) u x
  let vn := smoothByTestFunction (Ζa n) v x
  let r := positiveApproxRadius n * Real.log 2 / 2
  have hmax := regularizedMax_le_max_add
    (positiveApproxRadius_pos n) un vn
  change approximatedMaximum n u v x - un ≤ max 0 (vn - un) + r
  change (2 : ℝ)⁻¹ *
      (un + vn + regularizedAbs (positiveApproxRadius n) (un - vn)) - un ≤ _
  calc
    (2 : ℝ)⁻¹ *
        (un + vn + regularizedAbs (positiveApproxRadius n) (un - vn)) - un ≤
        (max un vn + r) - un := sub_le_sub_right hmax un
    _ = max 0 (vn - un) + r := by
      calc
        max un vn + r - un = (max un vn - un) + r := by ring
        _ = max (un - un) (vn - un) + r := by rw [max_sub_sub_right]
        _ = max 0 (vn - un) + r := by rw [sub_self]

theorem laplacian_approximatedMaximumGap_add_source
    (n : ℕ) {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (x : ℂ) :
    Δ (approximatedMaximumGap n u v) x +
        Δ (smoothByTestFunction (Ζa n) u) x =
      Δ (approximatedMaximum n u v) x := by
  have hmax : ContDiffAt ℝ 2 (approximatedMaximum n u v) x :=
    (contDiff_top_approximatedMaximum n hu hv).contDiffAt.of_le
      (by exact WithTop.coe_le_coe.mpr le_top)
  have href : ContDiffAt ℝ 2
      (smoothByTestFunction (Ζa n) u) x :=
    (contDiff_smoothByTestFunction (Ζa n) hu)
      |>.contDiffAt.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hsub := hmax.laplacian_sub href
  change Δ (approximatedMaximum n u v -
      smoothByTestFunction (Ζa n) u) x =
    Δ (approximatedMaximum n u v) x -
      Δ (smoothByTestFunction (Ζa n) u) x at hsub
  change Δ (approximatedMaximum n u v -
      smoothByTestFunction (Ζa n) u) x +
      Δ (smoothByTestFunction (Ζa n) u) x =
    Δ (approximatedMaximum n u v) x
  linarith

theorem laplacian_approximatedMaximum_nonneg_of_weak
    {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (huΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∀ z, 0 ≤ ψ z) →
        0 ≤ ∫ z : ℂ, u z * testFunctionLaplacian ψ z ∂volume)
    (hvΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∀ z, 0 ≤ ψ z) →
        0 ≤ ∫ z : ℂ, v z * testFunctionLaplacian ψ z ∂volume)
    (n : ℕ) (x : ℂ) :
    0 ≤ Δ (approximatedMaximum n u v) x := by
  apply laplacian_regularizedMaxFunction_nonneg
    (positiveApproxRadius_pos n)
    ((contDiff_smoothByTestFunction (Ζa n) hu).of_le
      (by exact WithTop.coe_le_coe.mpr le_top))
    ((contDiff_smoothByTestFunction (Ζa n) hv).of_le
      (by exact WithTop.coe_le_coe.mpr le_top))
  · exact fun y => laplacian_smoothByTestFunction_nonneg_of_weak
      hu huΔ (Ζa n)
        (positiveApproxTestFunction_nonneg n) y
  · exact fun y => laplacian_smoothByTestFunction_nonneg_of_weak
      hv hvΔ (Ζa n)
        (positiveApproxTestFunction_nonneg n) y

theorem laplacian_approximatedMaximum_logPotential_nonneg
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (n : ℕ) (x : ℂ) :
    0 ≤ Δ (approximatedMaximum n (logPotential μ) (logPotential σ)) x := by
  apply laplacian_regularizedMaxFunction_nonneg
    (positiveApproxRadius_pos n)
    ((contDiff_smoothByTestFunction (Ζa n)
      (locallyIntegrable_logPotential hK μ)).of_le
        (by exact WithTop.coe_le_coe.mpr le_top))
    ((contDiff_smoothByTestFunction (Ζa n)
      (locallyIntegrable_logPotential hE σ)).of_le
        (by exact WithTop.coe_le_coe.mpr le_top))
  · exact fun y => laplacian_smooth_logPotential_nonneg hK μ
      (Ζa n) (positiveApproxTestFunction_nonneg n) y
  · exact fun y => laplacian_smooth_logPotential_nonneg hE σ
      (Ζa n) (positiveApproxTestFunction_nonneg n) y

theorem tendsto_setIntegral_abs_approximatedMaximum
    {u v : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume) {L : Set ℂ} (hL : IsCompact L) :
    Tendsto (fun n => ∫ x : ℂ in L,
        |approximatedMaximum n u v x - max (u x) (v x)| ∂volume)
      atTop (𝓝 0) := by
  have htu := tendsto_setIntegral_abs_smoothByPositiveApprox hu hL
  have htv := tendsto_setIntegral_abs_smoothByPositiveApprox hv hL
  have he0 : Tendsto (fun n => positiveApproxRadius n * Real.log 2 / 2)
      atTop (𝓝 0) := by
    simpa only [mul_div_assoc, zero_mul] using
      tendsto_positiveApproxRadius.mul_const (Real.log 2 / 2)
  have he : Tendsto (fun n => volume.real L *
      (positiveApproxRadius n * Real.log 2 / 2)) atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => volume.real L) atTop
        (𝓝 (volume.real L)) := tendsto_const_nhds
    convert hc.mul he0 using 1 <;> simp
  have hupper : Tendsto (fun n =>
      (∫ x : ℂ in L,
        |smoothByTestFunction (Ζa n) u x - u x| ∂volume) +
      (∫ x : ℂ in L,
        |smoothByTestFunction (Ζa n) v x - v x| ∂volume) +
      volume.real L * (positiveApproxRadius n * Real.log 2 / 2))
      atTop (𝓝 0) := by
    simpa only [zero_add] using (htu.add htv).add he
  have htarget : LocallyIntegrable (fun x => max (u x) (v x)) volume :=
    locallyIntegrable_max_real hu hv
  have hle (n : ℕ) :
      (∫ x : ℂ in L,
        |approximatedMaximum n u v x - max (u x) (v x)| ∂volume) ≤
      (∫ x : ℂ in L,
        |smoothByTestFunction (Ζa n) u x - u x| ∂volume) +
      (∫ x : ℂ in L,
        |smoothByTestFunction (Ζa n) v x - v x| ∂volume) +
      volume.real L * (positiveApproxRadius n * Real.log 2 / 2) := by
    have happrox : LocallyIntegrable (approximatedMaximum n u v) volume :=
      (contDiff_approximatedMaximum n hu hv).continuous.locallyIntegrable
    have hleftInt : IntegrableOn (fun x =>
        |approximatedMaximum n u v x - max (u x) (v x)|) L volume := by
      change Integrable (fun x =>
        |approximatedMaximum n u v x - max (u x) (v x)|) (volume.restrict L)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((happrox.integrableOn_isCompact hL).sub
          (htarget.integrableOn_isCompact hL)).norm
    have huSmooth : LocallyIntegrable
        (smoothByTestFunction (Ζa n) u) volume :=
      (contDiff_smoothByTestFunction (Ζa n) hu).continuous.locallyIntegrable
    have hvSmooth : LocallyIntegrable
        (smoothByTestFunction (Ζa n) v) volume :=
      (contDiff_smoothByTestFunction (Ζa n) hv).continuous.locallyIntegrable
    have huInt : IntegrableOn (fun x =>
        |smoothByTestFunction (Ζa n) u x - u x|) L volume := by
      change Integrable (fun x =>
        |smoothByTestFunction (Ζa n) u x - u x|)
          (volume.restrict L)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((huSmooth.integrableOn_isCompact hL).sub
          (hu.integrableOn_isCompact hL)).norm
    have hvInt : IntegrableOn (fun x =>
        |smoothByTestFunction (Ζa n) v x - v x|) L volume := by
      change Integrable (fun x =>
        |smoothByTestFunction (Ζa n) v x - v x|)
          (volume.restrict L)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        ((hvSmooth.integrableOn_isCompact hL).sub
          (hv.integrableOn_isCompact hL)).norm
    have heInt : IntegrableOn (fun _ : ℂ =>
        positiveApproxRadius n * Real.log 2 / 2) L volume :=
      integrableOn_const hL.measure_ne_top
    have hpoint (x : ℂ) :
        |approximatedMaximum n u v x - max (u x) (v x)| ≤
          |smoothByTestFunction (Ζa n) u x - u x| +
          |smoothByTestFunction (Ζa n) v x - v x| +
          positiveApproxRadius n * Real.log 2 / 2 := by
      change
        |(2 : ℝ)⁻¹ *
            (smoothByTestFunction (Ζa n) u x +
              smoothByTestFunction (Ζa n) v x +
              regularizedAbs (positiveApproxRadius n)
                (smoothByTestFunction (Ζa n) u x -
                  smoothByTestFunction (Ζa n) v x)) -
            max (u x) (v x)| ≤ _
      exact abs_regularizedMax_sub_max_le (positiveApproxRadius_pos n)
        (smoothByTestFunction (Ζa n) u x)
        (smoothByTestFunction (Ζa n) v x) (u x) (v x)
    calc
      _ ≤ ∫ x : ℂ in L,
          (|smoothByTestFunction (Ζa n) u x - u x| +
            |smoothByTestFunction (Ζa n) v x - v x|) +
            positiveApproxRadius n * Real.log 2 / 2 ∂volume := by
        exact MeasureTheory.setIntegral_mono_on hleftInt
          ((huInt.add hvInt).add heInt) hL.measurableSet
          (fun x _hx => hpoint x)
      _ = _ := by
        calc
          (∫ x : ℂ in L,
              (|smoothByTestFunction (Ζa n) u x - u x| +
                |smoothByTestFunction (Ζa n) v x - v x|) +
                positiveApproxRadius n * Real.log 2 / 2 ∂volume) =
              (∫ x : ℂ in L,
                |smoothByTestFunction (Ζa n) u x - u x| +
                |smoothByTestFunction (Ζa n) v x - v x| ∂volume) +
              ∫ _x : ℂ in L,
                positiveApproxRadius n * Real.log 2 / 2 ∂volume := by
            rw [show (fun x : ℂ =>
                (|smoothByTestFunction (Ζa n) u x - u x| +
                  |smoothByTestFunction (Ζa n) v x - v x|) +
                  positiveApproxRadius n * Real.log 2 / 2) =
                (fun x : ℂ =>
                  |smoothByTestFunction (Ζa n) u x - u x| +
                  |smoothByTestFunction (Ζa n) v x - v x|) +
                (fun _x : ℂ => positiveApproxRadius n * Real.log 2 / 2) by
              rfl]
            exact integral_add (huInt.add hvInt) heInt
          _ = ((∫ x : ℂ in L,
                |smoothByTestFunction (Ζa n) u x - u x| ∂volume) +
              ∫ x : ℂ in L,
                |smoothByTestFunction (Ζa n) v x - v x| ∂volume) +
              ∫ _x : ℂ in L,
                positiveApproxRadius n * Real.log 2 / 2 ∂volume := by
            rw [show (fun x : ℂ =>
                |smoothByTestFunction (Ζa n) u x - u x| +
                |smoothByTestFunction (Ζa n) v x - v x|) =
              (fun x : ℂ =>
                |smoothByTestFunction (Ζa n) u x - u x|) +
              (fun x : ℂ =>
                |smoothByTestFunction (Ζa n) v x - v x|) by
              rfl]
            congr 1
            exact integral_add huInt hvInt
          _ = _ := by
            rw [MeasureTheory.setIntegral_const]
            simp only [smul_eq_mul]
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
  · exact fun n => integral_nonneg fun x => abs_nonneg _
  · exact hle

theorem tendsto_setIntegral_abs_approximatedMaximumGap
    {u v : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hv : LocallyIntegrable v volume) {L : Set ℂ} (hL : IsCompact L) :
    Tendsto (fun n => ∫ x : ℂ in L,
        |approximatedMaximumGap n u v x -
          (max (u x) (v x) - u x)| ∂volume)
      atTop (𝓝 0) := by
  have hmax := tendsto_setIntegral_abs_approximatedMaximum hu hv hL
  have huSmooth := tendsto_setIntegral_abs_smoothByPositiveApprox hu hL
  have hupper : Tendsto (fun n =>
      (∫ x : ℂ in L,
        |approximatedMaximum n u v x - max (u x) (v x)| ∂volume) +
      ∫ x : ℂ in L,
        |smoothByTestFunction (Ζa n) u x - u x|
          ∂volume) atTop (𝓝 0) := by
    simpa only [zero_add] using hmax.add huSmooth
  have htarget : LocallyIntegrable
      (fun x => max (u x) (v x) - u x) volume :=
    (locallyIntegrable_max_real hu hv).sub hu
  have hle (n : ℕ) :
      (∫ x : ℂ in L,
        |approximatedMaximumGap n u v x -
          (max (u x) (v x) - u x)| ∂volume) ≤
      (∫ x : ℂ in L,
        |approximatedMaximum n u v x - max (u x) (v x)| ∂volume) +
      ∫ x : ℂ in L,
        |smoothByTestFunction (Ζa n) u x - u x|
          ∂volume := by
    have hgapInt : IntegrableOn (fun x =>
        |approximatedMaximumGap n u v x -
          (max (u x) (v x) - u x)|) L volume := by
      change Integrable (fun x =>
        |approximatedMaximumGap n u v x -
          (max (u x) (v x) - u x)|) (volume.restrict L)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (((contDiff_top_approximatedMaximumGap n hu hv).continuous.locallyIntegrable
          |>.integrableOn_isCompact hL).sub
            (htarget.integrableOn_isCompact hL)).norm
    have hmaxErr : IntegrableOn (fun x =>
        |approximatedMaximum n u v x - max (u x) (v x)|) L volume := by
      change Integrable (fun x =>
        |approximatedMaximum n u v x - max (u x) (v x)|)
          (volume.restrict L)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (((contDiff_top_approximatedMaximum n hu hv).continuous.locallyIntegrable
          |>.integrableOn_isCompact hL).sub
            ((locallyIntegrable_max_real hu hv).integrableOn_isCompact hL)).norm
    have huErr : IntegrableOn (fun x =>
        |smoothByTestFunction (Ζa n) u x - u x|)
        L volume := by
      change Integrable (fun x =>
        |smoothByTestFunction (Ζa n) u x - u x|)
          (volume.restrict L)
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (((contDiff_smoothByTestFunction (Ζa n) hu)
          |>.continuous.locallyIntegrable.integrableOn_isCompact hL).sub
            (hu.integrableOn_isCompact hL)).norm
    rw [← integral_add hmaxErr huErr]
    apply MeasureTheory.setIntegral_mono_on hgapInt (hmaxErr.add huErr)
      hL.measurableSet
    intro x _hx
    unfold approximatedMaximumGap
    calc
      |(approximatedMaximum n u v -
            smoothByTestFunction (Ζa n) u) x -
          (max (u x) (v x) - u x)| =
          |(approximatedMaximum n u v x - max (u x) (v x)) -
            (smoothByTestFunction (Ζa n) u x - u x)| := by
        simp only [Pi.sub_apply]
        congr 1
        ring
      _ ≤ |(approximatedMaximum n u v x - max (u x) (v x)) - 0| +
          |0 - (smoothByTestFunction (Ζa n) u x - u x)| :=
        abs_sub_le _ 0 _
      _ = |approximatedMaximum n u v x - max (u x) (v x)| +
          |smoothByTestFunction (Ζa n) u x - u x| := by
        simp only [sub_zero, zero_sub, abs_neg]
  apply squeeze_zero
  · exact fun n => integral_nonneg fun x => abs_nonneg _
  · exact hle
  · exact hupper

theorem isPositiveDistribution_laplacian_maxLogPotential
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    IsPositiveDistribution
      (distributionLaplacian (maxLogPotentialDistribution μ σ)) := by
  intro φ hφ
  let ψ : TestFunction complexPlane ℝ ⊤ := testFunctionLaplacian φ
  let target : ℂ → ℝ := fun z => max (logPotential μ z) (logPotential σ z)
  let w : ℕ → ℂ → ℝ := fun n =>
    approximatedMaximum n (logPotential μ) (logPotential σ)
  have htarget : LocallyIntegrable target volume :=
    locallyIntegrable_max_logPotential hK hE μ σ
  have hw (n : ℕ) : LocallyIntegrable (w n) volume :=
    (contDiff_approximatedMaximum n
      (locallyIntegrable_logPotential hK μ)
      (locallyIntegrable_logPotential hE σ)).continuous.locallyIntegrable
  have hwnInt (n : ℕ) : Integrable (fun z => w n z * ψ z) volume := by
    simpa only [smul_eq_mul] using
      (hw n).integrable_smul_right_of_hasCompactSupport
        ψ.continuous ψ.hasCompactSupport
  have htargetInt : Integrable (fun z => target z * ψ z) volume := by
    simpa only [smul_eq_mul] using
      htarget.integrable_smul_right_of_hasCompactSupport
        ψ.continuous ψ.hasCompactSupport
  have hL1 : Tendsto (fun n => ∫ z : ℂ in tsupport ψ,
      |w n z - target z| ∂volume) atTop (𝓝 0) := by
    simpa only [w, target] using
      tendsto_setIntegral_abs_approximatedMaximum
        (locallyIntegrable_logPotential hK μ)
        (locallyIntegrable_logPotential hE σ) ψ.hasCompactSupport
  let M : ℝ := ‖(ψ : BoundedContinuousFunction ℂ ℝ)‖
  have hM : 0 ≤ M := norm_nonneg _
  have hweightedUpper : Tendsto (fun n =>
      M * ∫ z : ℂ in tsupport ψ, |w n z - target z| ∂volume)
      atTop (𝓝 0) := by
    have hc : Tendsto (fun _ : ℕ => M) atTop (𝓝 M) := tendsto_const_nhds
    convert hc.mul hL1 using 1 <;> simp
  have hdist (n : ℕ) :
      dist (∫ z : ℂ, w n z * ψ z ∂volume)
          (∫ z : ℂ, target z * ψ z ∂volume) ≤
        M * ∫ z : ℂ in tsupport ψ, |w n z - target z| ∂volume := by
    have hdiffL : IntegrableOn (fun z => |w n z - target z|)
        (tsupport ψ) volume := by
      change Integrable (fun z => |w n z - target z|)
        (volume.restrict (tsupport ψ))
      simpa only [Pi.sub_apply, Real.norm_eq_abs] using
        (((hw n).integrableOn_isCompact ψ.hasCompactSupport).sub
          (htarget.integrableOn_isCompact ψ.hasCompactSupport)).norm
    have hprodL : IntegrableOn (fun z =>
        |w n z * ψ z - target z * ψ z|) (tsupport ψ) volume := by
      exact (((hwnInt n).sub htargetInt).norm).integrableOn
    have hupperL : IntegrableOn (fun z => M * |w n z - target z|)
        (tsupport ψ) volume := hdiffL.const_mul M
    rw [Real.dist_eq, ← integral_sub (hwnInt n) htargetInt]
    calc
      |∫ z : ℂ, w n z * ψ z - target z * ψ z ∂volume| ≤
          ∫ z : ℂ, |w n z * ψ z - target z * ψ z| ∂volume :=
        abs_integral_le_integral_abs
      _ = ∫ z : ℂ in tsupport ψ,
          |w n z * ψ z - target z * ψ z| ∂volume := by
        symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro z hz
        rw [image_eq_zero_of_notMem_tsupport hz]
        simp
      _ ≤ ∫ z : ℂ in tsupport ψ, M * |w n z - target z| ∂volume := by
        apply MeasureTheory.setIntegral_mono_on hprodL hupperL
          ψ.hasCompactSupport.measurableSet
        intro z _hz
        have hψbound : |ψ z| ≤ M := by
          change |((ψ : BoundedContinuousFunction ℂ ℝ) z)| ≤ M
          simpa only [M, Real.norm_eq_abs] using
            BoundedContinuousFunction.norm_coe_le_norm
              (ψ : BoundedContinuousFunction ℂ ℝ) z
        rw [← sub_mul, abs_mul]
        nlinarith [abs_nonneg (w n z - target z)]
      _ = M * ∫ z : ℂ in tsupport ψ, |w n z - target z| ∂volume := by
        rw [integral_const_mul]
  have hweighted : Tendsto
      (fun n => ∫ z : ℂ, w n z * ψ z ∂volume) atTop
      (𝓝 (∫ z : ℂ, target z * ψ z ∂volume)) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    exact squeeze_zero (fun n => dist_nonneg) hdist hweightedUpper
  have hn (n : ℕ) : 0 ≤ ∫ z : ℂ, w n z * ψ z ∂volume := by
    rw [smooth_laplacian_integrationByParts
      (contDiff_approximatedMaximum n
        (locallyIntegrable_logPotential hK μ)
        (locallyIntegrable_logPotential hE σ)) φ]
    exact integral_nonneg fun z => mul_nonneg
      (laplacian_approximatedMaximum_logPotential_nonneg hK hE μ σ n z)
      (hφ z)
  have hlimit : 0 ≤ ∫ z : ℂ, target z * ψ z ∂volume :=
    ge_of_tendsto' hweighted hn
  rw [distributionLaplacian_apply,
    maxLogPotentialDistribution_apply hK hE μ σ]
  simpa only [target, ψ, mul_comm] using hlimit

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology
open scoped Distributions Laplacian ENNReal CompactlySupported

theorem isPositiveDistribution_laplacian_logPotential
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ] :
    IsPositiveDistribution
      (distributionLaplacian (logPotentialDistribution μ)) := by
  intro φ hφ
  rw [distributionLaplacian_logPotentialDistribution_apply hK μ]
  exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
    (integral_nonneg fun a => hφ (a : ℂ))

noncomputable def logPotentialLaplacianMeasure
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ] :
    Measure ℂ :=
  positiveDistributionMeasure
    (distributionLaplacian (logPotentialDistribution μ))
    (isPositiveDistribution_laplacian_logPotential hK μ)

noncomputable def logPotentialSourceLaplacianMeasure
    {K : Set ℂ} (μ : Measure K) : Measure ℂ :=
  Real.toNNReal (2 * Real.pi) • Measure.map ((↑) : K → ℂ) μ

noncomputable def maxLogPotentialLaplacianMeasure
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    Measure ℂ :=
  positiveDistributionMeasure
    (distributionLaplacian (maxLogPotentialDistribution μ σ))
    (isPositiveDistribution_laplacian_maxLogPotential hK hE μ σ)

noncomputable def maxLogPotentialGap
    {K E : Set ℂ} (μ : Measure K) (σ : Measure E) (z : ℂ) : ℝ :=
  max (logPotential μ z) (logPotential σ z) - logPotential μ z

theorem maxLogPotentialGap_nonneg
    {K E : Set ℂ} (μ : Measure K) (σ : Measure E) (z : ℂ) :
    0 ≤ maxLogPotentialGap μ σ z := by
  exact sub_nonneg.mpr (le_max_left _ _)

theorem locallyIntegrable_maxLogPotentialGap
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure σ] :
    LocallyIntegrable (maxLogPotentialGap μ σ) volume := by
  exact (locallyIntegrable_max_logPotential hK hE μ σ).sub
    (locallyIntegrable_logPotential hK μ)

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology
open scoped Distributions Laplacian

noncomputable def testFunctionGradientSq
    (φ : TestFunction complexPlane ℝ ⊤) (z : ℂ) : ℝ :=
  ((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
      TestFunction complexPlane ℝ ⊤) z) ^ 2 +
    ((TestFunction.lineDerivCLM ℝ Complex.I φ :
      TestFunction complexPlane ℝ ⊤) z) ^ 2

theorem testFunctionGradientSq_nonneg
    (φ : TestFunction complexPlane ℝ ⊤) (z : ℂ) :
    0 ≤ testFunctionGradientSq φ z := by
  exact add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem continuous_testFunctionGradientSq
    (φ : TestFunction complexPlane ℝ ⊤) :
    Continuous (testFunctionGradientSq φ) := by
  exact (((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
    TestFunction complexPlane ℝ ⊤).contDiff.continuous.pow 2).add
      ((TestFunction.lineDerivCLM ℝ Complex.I φ :
        TestFunction complexPlane ℝ ⊤).contDiff.continuous.pow 2))

theorem integrable_testFunctionGradientSq
    (φ : TestFunction complexPlane ℝ ⊤) :
    Integrable (testFunctionGradientSq φ) volume := by
  let D1 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) φ
  let DI : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I φ
  have h1 : Integrable (fun z : ℂ => D1 z ^ 2) volume := by
    simpa only [pow_two] using
      integrable_mul_testFunction_of_continuous D1.contDiff.continuous D1
  have hI : Integrable (fun z : ℂ => DI z ^ 2) volume := by
    simpa only [pow_two] using
      integrable_mul_testFunction_of_continuous DI.contDiff.continuous DI
  change Integrable (fun z : ℂ => D1 z ^ 2 + DI z ^ 2) volume
  exact h1.add hI

noncomputable def scaledClosedBallCutoff (R : ℝ) (hR : 0 < R) :
    TestFunction complexPlane ℝ ⊤ :=
  let χ : ContDiffBump (0 : ℂ) :=
    ⟨R, 2 * R, hR, by linarith⟩
  ⟨χ, χ.contDiff, χ.hasCompactSupport, subset_univ _⟩

theorem scaledClosedBallCutoff_eq_one (R : ℝ) (hR : 0 < R)
    {z : ℂ} (hz : z ∈ Metric.closedBall 0 R) :
    scaledClosedBallCutoff R hR z = 1 := by
  exact (⟨R, 2 * R, hR, by linarith⟩ : ContDiffBump (0 : ℂ))
    |>.one_of_mem_closedBall hz

theorem scaledClosedBallCutoff_apply_eq
    (R : ℝ) (hR : 0 < R) (z : ℂ) :
    scaledClosedBallCutoff R hR z =
      closedBallCutoff 1 zero_lt_one (R⁻¹ • z) := by
  unfold scaledClosedBallCutoff closedBallCutoff
  change (someContDiffBumpBase ℂ).toFun ((2 * R) / R)
      (R⁻¹ • (z - 0)) =
    (someContDiffBumpBase ℂ).toFun ((1 + 1) / 1)
      (1⁻¹ • (R⁻¹ • z - 0))
  have hR0 : R ≠ 0 := ne_of_gt hR
  rw [show (2 * R) / R = 2 by field_simp, show (1 + 1 : ℝ) / 1 = 2 by norm_num]
  simp only [sub_zero, inv_one, one_smul]

theorem lineDerivCLM_scaledClosedBallCutoff
    (R : ℝ) (hR : 0 < R) (v z : ℂ) :
    (TestFunction.lineDerivCLM ℝ v (scaledClosedBallCutoff R hR) :
        TestFunction complexPlane ℝ ⊤) z =
      R⁻¹ *
        (TestFunction.lineDerivCLM ℝ v
          (closedBallCutoff 1 zero_lt_one) :
            TestFunction complexPlane ℝ ⊤) (R⁻¹ • z) := by
  have hsDiff : DifferentiableAt ℝ
      (scaledClosedBallCutoff R hR : ℂ → ℝ) z :=
    ((scaledClosedBallCutoff R hR).contDiff.differentiable (by simp)).differentiableAt
  have hbDiff : DifferentiableAt ℝ
      (closedBallCutoff 1 zero_lt_one : ℂ → ℝ) (R⁻¹ • z) :=
    ((closedBallCutoff 1 zero_lt_one).contDiff.differentiable (by simp)).differentiableAt
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp), hsDiff.lineDeriv_eq_fderiv,
    TestFunction.lineDerivCLM_apply_of_le (by simp), hbDiff.lineDeriv_eq_fderiv]
  have hfun : (scaledClosedBallCutoff R hR : ℂ → ℝ) =
      fun x : ℂ => closedBallCutoff 1 zero_lt_one (R⁻¹ • x) := by
    funext x
    exact scaledClosedBallCutoff_apply_eq R hR x
  rw [hfun, fderiv_comp_smul]
  simp only [smul_apply, smul_eq_mul]

theorem testFunctionGradientSq_scaledClosedBallCutoff
    (R : ℝ) (hR : 0 < R) (z : ℂ) :
    testFunctionGradientSq (scaledClosedBallCutoff R hR) z =
      R⁻¹ ^ 2 * testFunctionGradientSq
        (closedBallCutoff 1 zero_lt_one) (R⁻¹ • z) := by
  unfold testFunctionGradientSq
  rw [lineDerivCLM_scaledClosedBallCutoff R hR,
    lineDerivCLM_scaledClosedBallCutoff R hR]
  ring

theorem testFunctionGradientSq_scaledClosedBallCutoff_eq_zero_of_norm_lt
    (R : ℝ) (hR : 0 < R) {z : ℂ} (hz : ‖z‖ < R) :
    testFunctionGradientSq (scaledClosedBallCutoff R hR) z = 0 := by
  have hlocal : (scaledClosedBallCutoff R hR : ℂ → ℝ) =ᶠ[𝓝 z]
      (fun _x : ℂ => (1 : ℝ)) := by
    filter_upwards [Metric.ball_mem_nhds z (sub_pos.mpr hz)] with y hy
    apply scaledClosedBallCutoff_eq_one R hR
    simp only [Metric.mem_closedBall, dist_zero_right]
    have htri := norm_add_le (y - z) z
    have hyz : ‖y - z‖ < R - ‖z‖ := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hyrepr : y - z + z = y := sub_add_cancel y z
    rw [hyrepr] at htri
    linarith
  have hfderiv : fderiv ℝ (scaledClosedBallCutoff R hR : ℂ → ℝ) z = 0 := by
    rw [hlocal.fderiv_eq]
    exact fderiv_const_apply (𝕜 := ℝ) (E := ℂ) (x := z) (1 : ℝ)
  unfold testFunctionGradientSq
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    TestFunction.lineDerivCLM_apply_of_le (by simp)]
  have hdiff : DifferentiableAt ℝ
      (scaledClosedBallCutoff R hR : ℂ → ℝ) z :=
    ((scaledClosedBallCutoff R hR).contDiff.differentiable (by simp)).differentiableAt
  rw [hdiff.lineDeriv_eq_fderiv, hdiff.lineDeriv_eq_fderiv, hfderiv]
  simp

theorem integral_testFunctionGradientSq_scaledClosedBallCutoff
    (R : ℝ) (hR : 0 < R) :
    (∫ z : ℂ, testFunctionGradientSq (scaledClosedBallCutoff R hR) z ∂volume) =
      ∫ z : ℂ, testFunctionGradientSq
        (closedBallCutoff 1 zero_lt_one) z ∂volume := by
  simp_rw [testFunctionGradientSq_scaledClosedBallCutoff R hR]
  rw [integral_const_mul]
  rw [Measure.integral_comp_inv_smul_of_nonneg volume
    (testFunctionGradientSq (closedBallCutoff 1 zero_lt_one)) hR.le]
  rw [Complex.finrank_real_complex]
  have hR0 : R ≠ 0 := ne_of_gt hR
  simp only [smul_eq_mul]
  field_simp

theorem integral_mul_testFunctionLaplacian_eq_neg_gradientPairing
    {q : ℂ → ℝ} (hq : ContDiff ℝ 1 q)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, q z * testFunctionLaplacian φ z ∂volume) =
      -∫ z : ℂ,
        (fderiv ℝ q z 1) *
            ((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
              TestFunction complexPlane ℝ ⊤) z) +
          (fderiv ℝ q z Complex.I) *
            ((TestFunction.lineDerivCLM ℝ Complex.I φ :
              TestFunction complexPlane ℝ ⊤) z) ∂volume := by
  let D1 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) φ
  let D11 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) D1
  let DI : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I φ
  let DII : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I DI
  have hqD11 : Integrable (fun z : ℂ => q z * D11 z) volume :=
    integrable_mul_testFunction_of_continuous hq.continuous D11
  have hqDII : Integrable (fun z : ℂ => q z * DII z) volume :=
    integrable_mul_testFunction_of_continuous hq.continuous DII
  have hD1cont : Continuous (fun z : ℂ => fderiv ℝ q z 1) :=
    (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hDIcont : Continuous (fun z : ℂ => fderiv ℝ q z Complex.I) :=
    (hq.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hgrad1 : Integrable (fun z : ℂ => fderiv ℝ q z 1 * D1 z) volume :=
    integrable_mul_testFunction_of_continuous hD1cont D1
  have hgradI : Integrable
      (fun z : ℂ => fderiv ℝ q z Complex.I * DI z) volume :=
    integrable_mul_testFunction_of_continuous hDIcont DI
  have hIBP1 : (∫ z : ℂ, q z * D11 z ∂volume) =
      -∫ z : ℂ, fderiv ℝ q z 1 * D1 z ∂volume := by
    simpa only [D11] using smooth_integrationByParts_once hq (1 : ℂ) D1
  have hIBPI : (∫ z : ℂ, q z * DII z ∂volume) =
      -∫ z : ℂ, fderiv ℝ q z Complex.I * DI z ∂volume := by
    simpa only [DII] using
      smooth_integrationByParts_once hq Complex.I DI
  calc
    (∫ z : ℂ, q z * testFunctionLaplacian φ z ∂volume) =
        (∫ z : ℂ, q z * D11 z ∂volume) +
          ∫ z : ℂ, q z * DII z ∂volume := by
      rw [← integral_add hqD11 hqDII]
      apply integral_congr_ae
      filter_upwards [] with z
      change q z * (D11 z + DII z) = q z * D11 z + q z * DII z
      ring
    _ = -(∫ z : ℂ, fderiv ℝ q z 1 * D1 z ∂volume) -
          ∫ z : ℂ, fderiv ℝ q z Complex.I * DI z ∂volume := by
      rw [hIBP1, hIBPI]
      ring
    _ = -∫ z : ℂ,
          fderiv ℝ q z 1 * D1 z +
            fderiv ℝ q z Complex.I * DI z ∂volume := by
      rw [integral_add hgrad1 hgradI]
      ring

noncomputable def cutoffSqMul
    (χ : TestFunction complexPlane ℝ ⊤) (q : ℂ → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    TestFunction complexPlane ℝ ⊤ :=
  ⟨fun z => χ z * (χ z * q z),
    χ.contDiff.mul (χ.contDiff.mul hq),
    χ.hasCompactSupport.mul_right,
    subset_univ _⟩

@[simp]
theorem cutoffSqMul_apply
    (χ : TestFunction complexPlane ℝ ⊤) (q : ℂ → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (z : ℂ) :
    cutoffSqMul χ q hq z = χ z ^ 2 * q z := by
  change χ z * (χ z * q z) = χ z ^ 2 * q z
  ring

theorem lineDerivCLM_cutoffSqMul
    (χ : TestFunction complexPlane ℝ ⊤) (q : ℂ → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) (v z : ℂ) :
    (TestFunction.lineDerivCLM ℝ v (cutoffSqMul χ q hq) :
        TestFunction complexPlane ℝ ⊤) z =
      2 * χ z * q z *
          ((TestFunction.lineDerivCLM ℝ v χ :
            TestFunction complexPlane ℝ ⊤) z) +
        χ z ^ 2 * fderiv ℝ q z v := by
  have hχdiff : DifferentiableAt ℝ (χ : ℂ → ℝ) z :=
    (χ.contDiff.differentiable (by simp)).differentiableAt
  have hqdiff : DifferentiableAt ℝ q z :=
    (hq.differentiable (by simp)).differentiableAt
  have hψdiff : DifferentiableAt ℝ
      (cutoffSqMul χ q hq : ℂ → ℝ) z :=
    ((cutoffSqMul χ q hq).contDiff.differentiable (by simp)).differentiableAt
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    hψdiff.lineDeriv_eq_fderiv]
  change fderiv ℝ (fun x : ℂ => χ x * (χ x * q x)) z v = _
  rw [show (fun x : ℂ => χ x * (χ x * q x)) =
      (χ : ℂ → ℝ) * ((χ : ℂ → ℝ) * q) by rfl]
  rw [fderiv_mul hχdiff (hχdiff.mul hqdiff),
    fderiv_mul hχdiff hqdiff]
  rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
    hχdiff.lineDeriv_eq_fderiv]
  simp only [Pi.mul_apply, add_apply, smul_apply, smul_eq_mul]
  ring

theorem integral_mul_laplacian_cutoffSqMul
    (χ : TestFunction complexPlane ℝ ⊤) (q : ℂ → ℝ)
    (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    (∫ z : ℂ, q z *
        testFunctionLaplacian (cutoffSqMul χ q hq) z ∂volume) =
      -∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq q z +
          2 * χ z * q z *
            (fderiv ℝ q z 1 *
                ((TestFunction.lineDerivCLM ℝ (1 : ℂ) χ :
                  TestFunction complexPlane ℝ ⊤) z) +
              fderiv ℝ q z Complex.I *
                ((TestFunction.lineDerivCLM ℝ Complex.I χ :
                  TestFunction complexPlane ℝ ⊤) z)) ∂volume := by
  rw [integral_mul_testFunctionLaplacian_eq_neg_gradientPairing
    (hq.of_le (by exact WithTop.coe_le_coe.mpr le_top))]
  congr 1
  apply integral_congr_ae
  filter_upwards [] with z
  rw [lineDerivCLM_cutoffSqMul, lineDerivCLM_cutoffSqMul]
  unfold coordinateGradientSq
  ring

theorem continuous_coordinateGradientSq_of_contDiff
    {q : ℂ → ℝ} (hq : ContDiff ℝ 1 q) :
    Continuous (coordinateGradientSq q) := by
  exact (((hq.continuous_fderiv one_ne_zero).clm_apply
    continuous_const).pow 2).add
      (((hq.continuous_fderiv one_ne_zero).clm_apply
        continuous_const).pow 2)

theorem hasCompactSupport_testFunctionGradientSq
    (χ : TestFunction complexPlane ℝ ⊤) :
    HasCompactSupport (testFunctionGradientSq χ) := by
  let D1 : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ (1 : ℂ) χ
  let DI : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ Complex.I χ
  have h1 : HasCompactSupport (fun z : ℂ => D1 z ^ 2) := by
    change HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ (D1 : ℂ → ℝ))
    exact D1.hasCompactSupport.comp_left (by norm_num)
  have hI : HasCompactSupport (fun z : ℂ => DI z ^ 2) := by
    change HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ (DI : ℂ → ℝ))
    exact DI.hasCompactSupport.comp_left (by norm_num)
  change HasCompactSupport (fun z : ℂ => D1 z ^ 2 + DI z ^ 2)
  exact h1.add hI

theorem integrable_cutoffSq_coordinateGradientSq
    {q : ℂ → ℝ} (hq : ContDiff ℝ 1 q)
    (χ : TestFunction complexPlane ℝ ⊤) :
    Integrable (fun z : ℂ => χ z ^ 2 * coordinateGradientSq q z) volume := by
  have hcont : Continuous (fun z : ℂ =>
      χ z ^ 2 * coordinateGradientSq q z) :=
    (χ.contDiff.continuous.pow 2).mul
      (continuous_coordinateGradientSq_of_contDiff hq)
  have hcompact : HasCompactSupport (fun z : ℂ =>
      χ z ^ 2 * coordinateGradientSq q z) := by
    have hs : HasCompactSupport (fun z : ℂ =>
        χ z * (χ z * coordinateGradientSq q z)) :=
      χ.hasCompactSupport.mul_right
    convert hs using 1
    funext z
    ring
  exact hcont.integrable_of_hasCompactSupport hcompact

theorem integral_cutoffSq_mul_coordinateGradientSq_le
    (q : ℂ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (χ : TestFunction complexPlane ℝ ⊤)
    (hq0 : ∀ z, 0 ≤ q z)
    (μ ν : Measure ℂ) [IsLocallyFiniteMeasure μ] [IsLocallyFiniteMeasure ν]
    (hΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∫ z : ℂ, q z * testFunctionLaplacian ψ z ∂volume) =
        (∫ z : ℂ, ψ z ∂ν) - ∫ z : ℂ, ψ z ∂μ) :
    (∫ z : ℂ, χ z ^ 2 * coordinateGradientSq q z ∂volume) ≤
      2 * (∫ z : ℂ, cutoffSqMul χ q hq z ∂μ) +
        4 * ∫ z : ℂ, q z ^ 2 * testFunctionGradientSq χ z ∂volume := by
  let A : ℂ → ℝ := fun z => χ z ^ 2 * coordinateGradientSq q z
  let P : ℂ → ℝ := fun z =>
    fderiv ℝ q z 1 *
        ((TestFunction.lineDerivCLM ℝ (1 : ℂ) χ :
          TestFunction complexPlane ℝ ⊤) z) +
      fderiv ℝ q z Complex.I *
        ((TestFunction.lineDerivCLM ℝ Complex.I χ :
          TestFunction complexPlane ℝ ⊤) z)
  let B : ℂ → ℝ := fun z => 2 * χ z * q z * P z
  let D : ℂ → ℝ := fun z => q z ^ 2 * testFunctionGradientSq χ z
  have hq1 : ContDiff ℝ 1 q :=
    hq.of_le (by exact WithTop.coe_le_coe.mpr le_top)
  have hAcont : Continuous A := by
    exact (χ.contDiff.continuous.pow 2).mul
      (continuous_coordinateGradientSq_of_contDiff hq1)
  have hAcompact : HasCompactSupport A := by
    have hs : HasCompactSupport (fun z : ℂ =>
        χ z * (χ z * coordinateGradientSq q z)) :=
      χ.hasCompactSupport.mul_right
    have heq : A = fun z : ℂ =>
        χ z * (χ z * coordinateGradientSq q z) := by
      funext z
      dsimp only [A]
      ring
    rw [heq]
    exact hs
  have hAint : Integrable A volume :=
    hAcont.integrable_of_hasCompactSupport hAcompact
  have hPcont : Continuous P := by
    have hD1 : Continuous (fun z : ℂ => fderiv ℝ q z 1) :=
      (hq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    have hDI : Continuous (fun z : ℂ => fderiv ℝ q z Complex.I) :=
      (hq1.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact (hD1.mul
      (TestFunction.lineDerivCLM ℝ (1 : ℂ) χ).contDiff.continuous).add
        (hDI.mul
          (TestFunction.lineDerivCLM ℝ Complex.I χ).contDiff.continuous)
  have hBcont : Continuous B := by
    exact ((continuous_const.mul χ.contDiff.continuous).mul hq.continuous).mul hPcont
  have hBcompact : HasCompactSupport B := by
    have hs : HasCompactSupport (fun z : ℂ => χ z * (2 * q z * P z)) :=
      χ.hasCompactSupport.mul_right
    have heq : B = fun z : ℂ => χ z * (2 * q z * P z) := by
      funext z
      dsimp only [B]
      ring
    rw [heq]
    exact hs
  have hBint : Integrable B volume :=
    hBcont.integrable_of_hasCompactSupport hBcompact
  have hDcont : Continuous D := by
    exact (hq.continuous.pow 2).mul (continuous_testFunctionGradientSq χ)
  have hDcompact : HasCompactSupport D := by
    exact (hasCompactSupport_testFunctionGradientSq χ).mul_left
  have hDint : Integrable D volume :=
    hDcont.integrable_of_hasCompactSupport hDcompact
  let ψ : TestFunction complexPlane ℝ ⊤ := cutoffSqMul χ q hq
  have hψ0 : ∀ z, 0 ≤ ψ z := by
    intro z
    rw [show ψ z = χ z ^ 2 * q z by
      exact cutoffSqMul_apply χ q hq z]
    exact mul_nonneg (sq_nonneg _) (hq0 z)
  have hνnonneg : 0 ≤ ∫ z : ℂ, ψ z ∂ν := integral_nonneg hψ0
  have hpoisson := hΔ ψ
  have hlower : -(∫ z : ℂ, ψ z ∂μ) ≤
      ∫ z : ℂ, q z * testFunctionLaplacian ψ z ∂volume := by
    rw [hpoisson]
    linarith
  have hgreen := integral_mul_laplacian_cutoffSqMul χ q hq
  change (∫ z : ℂ, q z * testFunctionLaplacian ψ z ∂volume) =
      -∫ z : ℂ, A z + B z ∂volume at hgreen
  rw [integral_add hAint hBint] at hgreen
  rw [hgreen] at hlower
  have hAB : (∫ z : ℂ, A z ∂volume) + ∫ z : ℂ, B z ∂volume ≤
      ∫ z : ℂ, ψ z ∂μ := by
    linarith
  have hpoint (z : ℂ) :
      -B z ≤ (2 : ℝ)⁻¹ * A z + 2 * D z := by
    dsimp only [A, B, D, P, coordinateGradientSq,
      testFunctionGradientSq]
    nlinarith [sq_nonneg
        (χ z * fderiv ℝ q z 1 +
          2 * q z *
            ((TestFunction.lineDerivCLM ℝ (1 : ℂ) χ :
              TestFunction complexPlane ℝ ⊤) z)),
      sq_nonneg
        (χ z * fderiv ℝ q z Complex.I +
          2 * q z *
            ((TestFunction.lineDerivCLM ℝ Complex.I χ :
              TestFunction complexPlane ℝ ⊤) z))]
  have hrightInt : Integrable
      (fun z : ℂ => (2 : ℝ)⁻¹ * A z + 2 * D z) volume :=
    (hAint.const_mul (2 : ℝ)⁻¹).add (hDint.const_mul 2)
  have hboundary : (∫ z : ℂ, -B z ∂volume) ≤
      ∫ z : ℂ, (2 : ℝ)⁻¹ * A z + 2 * D z ∂volume :=
    integral_mono hBint.neg hrightInt hpoint
  rw [integral_neg, integral_add (hAint.const_mul (2 : ℝ)⁻¹)
      (hDint.const_mul 2), integral_const_mul, integral_const_mul] at hboundary
  change (∫ z : ℂ, A z ∂volume) ≤
      2 * (∫ z : ℂ, ψ z ∂μ) + 4 * ∫ z : ℂ, D z ∂volume
  nlinarith

noncomputable def ofRealDensityMeasure (f : ℂ → ℝ) : Measure ℂ :=
  volume.withDensity fun z => ENNReal.ofReal (f z)

theorem isLocallyFiniteMeasure_ofRealDensityMeasure
    {f : ℂ → ℝ} (hf : Continuous f) :
    IsLocallyFiniteMeasure (ofRealDensityMeasure f) := by
  unfold ofRealDensityMeasure
  exact IsLocallyFiniteMeasure.withDensity_ofReal hf

theorem integral_ofRealDensityMeasure
    {f : ℂ → ℝ} (hf : Measurable f) (hf0 : ∀ z, 0 ≤ f z)
    (g : ℂ → ℝ) :
    (∫ z : ℂ, g z ∂(ofRealDensityMeasure f)) =
      ∫ z : ℂ, f z * g z ∂volume := by
  unfold ofRealDensityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [] with z
  simp only [ENNReal.toReal_ofReal (hf0 z), smul_eq_mul]

theorem integral_cutoffSq_approximatedMaximumGap_le
    {u v : ℂ → ℝ}
    (hu : LocallyIntegrable u volume) (hv : LocallyIntegrable v volume)
    (huΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∀ z, 0 ≤ ψ z) →
        0 ≤ ∫ z : ℂ, u z * testFunctionLaplacian ψ z ∂volume)
    (hvΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∀ z, 0 ≤ ψ z) →
        0 ≤ ∫ z : ℂ, v z * testFunctionLaplacian ψ z ∂volume)
    (n : ℕ) (χ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, χ z ^ 2 *
        coordinateGradientSq (approximatedMaximumGap n u v) z ∂volume) ≤
      2 * (∫ z : ℂ,
        cutoffSqMul χ (approximatedMaximumGap n u v)
            (contDiff_top_approximatedMaximumGap n hu hv) z *
          Δ (smoothByTestFunction (Ζa n) u) z
          ∂volume) +
        4 * ∫ z : ℂ,
          approximatedMaximumGap n u v z ^ 2 *
            testFunctionGradientSq χ z ∂volume := by
  let q : ℂ → ℝ := approximatedMaximumGap n u v
  let s : ℂ → ℝ :=
    Δ (smoothByTestFunction (Ζa n) u)
  let t : ℂ → ℝ := Δ (approximatedMaximum n u v)
  have hq : ContDiff ℝ (⊤ : ℕ∞) q :=
    contDiff_top_approximatedMaximumGap n hu hv
  have hscont : Continuous s := by
    exact continuous_laplacian_of_contDiff
      ((contDiff_smoothByTestFunction (Ζa n) hu).of_le
        (by exact WithTop.coe_le_coe.mpr le_top))
  have htcont : Continuous t := by
    exact continuous_laplacian_of_contDiff
      ((contDiff_top_approximatedMaximum n hu hv).of_le
        (by exact WithTop.coe_le_coe.mpr le_top))
  have hs0 : ∀ z, 0 ≤ s z := fun z =>
    laplacian_smoothByTestFunction_nonneg_of_weak hu huΔ
      (Ζa n) (positiveApproxTestFunction_nonneg n) z
  have ht0 : ∀ z, 0 ≤ t z := fun z =>
    laplacian_approximatedMaximum_nonneg_of_weak hu hv huΔ hvΔ n z
  let μs : Measure ℂ := ofRealDensityMeasure s
  let νt : Measure ℂ := ofRealDensityMeasure t
  let _ : IsLocallyFiniteMeasure μs :=
    isLocallyFiniteMeasure_ofRealDensityMeasure hscont
  let _ : IsLocallyFiniteMeasure νt :=
    isLocallyFiniteMeasure_ofRealDensityMeasure htcont
  have hpoisson (ψ : TestFunction complexPlane ℝ ⊤) :
      (∫ z : ℂ, q z * testFunctionLaplacian ψ z ∂volume) =
        (∫ z : ℂ, ψ z ∂νt) - ∫ z : ℂ, ψ z ∂μs := by
    rw [integral_ofRealDensityMeasure htcont.measurable ht0,
      integral_ofRealDensityMeasure hscont.measurable hs0]
    rw [smooth_laplacian_integrationByParts
      (hq.of_le (by exact WithTop.coe_le_coe.mpr le_top)) ψ]
    have htsInt : Integrable (fun z : ℂ => t z * ψ z) volume :=
      integrable_mul_testFunction_of_continuous htcont ψ
    have hssInt : Integrable (fun z : ℂ => s z * ψ z) volume :=
      integrable_mul_testFunction_of_continuous hscont ψ
    rw [← integral_sub htsInt hssInt]
    apply integral_congr_ae
    filter_upwards [] with z
    have hgap := laplacian_approximatedMaximumGap_add_source n hu hv z
    change Δ q z + s z = t z at hgap
    have hsub : Δ q z = t z - s z := by linarith
    rw [hsub]
    ring
  have h := integral_cutoffSq_mul_coordinateGradientSq_le
    q hq χ (fun z => approximatedMaximumGap_nonneg n u v z)
      μs νt hpoisson
  rw [integral_ofRealDensityMeasure hscont.measurable hs0] at h
  simpa only [q, s, mul_comm] using h

theorem tendsto_integral_abs_mul_fderiv_of_tendsto_energy
    (q : ℕ → ℂ → ℝ)
    (hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n))
    (φ : TestFunction complexPlane ℝ ⊤) (v : ℂ)
    (hdir : ∀ n z, (fderiv ℝ (q n) z v) ^ 2 ≤
      coordinateGradientSq (q n) z)
    (henergy : Tendsto (fun n => ∫ z : ℂ,
      φ z ^ 2 * coordinateGradientSq (q n) z ∂volume)
        atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z : ℂ,
      |φ z * fderiv ℝ (q n) z v| ∂volume) atTop (𝓝 0) := by
  let K : Set ℂ := tsupport φ
  have hK : IsCompact K := φ.hasCompactSupport
  let oneK : ℂ → ℝ := K.indicator fun _ => 1
  have honeK : MemLp oneK 2 volume := by
    exact memLp_indicator_const 2 hK.measurableSet 1
      (Or.inr hK.measure_lt_top.ne)
  have hbound (n : ℕ) :
      (∫ z : ℂ, |φ z * fderiv ℝ (q n) z v| ∂volume) ≤
        (∫ z : ℂ, φ z ^ 2 * coordinateGradientSq (q n) z ∂volume) ^
            ((1 : ℝ) / 2) *
          (∫ z : ℂ, ‖oneK z‖ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2) := by
    let f : ℂ → ℝ := fun z => φ z * fderiv ℝ (q n) z v
    have hfcont : Continuous f := by
      exact φ.contDiff.continuous.mul
        (((hq n).of_le (by exact WithTop.coe_le_coe.mpr le_top)
          |>.continuous_fderiv one_ne_zero).clm_apply continuous_const)
    have hfcompact : HasCompactSupport f := φ.hasCompactSupport.mul_right
    have hfsqCompact : HasCompactSupport (fun z => f z ^ 2) := by
      change HasCompactSupport ((fun x : ℝ => x ^ 2) ∘ f)
      exact hfcompact.comp_left (by norm_num)
    have hfsq : Integrable (fun z => f z ^ 2) volume :=
      (hfcont.pow 2).integrable_of_hasCompactSupport hfsqCompact
    have hf : MemLp f 2 volume :=
      (memLp_two_iff_integrable_sq hfcont.aestronglyMeasurable).2 hfsq
    have hf' : MemLp f (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using hf
    have honeK' : MemLp oneK (ENNReal.ofReal (2 : ℝ)) volume := by
      simpa using honeK
    have hholder := integral_mul_norm_le_Lp_mul_Lq
      Real.HolderConjugate.two_two hf' honeK'
    have hleft : (∫ z : ℂ, ‖f z‖ * ‖oneK z‖ ∂volume) =
        ∫ z : ℂ, |φ z * fderiv ℝ (q n) z v| ∂volume := by
      apply integral_congr_ae
      filter_upwards [] with z
      by_cases hz : z ∈ K
      · simp [oneK, hz, f, Real.norm_eq_abs]
      · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [oneK, hz, f, hφz]
    rw [hleft] at hholder
    have hsquare : (∫ z : ℂ, ‖f z‖ ^ (2 : ℝ) ∂volume) ≤
        ∫ z : ℂ, φ z ^ 2 * coordinateGradientSq (q n) z ∂volume := by
      have hrightInt : Integrable
          (fun z : ℂ => φ z ^ 2 * coordinateGradientSq (q n) z) volume := by
        have hgrad : Continuous (coordinateGradientSq (q n)) := by
          exact (((((hq n).of_le (by exact WithTop.coe_le_coe.mpr le_top))
            |>.continuous_fderiv one_ne_zero).clm_apply
              continuous_const).pow 2).add
            (((((hq n).of_le (by exact WithTop.coe_le_coe.mpr le_top))
              |>.continuous_fderiv one_ne_zero).clm_apply
                continuous_const).pow 2)
        have hc : Continuous
            (fun z : ℂ => φ z ^ 2 * coordinateGradientSq (q n) z) :=
          (φ.contDiff.continuous.pow 2).mul hgrad
        have hsquare : HasCompactSupport (fun z : ℂ =>
            φ z ^ 2 * coordinateGradientSq (q n) z) := by
          have hs : HasCompactSupport (fun z : ℂ =>
              φ z * (φ z * coordinateGradientSq (q n) z)) :=
            φ.hasCompactSupport.mul_right
          convert hs using 1 <;> funext z <;> ring
        exact hc.integrable_of_hasCompactSupport hsquare
      apply integral_mono_of_nonneg
      · exact ae_of_all _ fun z => by positivity
      · exact hrightInt
      · filter_upwards [] with z
        rw [Real.rpow_two]
        dsimp only [f]
        rw [Real.norm_eq_abs, sq_abs]
        convert mul_le_mul_of_nonneg_left (hdir n z) (sq_nonneg (φ z)) using 1 <;>
          ring
    exact hholder.trans <| mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (integral_nonneg fun z => by positivity) hsquare
        (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 2))
      (Real.rpow_nonneg
        (integral_nonneg fun z => Real.rpow_nonneg (norm_nonneg (oneK z)) 2) _)
  have hroot : Tendsto (fun n =>
      (∫ z : ℂ, φ z ^ 2 * coordinateGradientSq (q n) z ∂volume) ^
          ((1 : ℝ) / 2) *
        (∫ z : ℂ, ‖oneK z‖ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2))
      atTop (𝓝 0) := by
    have hpow : Tendsto (fun n =>
        (∫ z : ℂ, φ z ^ 2 * coordinateGradientSq (q n) z ∂volume) ^
          ((1 : ℝ) / 2)) atTop (𝓝 0) := by
      have ht := (Real.continuousAt_rpow_const 0 ((1 : ℝ) / 2)
        (Or.inr (by positivity))).tendsto.comp henergy
      change Tendsto (fun n =>
        (∫ z : ℂ, φ z ^ 2 * coordinateGradientSq (q n) z ∂volume) ^
          ((1 : ℝ) / 2)) atTop (𝓝 (0 ^ ((1 : ℝ) / 2))) at ht
      rw [Real.zero_rpow (by positivity)] at ht
      exact ht
    simpa using hpow.mul_const
      ((∫ z : ℂ, ‖oneK z‖ ^ (2 : ℝ) ∂volume) ^ ((1 : ℝ) / 2))
  apply squeeze_zero
  · intro n
    exact integral_nonneg fun z => abs_nonneg _
  · exact hbound
  · exact hroot

theorem tendsto_integral_mul_testFunction_of_tendsto_setIntegral_abs
    (q : ℕ → ℂ → ℝ) (f : ℂ → ℝ)
    (hq : ∀ n, LocallyIntegrable (q n) volume)
    (hf : LocallyIntegrable f volume)
    (φ : TestFunction complexPlane ℝ ⊤)
    (hL1 : Tendsto (fun n => ∫ z : ℂ in tsupport φ,
      |q n z - f z| ∂volume) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ z : ℂ, q n z * φ z ∂volume)
      atTop (𝓝 (∫ z : ℂ, f z * φ z ∂volume)) := by
  let K : Set ℂ := tsupport φ
  let C : ℝ := ‖(φ : BoundedContinuousFunction ℂ ℝ)‖
  have hC : 0 ≤ C := norm_nonneg _
  have hbound (n : ℕ) :
      |∫ z : ℂ, (q n z - f z) * φ z ∂volume| ≤
        C * ∫ z : ℂ in K, |q n z - f z| ∂volume := by
    let d : ℂ → ℝ := fun z => q n z - f z
    let g : ℂ → ℝ := fun z => C * K.indicator (fun w => |d w|) z
    have hd : LocallyIntegrable d volume := (hq n).sub hf
    have habsOn : IntegrableOn (fun z => |d z|) K volume := by
      change Integrable (fun z : ℂ => |d z|)
        (volume.restrict (tsupport φ))
      simpa only [Real.norm_eq_abs] using
        (hd.integrableOn_isCompact φ.hasCompactSupport).norm
    have hg : Integrable g volume := by
      dsimp only [g]
      exact (habsOn.integrable_indicator φ.hasCompactSupport.measurableSet).const_mul C
    have hpoint : ∀ z : ℂ, ‖d z * φ z‖ ≤ g z := by
      intro z
      by_cases hz : z ∈ K
      · have hφ : |φ z| ≤ C := by
          have ht := BoundedContinuousFunction.norm_coe_le_norm
            (φ : BoundedContinuousFunction ℂ ℝ) z
          change |φ z| ≤ C at ht
          exact ht
        dsimp only [g]
        rw [indicator_of_mem hz, Real.norm_eq_abs, abs_mul]
        dsimp only [d]
        simpa [mul_comm] using
          mul_le_mul_of_nonneg_left hφ (abs_nonneg (q n z - f z))
      · have hφz : φ z = 0 := image_eq_zero_of_notMem_tsupport hz
        simp [g, hz, hφz]
    have hnorm := norm_integral_le_of_norm_le hg (ae_of_all _ hpoint)
    rw [Real.norm_eq_abs] at hnorm
    calc
      |∫ z : ℂ, (q n z - f z) * φ z ∂volume| =
          |∫ z : ℂ, d z * φ z ∂volume| := by rfl
      _ ≤ ∫ z : ℂ, g z ∂volume := hnorm
      _ = C * ∫ z : ℂ in K, |q n z - f z| ∂volume := by
        dsimp only [g]
        rw [integral_const_mul, integral_indicator φ.hasCompactSupport.measurableSet]
  have herr : Tendsto (fun n =>
      ∫ z : ℂ, (q n z - f z) * φ z ∂volume) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero
    · intro n
      exact norm_nonneg _
    · intro n
      simpa only [Real.norm_eq_abs] using hbound n
    · simpa [K] using hL1.const_mul C
  rw [← tendsto_sub_nhds_zero_iff]
  convert herr using 1
  funext n
  have hqnInt : Integrable (fun z : ℂ => q n z * φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      (hq n).integrable_smul_left_of_hasCompactSupport
        φ.contDiff.continuous φ.hasCompactSupport
  have hfInt : Integrable (fun z : ℂ => f z * φ z) volume := by
    simpa only [smul_eq_mul, mul_comm] using
      hf.integrable_smul_left_of_hasCompactSupport
        φ.contDiff.continuous φ.hasCompactSupport
  rw [← integral_sub hqnInt hfInt]
  apply integral_congr_ae
  filter_upwards [] with z
  ring

theorem integral_mul_lineDeriv_eq_zero_of_l1_of_energy
    (q : ℕ → ℂ → ℝ) (f : ℂ → ℝ)
    (hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n))
    (hf : LocallyIntegrable f volume)
    (hL1 : ∀ (L : Set ℂ), IsCompact L →
      Tendsto (fun n => ∫ z : ℂ in L, |q n z - f z| ∂volume)
        atTop (𝓝 0))
    (henergy : ∀ χ : TestFunction complexPlane ℝ ⊤,
      Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq (q n) z ∂volume)
          atTop (𝓝 0))
    (v : ℂ)
    (hdir : ∀ n z, (fderiv ℝ (q n) z v) ^ 2 ≤
      coordinateGradientSq (q n) z)
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, f z *
      ((TestFunction.lineDerivCLM ℝ v φ :
        TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0 := by
  let Dφ : TestFunction complexPlane ℝ ⊤ :=
    TestFunction.lineDerivCLM ℝ v φ
  have hqloc (n : ℕ) : LocallyIntegrable (q n) volume :=
    (hq n).continuous.locallyIntegrable
  have hpair :=
    tendsto_integral_mul_testFunction_of_tendsto_setIntegral_abs
      q f hqloc hf Dφ (hL1 (tsupport Dφ) Dφ.hasCompactSupport)
  have habs := tendsto_integral_abs_mul_fderiv_of_tendsto_energy
    q hq φ v hdir (henergy φ)
  have hgrad : Tendsto (fun n => ∫ z : ℂ,
      fderiv ℝ (q n) z v * φ z ∂volume) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    apply squeeze_zero
    · intro n
      exact norm_nonneg _
    · intro n
      calc
        ‖∫ z : ℂ, fderiv ℝ (q n) z v * φ z ∂volume‖ ≤
            ∫ z : ℂ, ‖fderiv ℝ (q n) z v * φ z‖ ∂volume :=
          norm_integral_le_integral_norm _
        _ = ∫ z : ℂ, |φ z * fderiv ℝ (q n) z v| ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with z
          simp only [Real.norm_eq_abs, abs_mul, mul_comm]
    · exact habs
  have hzero : Tendsto (fun n => ∫ z : ℂ, q n z * Dφ z ∂volume)
      atTop (𝓝 0) := by
    have ht := hgrad.neg.congr' (Eventually.of_forall fun n =>
      (smooth_integrationByParts_once
        ((hq n).of_le (by exact WithTop.coe_le_coe.mpr le_top)) v φ).symm)
    simpa only [neg_zero] using ht
  exact tendsto_nhds_unique hpair hzero

theorem integral_mul_lineDeriv_one_eq_zero_of_l1_of_energy
    (q : ℕ → ℂ → ℝ) (f : ℂ → ℝ)
    (hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n))
    (hf : LocallyIntegrable f volume)
    (hL1 : ∀ (L : Set ℂ), IsCompact L →
      Tendsto (fun n => ∫ z : ℂ in L, |q n z - f z| ∂volume)
        atTop (𝓝 0))
    (henergy : ∀ χ : TestFunction complexPlane ℝ ⊤,
      Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq (q n) z ∂volume)
          atTop (𝓝 0))
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, f z *
      ((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
        TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0 := by
  apply integral_mul_lineDeriv_eq_zero_of_l1_of_energy
    q f hq hf hL1 henergy (1 : ℂ)
  intro n z
  unfold coordinateGradientSq
  nlinarith [sq_nonneg (fderiv ℝ (q n) z Complex.I)]

theorem integral_mul_lineDeriv_I_eq_zero_of_l1_of_energy
    (q : ℕ → ℂ → ℝ) (f : ℂ → ℝ)
    (hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n))
    (hf : LocallyIntegrable f volume)
    (hL1 : ∀ (L : Set ℂ), IsCompact L →
      Tendsto (fun n => ∫ z : ℂ in L, |q n z - f z| ∂volume)
        atTop (𝓝 0))
    (henergy : ∀ χ : TestFunction complexPlane ℝ ⊤,
      Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq (q n) z ∂volume)
          atTop (𝓝 0))
    (φ : TestFunction complexPlane ℝ ⊤) :
    (∫ z : ℂ, f z *
      ((TestFunction.lineDerivCLM ℝ Complex.I φ :
        TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0 := by
  apply integral_mul_lineDeriv_eq_zero_of_l1_of_energy
    q f hq hf hL1 henergy Complex.I
  intro n z
  unfold coordinateGradientSq
  nlinarith [sq_nonneg (fderiv ℝ (q n) z 1)]

theorem fderiv_smoothByTestFunction_eq_zero_of_distributional
    {u : ℂ → ℝ} (hu : LocallyIntegrable u volume) (v : ℂ)
    (hdu : ∀ φ : TestFunction complexPlane ℝ ⊤,
      (∫ z : ℂ, u z *
        ((TestFunction.lineDerivCLM ℝ v φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0)
    (ρ : TestFunction complexPlane ℝ ⊤) (x : ℂ) :
    fderiv ℝ (smoothByTestFunction ρ u) x v = 0 := by
  rw [fderiv_smoothByTestFunction_apply ρ hu x v]
  have h := hdu (reverseTranslateTestFunction x ρ)
  have hneg (y : ℂ) :
      ((TestFunction.lineDerivCLM ℝ v
        (reverseTranslateTestFunction x ρ) :
          TestFunction complexPlane ℝ ⊤) y) =
        -((TestFunction.lineDerivCLM ℝ v ρ :
          TestFunction complexPlane ℝ ⊤) (x - y)) := by
    rw [lineDerivCLM_reverseTranslateTestFunction_apply]
    have hd : DifferentiableAt ℝ (ρ : ℂ → ℝ) (x - y) :=
      (ρ.contDiff.differentiable (by simp)).differentiableAt
    rw [TestFunction.lineDerivCLM_apply_of_le (by simp),
      TestFunction.lineDerivCLM_apply_of_le (by simp),
      hd.lineDeriv_eq_fderiv, hd.lineDeriv_eq_fderiv]
    simp
  have heq : (∫ y : ℂ, u y *
        ((TestFunction.lineDerivCLM ℝ v
          (reverseTranslateTestFunction x ρ) :
            TestFunction complexPlane ℝ ⊤) y) ∂volume) =
      -∫ y : ℂ, u y *
        ((TestFunction.lineDerivCLM ℝ v ρ :
          TestFunction complexPlane ℝ ⊤) (x - y)) ∂volume := by
    rw [← integral_neg]
    apply integral_congr_ae
    filter_upwards [] with y
    rw [hneg]
    ring
  rw [heq] at h
  have htarget : (∫ y : ℂ, u y *
      ((TestFunction.lineDerivCLM ℝ v ρ :
        TestFunction complexPlane ℝ ⊤) (x - y)) ∂volume) = 0 := by
    linarith
  exact htarget

theorem smoothByTestFunction_eq_of_distributional_gradient_zero
    {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hdu1 : ∀ φ : TestFunction complexPlane ℝ ⊤,
      (∫ z : ℂ, u z *
        ((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0)
    (hduI : ∀ φ : TestFunction complexPlane ℝ ⊤,
      (∫ z : ℂ, u z *
        ((TestFunction.lineDerivCLM ℝ Complex.I φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0)
    (ρ : TestFunction complexPlane ℝ ⊤) (x y : ℂ) :
    smoothByTestFunction ρ u x = smoothByTestFunction ρ u y := by
  have hline1 (z : ℂ) :
      fderiv ℝ (smoothByTestFunction ρ u) z (1 : ℂ) = 0 :=
    fderiv_smoothByTestFunction_eq_zero_of_distributional
      hu (1 : ℂ) hdu1 ρ z
  have hlineI (z : ℂ) :
      fderiv ℝ (smoothByTestFunction ρ u) z Complex.I = 0 :=
    fderiv_smoothByTestFunction_eq_zero_of_distributional
      hu Complex.I hduI ρ z
  have hfderiv (z : ℂ) : fderiv ℝ (smoothByTestFunction ρ u) z = 0 := by
    apply ContinuousLinearMap.ext
    intro a
    have ha : a = a.re • (1 : ℂ) + a.im • Complex.I := by
      apply Complex.ext <;> simp
    rw [ha, map_add, map_smul, map_smul, hline1 z, hlineI z]
    simp
  exact is_const_of_fderiv_eq_zero
    ((contDiff_smoothByTestFunction ρ hu).differentiable (by simp))
      hfderiv x y

theorem exists_ae_eq_const_of_distributional_gradient_zero
    {u : ℂ → ℝ} (hu : LocallyIntegrable u volume)
    (hdu1 : ∀ φ : TestFunction complexPlane ℝ ⊤,
      (∫ z : ℂ, u z *
        ((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0)
    (hduI : ∀ φ : TestFunction complexPlane ℝ ⊤,
      (∫ z : ℂ, u z *
        ((TestFunction.lineDerivCLM ℝ Complex.I φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0) :
    ∃ c : ℝ, u =ᵐ[volume] fun _ => c := by
  have hconv := ae_tendsto_smoothByPositiveApprox hu
  have hball : volume (Metric.ball (0 : ℂ) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne'
  obtain ⟨x₀, _hx₀ball, hx₀⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hball
      (ae_restrict_of_ae hconv)
  refine ⟨u x₀, ?_⟩
  filter_upwards [hconv] with x hx
  have hconst (n : ℕ) :
      smoothByTestFunction (Ζa n) u x =
        smoothByTestFunction (Ζa n) u x₀ :=
    smoothByTestFunction_eq_of_distributional_gradient_zero
      hu hdu1 hduI (Ζa n) x x₀
  have hx' : Tendsto (fun n =>
      smoothByTestFunction (Ζa n) u x₀)
        atTop (𝓝 (u x)) :=
    hx.congr' (Eventually.of_forall hconst)
  exact tendsto_nhds_unique hx' hx₀

theorem ae_eq_zero_of_ae_eq_const_of_nonneg_of_small_at_infinity
    {f : ℂ → ℝ} (hf0 : ∀ z, 0 ≤ f z)
    (hconst : ∃ c : ℝ, f =ᵐ[volume] fun _ => c)
    (hsmall : ∀ δ : ℝ, 0 < δ → ∃ R : ℝ, 0 < R ∧
      ∀ z : ℂ, R ≤ ‖z‖ → f z ≤ δ) :
    f =ᵐ[volume] 0 := by
  obtain ⟨c, hc⟩ := hconst
  have hunit : volume (Metric.ball (0 : ℂ) 1) ≠ 0 :=
    (Metric.measure_ball_pos volume (0 : ℂ) zero_lt_one).ne'
  obtain ⟨x, _hxball, hcx⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hunit
      (ae_restrict_of_ae hc)
  have hc0 : 0 ≤ c := by
    simpa using (show 0 ≤ f x from hf0 x).trans_eq hcx
  have hcle : c ≤ 0 := by
    by_contra hn
    have hcpos : 0 < c := lt_of_not_ge hn
    obtain ⟨R, hR, hRsmall⟩ := hsmall (c / 2) (by positivity)
    let z₀ : ℂ := ((R + 1 : ℝ) : ℂ)
    let B : Set ℂ := Metric.ball z₀ (1 / 2 : ℝ)
    have hBne : volume B ≠ 0 :=
      (Metric.measure_ball_pos volume z₀ (by norm_num : (0 : ℝ) < 1 / 2)).ne'
    obtain ⟨y, hyB, hcy⟩ :=
      Measure.exists_mem_of_measure_ne_zero_of_ae hBne
        (ae_restrict_of_ae hc)
    have hz₀norm : ‖z₀‖ = R + 1 := by
      dsimp only [z₀]
      rw [Complex.norm_real, Real.norm_of_nonneg]
      linarith
    have hdist : ‖z₀ - y‖ < 1 / 2 := by
      have := hyB
      change dist y z₀ < (1 / 2 : ℝ) at this
      simpa only [dist_eq_norm, norm_sub_rev] using this
    have htri : ‖z₀‖ ≤ ‖z₀ - y‖ + ‖y‖ := by
      have := norm_add_le (z₀ - y) y
      simpa only [sub_add_cancel] using this
    have hyR : R ≤ ‖y‖ := by linarith
    have hfy := hRsmall y hyR
    have hfyc : f y = c := by simpa using hcy
    rw [hfyc] at hfy
    linarith
  have hcEq : c = 0 := le_antisymm hcle hc0
  filter_upwards [hc] with z hz
  simpa only [hcEq, Pi.zero_apply] using hz

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology

end Erdos1040

namespace Erdos1040

open Set MeasureTheory Filter Topology
open scoped Distributions Laplacian

noncomputable def regularizedLogPotential {K : Set ℂ} (μ : Measure K)
    (ε : ℝ) (z : ℂ) : ℝ :=
  ∫ a : K, regularizedLogKernel ε (z - (a : ℂ)) ∂μ

noncomputable def regularizedLogLaplacianDensity
    {K : Set ℂ} (μ : Measure K) (ε : ℝ) (z : ℂ) : ℝ :=
  ∫ a : K, planarLogMollifier ε (z - (a : ℂ)) ∂μ

noncomputable def regularizedLogPotentialDistribution
    {K : Set ℂ} (μ : Measure K) (ε : ℝ) : 𝓓'(complexPlane, ℝ) :=
  TestFunction.integralAgainstBilinCLM
    (ContinuousLinearMap.mul ℝ ℝ) volume
    (regularizedLogPotential μ ε)

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter
open scoped ENNReal

theorem ae_logPotentialE_eq_coe_logPotential_volume
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ] :
    logPotentialE μ =ᵐ[volume]
      (fun z : ℂ => (logPotential μ z : EReal)) := by
  have hlocal (n : ℕ) :
      logPotentialE μ =ᵐ[volume.restrict (Metric.closedBall 0 n)]
        (fun z : ℂ => (logPotential μ z : EReal)) := by
    let L : Set ℂ := Metric.closedBall 0 n
    have hprod := integrable_logKernel_compact_prod hK
      (isCompact_closedBall (0 : ℂ) n) μ
    have hint : ∀ᵐ z : ℂ ∂(volume.restrict L),
        Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ :=
      hprod.prod_right_ae
    have hdiagMeas : MeasurableSet
        {p : ℂ × K | (p.2 : ℂ) ≠ p.1} := by
      have hclosed : IsClosed {p : ℂ × K | (p.2 : ℂ) = p.1} :=
        isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_fst
      have heq : {p : ℂ × K | (p.2 : ℂ) ≠ p.1} =
          {p : ℂ × K | (p.2 : ℂ) = p.1}ᶜ := by
        ext p
        simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]
      rw [heq]
      exact hclosed.isOpen_compl.measurableSet
    have hdiagRight : ∀ᵐ a : K ∂μ,
        ∀ᵐ z : ℂ ∂(volume.restrict L), (a : ℂ) ≠ z := by
      filter_upwards [] with a
      exact ((volume.restrict L).ae_ne (a : ℂ)).mono fun z hz => hz.symm
    have hdiag : ∀ᵐ z : ℂ ∂(volume.restrict L),
        ∀ᵐ a : K ∂μ, (a : ℂ) ≠ z :=
      (Measure.ae_ae_comm hdiagMeas).mpr hdiagRight
    filter_upwards [hint, hdiag] with z hzint hzdiag
    exact logPotentialE_eq_coe_logPotential_of_integrable
      hK μ z hzint hzdiag
  have hglobal (n : ℕ) : ∀ᵐ z : ℂ ∂volume,
      z ∈ Metric.closedBall 0 n →
        logPotentialE μ z = (logPotential μ z : EReal) := by
    exact (ae_restrict_iff' measurableSet_closedBall).mp (hlocal n)
  filter_upwards [ae_all_iff.2 hglobal] with z hz
  obtain ⟨n, hn⟩ : ∃ n : ℕ, z ∈ Metric.closedBall 0 n := by
    have : z ∈ (⋃ n : ℕ, Metric.closedBall 0 n) := by
      rw [Metric.iUnion_closedBall_nat]
      exact Set.mem_univ z
    simpa only [Set.mem_iUnion] using this
  exact hz n hn

theorem ae_logPotential_le_truncatedLogPotential_volume
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (m : ℕ) :
    logPotential μ ≤ᵐ[volume] truncatedLogPotential μ (m : ℝ) := by
  filter_upwards [ae_logPotentialE_eq_coe_logPotential_volume hK μ]
    with z hz
  have hle := logPotentialE_le_truncatedLogPotential μ z m
  rw [hz] at hle
  exact EReal.coe_le_coe_iff.mp hle

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter Function
open scoped ENNReal Convolution Laplacian

theorem tendsto_approximatedMaximumGap_prod_of_contact
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (e : ℝ)
    (hμlower : ∀ z : ℂ, e ≤ logPotential μ z)
    {a : ℂ} (hcontact : logPotentialE σ a ≤ (e : EReal)) :
    Tendsto
      (fun p : ℕ × ℂ =>
        approximatedMaximumGap p.1 (logPotential μ) (logPotential σ) p.2)
      (atTop ×ˢ 𝓝 a) (𝓝 0) := by
  let u : ℂ → ℝ := logPotential μ
  let v : ℂ → ℝ := logPotential σ
  have hu : LocallyIntegrable u volume := locallyIntegrable_logPotential hK μ
  have hv : LocallyIntegrable v volume := locallyIntegrable_logPotential hE σ
  have huLower (n : ℕ) (x : ℂ) :
      e ≤ smoothByTestFunction (Ζa n) u x := by
    rw [← smoothByPositiveApprox_const n e x]
    exact smoothByPositiveApprox_mono n
      continuous_const.locallyIntegrable hu hμlower x
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcontact' : logPotentialE σ a < ((e + ε / 4 : ℝ) : EReal) :=
    hcontact.trans_lt (EReal.coe_lt_coe_iff.mpr (by linarith))
  rw [logPotentialE, iInf_lt_iff] at hcontact'
  obtain ⟨m, hm⟩ := hcontact'
  have hm' : truncatedLogPotential σ (m : ℝ) a < e + ε / 4 :=
    EReal.coe_lt_coe_iff.mp hm
  let t : ℂ → ℝ := truncatedLogPotential σ (m : ℝ)
  have ht : Continuous t := continuous_truncatedLogPotential hE σ (m : ℝ)
  have hvle : v ≤ᵐ[volume] t := by
    simpa only [v, t] using
      ae_logPotential_le_truncatedLogPotential_volume hE σ m
  have hsmooth := tendsto_smoothByPositiveApprox_prod ht a
  have hsmoothEv : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 a,
      dist (smoothByTestFunction (Ζa p.1) t p.2)
        (t a) < ε / 4 :=
    hsmooth.eventually (Metric.ball_mem_nhds _ (by positivity))
  have hreglim : Tendsto (fun p : ℕ × ℂ =>
      positiveApproxRadius p.1 * Real.log 2 / 2)
      (atTop ×ˢ 𝓝 a) (𝓝 0) := by
    have hbase : Tendsto (fun p : ℕ × ℂ => positiveApproxRadius p.1)
        (atTop ×ˢ 𝓝 a) (𝓝 0) :=
      tendsto_positiveApproxRadius.comp tendsto_fst
    convert hbase.mul_const (Real.log 2 / 2) using 1
    · funext p
      ring
    · ring
  have hregEv : ∀ᶠ p : ℕ × ℂ in atTop ×ˢ 𝓝 a,
      dist (positiveApproxRadius p.1 * Real.log 2 / 2) 0 < ε / 2 :=
    hreglim.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hsmoothEv, hregEv] with p hpSmooth hpReg
  let un : ℝ := smoothByTestFunction (Ζa p.1) u p.2
  let vn : ℝ := smoothByTestFunction (Ζa p.1) v p.2
  let sn : ℝ := smoothByTestFunction (Ζa p.1) t p.2
  let r : ℝ := positiveApproxRadius p.1 * Real.log 2 / 2
  have hun : e ≤ un := huLower p.1 p.2
  have hvn : vn ≤ sn :=
    smoothByPositiveApprox_mono_ae p.1 hv ht.locallyIntegrable hvle p.2
  have hsn : sn < t a + ε / 4 := by
    have habs : |sn - t a| < ε / 4 := by
      simpa only [sn, Real.dist_eq] using hpSmooth
    linarith [le_abs_self (sn - t a)]
  have hvudiff : vn - un < ε / 2 := by
    linarith [hm']
  have hmaxdiff : max 0 (vn - un) < ε / 2 := by
    rw [max_lt_iff]
    exact ⟨by positivity, hvudiff⟩
  have hr0 : 0 ≤ r := by
    exact div_nonneg
      (mul_nonneg (positiveApproxRadius_pos p.1).le
        (Real.log_pos one_lt_two).le) (by norm_num)
  have hr : r < ε / 2 := by
    simpa only [r, Real.dist_eq, sub_zero, abs_of_nonneg hr0] using hpReg
  have hq0 := approximatedMaximumGap_nonneg p.1 u v p.2
  have hqUpper : approximatedMaximumGap p.1 u v p.2 ≤
      max 0 (vn - un) + r := by
    have hmax := regularizedMax_le_max_add
      (positiveApproxRadius_pos p.1) un vn
    change approximatedMaximum p.1 u v p.2 - un ≤ max 0 (vn - un) + r
    change (2 : ℝ)⁻¹ *
        (un + vn + regularizedAbs (positiveApproxRadius p.1) (un - vn)) - un ≤ _
    calc
      (2 : ℝ)⁻¹ *
          (un + vn + regularizedAbs (positiveApproxRadius p.1) (un - vn)) - un ≤
          (max un vn + r) - un := sub_le_sub_right hmax un
      _ = max 0 (vn - un) + r := by
        calc
          max un vn + r - un = (max un vn - un) + r := by ring
          _ = max (un - un) (vn - un) + r := by
            rw [max_sub_sub_right]
          _ = max 0 (vn - un) + r := by rw [sub_self]
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hq0]
  exact hqUpper.trans_lt (by linarith)

theorem exists_uniform_bound_approximatedMaximumGap_on_tsupport
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (e : ℝ) (hμlower : ∀ z : ℂ, e ≤ logPotential μ z)
    (χ : TestFunction complexPlane ℝ ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n z, z ∈ tsupport χ →
      approximatedMaximumGap n (logPotential μ) (logPotential σ) z ≤ B := by
  let u : ℂ → ℝ := logPotential μ
  let v : ℂ → ℝ := logPotential σ
  let t : ℂ → ℝ := truncatedLogPotential σ 0
  have hu : LocallyIntegrable u volume := locallyIntegrable_logPotential hK μ
  have hv : LocallyIntegrable v volume := locallyIntegrable_logPotential hE σ
  have ht : Continuous t := continuous_truncatedLogPotential hE σ 0
  obtain ⟨R₀, hχR₀⟩ :=
    χ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
  let R : ℝ := max R₀ 0
  have hχR : tsupport χ ⊆ Metric.closedBall 0 R := by
    exact hχR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  let S : Set ℂ := Metric.closedBall 0 (R + 1)
  have hS : IsCompact S := isCompact_closedBall 0 (R + 1)
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn ht.continuousOn
  let B : ℝ := max 0 (C - e) + Real.log 2 / 2
  refine ⟨B, ?_, ?_⟩
  · dsimp [B]
    positivity
  intro n z hz
  have huLower : e ≤ smoothByTestFunction
      (Ζa n) u z := by
    rw [← smoothByPositiveApprox_const n e z]
    exact smoothByPositiveApprox_mono n
      continuous_const.locallyIntegrable hu hμlower z
  have hvle : v ≤ᵐ[volume] t := by
    simpa [v, t] using
      ae_logPotential_le_truncatedLogPotential_volume hE σ 0
  have hvSmooth : smoothByTestFunction (Ζa n) v z ≤
      smoothByTestFunction (Ζa n) t z :=
    smoothByPositiveApprox_mono_ae n hv ht.locallyIntegrable hvle z
  have htSmooth :
      smoothByTestFunction (Ζa n) t z ≤ C := by
    apply smoothByPositiveApprox_le_of_le_on_ball n ht.locallyIntegrable z C
    intro y hy
    have hzR := hχR hz
    simp only [Metric.mem_closedBall, dist_zero_right] at hzR
    have hyz : ‖y - z‖ < positiveApproxRadius n := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have hyS : y ∈ S := by
      change y ∈ Metric.closedBall 0 (R + 1)
      simp only [Metric.mem_closedBall, dist_zero_right]
      calc
        ‖y‖ = ‖z + (y - z)‖ := by congr 1 <;> module
        _ ≤ ‖z‖ + ‖y - z‖ := norm_add_le _ _
        _ ≤ R + 1 := by
          linarith [hyz, positiveApproxRadius_le_one n]
    exact (le_abs_self (t y)).trans (by
      simpa only [Real.norm_eq_abs] using hC y hyS)
  have hdiff :
      smoothByTestFunction (Ζa n) v z -
          smoothByTestFunction (Ζa n) u z ≤ C - e := by
    linarith
  have hmax : max 0
      (smoothByTestFunction (Ζa n) v z -
        smoothByTestFunction (Ζa n) u z) ≤
      max 0 (C - e) := max_le_max le_rfl hdiff
  have hr : positiveApproxRadius n * Real.log 2 / 2 ≤ Real.log 2 / 2 := by
    have hlog : 0 ≤ Real.log 2 := (Real.log_pos one_lt_two).le
    nlinarith [positiveApproxRadius_le_one n,
      (positiveApproxRadius_pos n).le]
  exact (approximatedMaximumGap_le n u v z).trans (by
    dsimp only [B]
    exact add_le_add hmax hr)

theorem tendsto_smooth_cutoffSqMul_approximatedMaximumGap_of_contact
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (e : ℝ) (hμlower : ∀ z : ℂ, e ≤ logPotential μ z)
    (χ : TestFunction complexPlane ℝ ⊤)
    {a : ℂ} (hcontact : logPotentialE σ a ≤ (e : EReal)) :
    Tendsto (fun n =>
        smoothByTestFunction (Ζa n)
          (cutoffSqMul χ
            (approximatedMaximumGap n (logPotential μ) (logPotential σ))
            (contDiff_top_approximatedMaximumGap n
              (locallyIntegrable_logPotential hK μ)
              (locallyIntegrable_logPotential hE σ)) : ℂ → ℝ) a)
      atTop (𝓝 0) := by
  let u : ℂ → ℝ := logPotential μ
  let v : ℂ → ℝ := logPotential σ
  have hu : LocallyIntegrable u volume := locallyIntegrable_logPotential hK μ
  have hv : LocallyIntegrable v volume := locallyIntegrable_logPotential hE σ
  have hgap := tendsto_approximatedMaximumGap_prod_of_contact
    hK hE μ σ e hμlower hcontact
  have hχ : Tendsto (fun p : ℕ × ℂ => χ p.2 ^ 2)
      (atTop ×ˢ 𝓝 a) (𝓝 (χ a ^ 2)) :=
    (((χ.continuous.tendsto a).comp tendsto_snd).pow 2)
  have hprod : Tendsto (fun p : ℕ × ℂ =>
      (cutoffSqMul χ (approximatedMaximumGap p.1 u v)
        (contDiff_top_approximatedMaximumGap p.1 hu hv) : ℂ → ℝ) p.2)
      (atTop ×ˢ 𝓝 a) (𝓝 0) := by
    simpa only [cutoffSqMul_apply, mul_zero] using hχ.mul hgap
  have hconv := ContDiffBump.convolution_tendsto_right
    (μ := volume)
    (φ := positiveApproxBump)
    (g := fun n : ℕ =>
      (cutoffSqMul χ (approximatedMaximumGap n u v)
        (contDiff_top_approximatedMaximumGap n hu hv) : ℂ → ℝ))
    (k := fun _n : ℕ => a) (x₀ := a) (z₀ := (0 : ℝ))
    tendsto_positiveApproxRadius
    (Eventually.of_forall fun n =>
      (cutoffSqMul χ (approximatedMaximumGap n u v)
        (contDiff_top_approximatedMaximumGap n hu hv)).contDiff.continuous
          |>.aestronglyMeasurable)
    hprod tendsto_const_nhds
  simpa only [positiveApproxBump_rOut, smoothByPositiveApprox_eq, u, v] using hconv

theorem eventually_approximatedMaximumGap_le_at_infinity
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 < R ∧ ∀ᶠ n : ℕ in atTop, ∀ z : ℂ, R ≤ ‖z‖ →
      approximatedMaximumGap n (logPotential μ) (logPotential σ) z ≤ δ := by
  let u : ℂ → ℝ := logPotential μ
  let v : ℂ → ℝ := logPotential σ
  let ε : ℝ := δ / 3
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨R₀, hR₀, hfar⟩ :=
    exists_logPotential_sub_logPotential_lower_at_infinity
      hK hE μ σ hε
  let R : ℝ := R₀ + 1
  have hR : 0 < R := by dsimp [R]; linarith
  have hu : LocallyIntegrable u volume := locallyIntegrable_logPotential hK μ
  have hv : LocallyIntegrable v volume := locallyIntegrable_logPotential hE σ
  have hreg : Tendsto (fun n : ℕ =>
      positiveApproxRadius n * Real.log 2 / 2) atTop (𝓝 0) := by
    convert tendsto_positiveApproxRadius.mul_const (Real.log 2 / 2) using 1
    · funext n
      ring
    · ring
  have hregSmall : ∀ᶠ n : ℕ in atTop,
      positiveApproxRadius n * Real.log 2 / 2 < ε :=
    hreg.eventually (Iio_mem_nhds hε)
  refine ⟨R, hR, ?_⟩
  filter_upwards [hregSmall] with n hn
  intro z hz
  have hlocal : ∀ y ∈ Metric.ball z (positiveApproxRadius n),
      (v - u) y ≤ ε := by
    intro y hy
    have hyz : ‖y - z‖ < positiveApproxRadius n := by
      simpa only [Metric.mem_ball, dist_eq_norm] using hy
    have htri : ‖z‖ ≤ ‖z - y‖ + ‖y‖ := by
      have := norm_add_le (z - y) y
      simpa only [sub_add_cancel] using this
    have hyR₀ : R₀ ≤ ‖y‖ := by
      have hradius := positiveApproxRadius_le_one n
      rw [norm_sub_rev] at hyz
      dsimp only [R] at hz
      linarith
    have := hfar y hyR₀
    change v y - u y ≤ ε
    linarith
  have hdiff :
      smoothByTestFunction (Ζa n) v z -
          smoothByTestFunction (Ζa n) u z ≤ ε := by
    have hs := smoothByPositiveApprox_le_of_le_on_ball n
      (hv.sub hu) z ε hlocal
    rw [smoothByPositiveApprox_sub n hv hu z] at hs
    exact hs
  have hmax : max 0
      (smoothByTestFunction (Ζa n) v z -
        smoothByTestFunction (Ζa n) u z) ≤ ε :=
    max_le hε.le hdiff
  have hgap := approximatedMaximumGap_le n u v z
  dsimp only [ε] at hmax hn ⊢
  linarith

theorem integral_sq_mul_gradient_scaledClosedBallCutoff_le
    (q : ℂ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q)
    (hq0 : ∀ z, 0 ≤ q z)
    {R δ : ℝ} (hR : 0 < R) (hδ : 0 ≤ δ)
    (hfar : ∀ z : ℂ, R ≤ ‖z‖ → q z ≤ δ) :
    (∫ z : ℂ, q z ^ 2 *
        testFunctionGradientSq (scaledClosedBallCutoff R hR) z ∂volume) ≤
      δ ^ 2 * ∫ z : ℂ,
        testFunctionGradientSq (closedBallCutoff 1 zero_lt_one) z ∂volume := by
  let η : TestFunction complexPlane ℝ ⊤ := scaledClosedBallCutoff R hR
  let G : ℂ → ℝ := testFunctionGradientSq η
  have hleftCont : Continuous (fun z : ℂ => q z ^ 2 * G z) :=
    (hq.continuous.pow 2).mul (continuous_testFunctionGradientSq η)
  have hleftCompact : HasCompactSupport (fun z : ℂ => q z ^ 2 * G z) :=
    (hasCompactSupport_testFunctionGradientSq η).mul_left
  have hleftInt : Integrable (fun z : ℂ => q z ^ 2 * G z) volume :=
    hleftCont.integrable_of_hasCompactSupport hleftCompact
  have hrightInt : Integrable (fun z : ℂ => δ ^ 2 * G z) volume :=
    (integrable_testFunctionGradientSq η).const_mul (δ ^ 2)
  have hpoint (z : ℂ) : q z ^ 2 * G z ≤ δ ^ 2 * G z := by
    by_cases hz : R ≤ ‖z‖
    · exact mul_le_mul_of_nonneg_right
        ((sq_le_sq₀ (hq0 z) hδ).mpr (hfar z hz))
        (testFunctionGradientSq_nonneg η z)
    · have hGzero : G z = 0 := by
        exact testFunctionGradientSq_scaledClosedBallCutoff_eq_zero_of_norm_lt
          R hR (lt_of_not_ge hz)
      rw [hGzero, mul_zero, mul_zero]
  change (∫ z : ℂ, q z ^ 2 * G z ∂volume) ≤ _
  calc
    (∫ z : ℂ, q z ^ 2 * G z ∂volume) ≤
        ∫ z : ℂ, δ ^ 2 * G z ∂volume :=
      integral_mono hleftInt hrightInt hpoint
    _ = δ ^ 2 * ∫ z : ℂ, G z ∂volume := by rw [integral_const_mul]
    _ = δ ^ 2 * ∫ z : ℂ,
        testFunctionGradientSq (closedBallCutoff 1 zero_lt_one) z ∂volume := by
      rw [integral_testFunctionGradientSq_scaledClosedBallCutoff R hR]

theorem integral_cutoffSqMul_laplacian_smooth_logPotential_eq
    {K : Set ℂ} (hK : IsCompact K) (μ : Measure K) [IsFiniteMeasure μ]
    (n : ℕ) (χ : TestFunction complexPlane ℝ ⊤)
    (q : ℂ → ℝ) (hq : ContDiff ℝ (⊤ : ℕ∞) q) :
    (∫ z : ℂ, cutoffSqMul χ q hq z *
        Δ (smoothByTestFunction (Ζa n)
          (logPotential μ)) z ∂volume) =
      (2 * Real.pi) * ∫ a : K,
        smoothByTestFunction (Ζa n)
          (cutoffSqMul χ q hq : ℂ → ℝ) (a : ℂ) ∂μ := by
  let ψ : TestFunction complexPlane ℝ ⊤ := cutoffSqMul χ q hq
  let ρ : TestFunction complexPlane ℝ ⊤ := Ζa n
  have hψ : Integrable (ψ : ℂ → ℝ) volume :=
    ψ.contDiff.continuous.integrable_of_hasCompactSupport ψ.hasCompactSupport
  have hψint : Integrable (fun p : ℂ × K => ψ p.1) (volume.prod μ) :=
    hψ.comp_fst μ
  have hρmeas : AEStronglyMeasurable
      (fun p : ℂ × K => ρ (p.1 - (p.2 : ℂ))) (volume.prod μ) := by
    fun_prop
  have hρbound : ∀ᵐ p : ℂ × K ∂(volume.prod μ),
      ‖ρ (p.1 - (p.2 : ℂ))‖ ≤
        ‖(ρ : BoundedContinuousFunction ℂ ℝ)‖ := by
    filter_upwards [] with p
    exact BoundedContinuousFunction.norm_coe_le_norm
      (ρ : BoundedContinuousFunction ℂ ℝ) (p.1 - (p.2 : ℂ))
  have hprod : Integrable (fun p : ℂ × K =>
      ψ p.1 * ρ (p.1 - (p.2 : ℂ))) (volume.prod μ) :=
    hψint.mul_bdd hρmeas hρbound
  have hsymm (z : ℂ) (a : K) :
      ρ (z - (a : ℂ)) = ρ ((a : ℂ) - z) := by
    change (positiveApproxBump n).normed volume (z - (a : ℂ)) =
      (positiveApproxBump n).normed volume ((a : ℂ) - z)
    rw [show z - (a : ℂ) = -((a : ℂ) - z) by module,
      (positiveApproxBump n).normed_neg]
  change (∫ z : ℂ, ψ z *
      Δ (smoothByTestFunction ρ (logPotential μ)) z ∂volume) =
    (2 * Real.pi) * ∫ a : K,
      smoothByTestFunction ρ (ψ : ℂ → ℝ) (a : ℂ) ∂μ
  have hlap (z : ℂ) :
      Δ (smoothByTestFunction ρ (logPotential μ)) z =
        (2 * Real.pi) * ∫ a : K, ρ (z - (a : ℂ)) ∂μ :=
    laplacian_smooth_logPotential_eq hK μ ρ z
  simp_rw [hlap]
  change (∫ z : ℂ, ψ z *
      ((2 * Real.pi) * ∫ a : K, ρ (z - (a : ℂ)) ∂μ) ∂volume) = _
  calc
    (∫ z : ℂ, ψ z *
        ((2 * Real.pi) * ∫ a : K, ρ (z - (a : ℂ)) ∂μ) ∂volume) =
        (2 * Real.pi) * ∫ z : ℂ, ∫ a : K,
          ψ z * ρ (z - (a : ℂ)) ∂μ ∂volume := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with z
      rw [integral_const_mul]
      ring
    _ = (2 * Real.pi) * ∫ a : K, ∫ z : ℂ,
          ψ z * ρ (z - (a : ℂ)) ∂volume ∂μ := by
      rw [integral_integral_swap hprod]
    _ = (2 * Real.pi) * ∫ a : K,
        smoothByTestFunction ρ (ψ : ℂ → ℝ) (a : ℂ) ∂μ := by
      congr 1
      apply integral_congr_ae
      filter_upwards [] with a
      unfold smoothByTestFunction
      rw [MeasureTheory.convolution_def]
      apply integral_congr_ae
      filter_upwards [] with z
      simp only [ContinuousLinearMap.mul_apply']
      rw [hsymm z a]

theorem tendsto_integral_cutoffSqMul_laplacian_smooth_logPotential
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E)
    [IsFiniteMeasure μ] [IsFiniteMeasure σ]
    (e : ℝ) (hμlower : ∀ z : ℂ, e ≤ logPotential μ z)
    (hcontact : ∀ᵐ a : K ∂μ,
      logPotentialE σ (a : ℂ) ≤ (e : EReal))
    (χ : TestFunction complexPlane ℝ ⊤) :
    Tendsto (fun n =>
        ∫ z : ℂ,
          cutoffSqMul χ
              (approximatedMaximumGap n (logPotential μ) (logPotential σ))
              (contDiff_top_approximatedMaximumGap n
                (locallyIntegrable_logPotential hK μ)
                (locallyIntegrable_logPotential hE σ)) z *
            Δ (smoothByTestFunction (Ζa n)
              (logPotential μ)) z ∂volume)
      atTop (𝓝 0) := by
  let u : ℂ → ℝ := logPotential μ
  let v : ℂ → ℝ := logPotential σ
  have hu : LocallyIntegrable u volume := locallyIntegrable_logPotential hK μ
  have hv : LocallyIntegrable v volume := locallyIntegrable_logPotential hE σ
  obtain ⟨B, hB, hqB⟩ :=
    exists_uniform_bound_approximatedMaximumGap_on_tsupport
      hK hE μ σ e hμlower χ
  let bχ : BoundedContinuousFunction ℂ ℝ := χ
  let M : ℝ := ‖bχ‖
  let D : ℝ := M ^ 2 * B
  have hM : 0 ≤ M := norm_nonneg _
  have hD : 0 ≤ D := mul_nonneg (sq_nonneg M) hB
  let q : ℕ → ℂ → ℝ := fun n => approximatedMaximumGap n u v
  let hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n) := fun n =>
    contDiff_top_approximatedMaximumGap n hu hv
  let ψ : ℕ → TestFunction complexPlane ℝ ⊤ := fun n =>
    cutoffSqMul χ (q n) (hq n)
  have hψBound (n : ℕ) (z : ℂ) : |ψ n z| ≤ D := by
    by_cases hz : z ∈ tsupport χ
    · have hχabs : |χ z| ≤ M := by
        rw [← show bχ z = χ z by rfl]
        simpa only [M, Real.norm_eq_abs] using
          BoundedContinuousFunction.norm_coe_le_norm bχ z
      have hχsq : |χ z| ^ 2 ≤ M ^ 2 := by
        exact (sq_le_sq₀ (abs_nonneg _) hM).mpr hχabs
      have hq0 : 0 ≤ q n z := approximatedMaximumGap_nonneg n u v z
      have hqUpper : q n z ≤ B := hqB n z hz
      rw [show ψ n z = χ z ^ 2 * q n z by
        exact cutoffSqMul_apply χ (q n) (hq n) z,
        abs_mul, abs_pow, abs_of_nonneg hq0]
      exact mul_le_mul hχsq hqUpper hq0 (sq_nonneg M)
    · have hχzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
      calc
        |ψ n z| = 0 := by
          rw [show ψ n z = χ z ^ 2 * q n z by
            exact cutoffSqMul_apply χ (q n) (hq n) z]
          simp [hχzero]
        _ ≤ D := hD
  have hinner : Tendsto (fun n => ∫ a : K,
      smoothByTestFunction (Ζa n)
        (ψ n : ℂ → ℝ) (a : ℂ) ∂μ) atTop (𝓝 0) := by
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun a : K =>
        smoothByTestFunction (Ζa n)
          (ψ n : ℂ → ℝ) (a : ℂ)) μ :=
      ((contDiff_smoothByTestFunction (Ζa n)
          (ψ n).contDiff.continuous.locallyIntegrable).continuous.comp
        continuous_subtype_val).aestronglyMeasurable
    have hbound (n : ℕ) : ∀ᵐ a : K ∂μ,
        ‖smoothByTestFunction (Ζa n)
          (ψ n : ℂ → ℝ) (a : ℂ)‖ ≤ D := by
      filter_upwards [] with a
      simpa only [Real.norm_eq_abs] using
        abs_smoothByPositiveApprox_le n
          (ψ n).contDiff.continuous.locallyIntegrable D hD (hψBound n) (a : ℂ)
    have hlim : ∀ᵐ a : K ∂μ, Tendsto (fun n =>
        smoothByTestFunction (Ζa n)
          (ψ n : ℂ → ℝ) (a : ℂ)) atTop (𝓝 0) := by
      filter_upwards [hcontact] with a ha
      simpa only [ψ, q, hq, u, v] using
        tendsto_smooth_cutoffSqMul_approximatedMaximumGap_of_contact
          hK hE μ σ e hμlower χ ha
    have hdc := tendsto_integral_of_dominated_convergence
      (μ := μ) (F := fun n : ℕ => fun a : K =>
        smoothByTestFunction (Ζa n)
          (ψ n : ℂ → ℝ) (a : ℂ))
      (f := fun _a : K => (0 : ℝ)) (fun _a : K => D)
      hmeas (integrable_const D) hbound hlim
    simpa only [integral_zero] using hdc
  have hscaled : Tendsto (fun n => (2 * Real.pi) *
      ∫ a : K, smoothByTestFunction (Ζa n)
        (ψ n : ℂ → ℝ) (a : ℂ) ∂μ) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_const_nhds.mul hinner : Tendsto (fun n =>
        (2 * Real.pi) * ∫ a : K,
          smoothByTestFunction (Ζa n)
            (ψ n : ℂ → ℝ) (a : ℂ) ∂μ) atTop (𝓝 ((2 * Real.pi) * 0)))
  apply hscaled.congr'
  filter_upwards [] with n
  simpa only [ψ, q, hq, u, v] using
    (integral_cutoffSqMul_laplacian_smooth_logPotential_eq
      hK μ n χ (q n) (hq n)).symm

theorem tendsto_localizedEnergy_of_contact
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) (σ : Measure E)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure σ]
    (e : ℝ) (hμlower : ∀ z : ℂ, e ≤ logPotential μ z)
    (hcontact : ∀ᵐ a : K ∂μ,
      logPotentialE σ (a : ℂ) ≤ (e : EReal))
    (χ : TestFunction complexPlane ℝ ⊤) :
    Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq
          (approximatedMaximumGap n
            (logPotential μ) (logPotential σ)) z ∂volume)
      atTop (𝓝 0) := by
  let u : ℂ → ℝ := logPotential μ
  let v : ℂ → ℝ := logPotential σ
  have hu : LocallyIntegrable u volume := locallyIntegrable_logPotential hK μ
  have hv : LocallyIntegrable v volume := locallyIntegrable_logPotential hE σ
  let q : ℕ → ℂ → ℝ := fun n => approximatedMaximumGap n u v
  let hq : ∀ n, ContDiff ℝ (⊤ : ℕ∞) (q n) := fun n =>
    contDiff_top_approximatedMaximumGap n hu hv
  have hq0 (n : ℕ) (z : ℂ) : 0 ≤ q n z :=
    approximatedMaximumGap_nonneg n u v z
  have huΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∀ z, 0 ≤ ψ z) →
        0 ≤ ∫ z : ℂ, u z * testFunctionLaplacian ψ z ∂volume := by
    intro ψ hψ
    rw [show (∫ z : ℂ, u z * testFunctionLaplacian ψ z ∂volume) =
        (2 * Real.pi) * ∫ a : K, ψ (a : ℂ) ∂μ by
      calc
        (∫ z : ℂ, u z * testFunctionLaplacian ψ z ∂volume) =
            ∫ z : ℂ, testFunctionLaplacian ψ z * logPotential μ z ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with z
          dsimp only [u]
          ring
        _ = logPotentialDistribution μ (testFunctionLaplacian ψ) :=
          (logPotentialDistribution_apply hK μ (testFunctionLaplacian ψ)).symm
        _ = distributionLaplacian (logPotentialDistribution μ) ψ :=
          (distributionLaplacian_apply (logPotentialDistribution μ) ψ).symm
        _ = (2 * Real.pi) * ∫ a : K, ψ (a : ℂ) ∂μ :=
          distributionLaplacian_logPotentialDistribution_apply hK μ ψ]
    exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (integral_nonneg fun a => hψ (a : ℂ))
  have hvΔ : ∀ ψ : TestFunction complexPlane ℝ ⊤,
      (∀ z, 0 ≤ ψ z) →
        0 ≤ ∫ z : ℂ, v z * testFunctionLaplacian ψ z ∂volume := by
    intro ψ hψ
    rw [show (∫ z : ℂ, v z * testFunctionLaplacian ψ z ∂volume) =
        (2 * Real.pi) * ∫ a : E, ψ (a : ℂ) ∂σ by
      calc
        (∫ z : ℂ, v z * testFunctionLaplacian ψ z ∂volume) =
            ∫ z : ℂ, testFunctionLaplacian ψ z * logPotential σ z ∂volume := by
          apply integral_congr_ae
          filter_upwards [] with z
          dsimp only [v]
          ring
        _ = logPotentialDistribution σ (testFunctionLaplacian ψ) :=
          (logPotentialDistribution_apply hE σ (testFunctionLaplacian ψ)).symm
        _ = distributionLaplacian (logPotentialDistribution σ) ψ :=
          (distributionLaplacian_apply (logPotentialDistribution σ) ψ).symm
        _ = (2 * Real.pi) * ∫ a : E, ψ (a : ℂ) ∂σ :=
          distributionLaplacian_logPotentialDistribution_apply hE σ ψ]
    exact mul_nonneg (mul_nonneg (by norm_num) Real.pi_pos.le)
      (integral_nonneg fun a => hψ (a : ℂ))
  let bχ : BoundedContinuousFunction ℂ ℝ := χ
  let M : ℝ := ‖bχ‖
  let A : ℝ := M ^ 2
  have hM : 0 ≤ M := norm_nonneg _
  have hA : 0 ≤ A := sq_nonneg M
  let η₁ : TestFunction complexPlane ℝ ⊤ :=
    closedBallCutoff 1 zero_lt_one
  let G : ℝ := ∫ z : ℂ, testFunctionGradientSq η₁ z ∂volume
  have hG : 0 ≤ G := integral_nonneg (testFunctionGradientSq_nonneg η₁)
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [] with n
    exact ha.trans_le (integral_nonneg fun z =>
      mul_nonneg (sq_nonneg _) (coordinateGradientSq_nonneg (q n) z))
  · intro b hb
    have hb2 : 0 < b / 2 := by positivity
    obtain ⟨d, hd, hboundaryChoice⟩ :=
      exists_pos_mul_lt hb2 (A * 4 * G)
    let δ : ℝ := min d 1
    have hδ : 0 < δ := lt_min hd zero_lt_one
    have hδone : δ ≤ 1 := min_le_right _ _
    have hδd : δ ≤ d := min_le_left _ _
    have hδsq : δ ^ 2 ≤ δ := by nlinarith [sq_nonneg δ]
    have hδsqd : δ ^ 2 ≤ d := hδsq.trans hδd
    have hboundarySmall : A * (4 * (δ ^ 2 * G)) < b / 2 := by
      calc
        A * (4 * (δ ^ 2 * G)) = (A * 4 * G) * δ ^ 2 := by ring
        _ ≤ (A * 4 * G) * d :=
          mul_le_mul_of_nonneg_left hδsqd
            (mul_nonneg (mul_nonneg hA (by norm_num)) hG)
        _ < b / 2 := hboundaryChoice
    obtain ⟨s, hs, hsourceChoice⟩ :=
      exists_pos_mul_lt hb2 (2 * A)
    obtain ⟨R₀, hR₀, hfar₀⟩ :=
      eventually_approximatedMaximumGap_le_at_infinity
        hK hE μ σ hδ
    obtain ⟨Rχ₀, hχRχ₀⟩ :=
      χ.hasCompactSupport.isBounded.subset_closedBall (0 : ℂ)
    let Rχ : ℝ := max Rχ₀ 1
    have hRχ : 0 < Rχ := zero_lt_one.trans_le (le_max_right _ _)
    have hχRχ : tsupport χ ⊆ Metric.closedBall 0 Rχ :=
      hχRχ₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
    let R : ℝ := max R₀ Rχ
    have hR : 0 < R := hR₀.trans_le (le_max_left _ _)
    have hχR : tsupport χ ⊆ Metric.closedBall 0 R :=
      hχRχ.trans (Metric.closedBall_subset_closedBall (le_max_right _ _))
    let η : TestFunction complexPlane ℝ ⊤ := scaledClosedBallCutoff R hR
    have hsource : Tendsto (fun n =>
        ∫ z : ℂ,
          cutoffSqMul η (q n) (hq n) z *
            Δ (smoothByTestFunction (Ζa n) u) z
            ∂volume) atTop (𝓝 0) := by
      simpa only [η, q, hq, u, v] using
        tendsto_integral_cutoffSqMul_laplacian_smooth_logPotential
          hK hE μ σ e hμlower hcontact η
    have hsourceSmall : ∀ᶠ n : ℕ in atTop,
        (∫ z : ℂ,
          cutoffSqMul η (q n) (hq n) z *
            Δ (smoothByTestFunction (Ζa n) u) z
            ∂volume) < s :=
      hsource.eventually (Iio_mem_nhds hs)
    filter_upwards [hfar₀, hsourceSmall] with n hnFar hnSource
    have hnFarR : ∀ z : ℂ, R ≤ ‖z‖ → q n z ≤ δ := by
      intro z hz
      exact hnFar z ((le_max_left R₀ Rχ).trans hz)
    have hboundary :
        (∫ z : ℂ, q n z ^ 2 * testFunctionGradientSq η z ∂volume) ≤
          δ ^ 2 * G := by
      simpa only [η, η₁, G] using
        integral_sq_mul_gradient_scaledClosedBallCutoff_le
          (q n) (hq n) (hq0 n) hR hδ.le hnFarR
    have hχabs (z : ℂ) : |χ z| ≤ M := by
      rw [← show bχ z = χ z by rfl]
      simpa only [M, Real.norm_eq_abs] using
        BoundedContinuousFunction.norm_coe_le_norm bχ z
    have hlocalPoint (z : ℂ) :
        χ z ^ 2 * coordinateGradientSq (q n) z ≤
          A * (η z ^ 2 * coordinateGradientSq (q n) z) := by
      by_cases hz : z ∈ tsupport χ
      · have hχsq : χ z ^ 2 ≤ A := by
          dsimp only [A]
          rw [← sq_abs (χ z)]
          exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (hχabs z)
        have hη : η z = 1 := by
          apply scaledClosedBallCutoff_eq_one R hR
          exact hχR hz
        rw [hη, one_pow, one_mul]
        exact mul_le_mul_of_nonneg_right hχsq
          (coordinateGradientSq_nonneg (q n) z)
      · have hχzero : χ z = 0 := image_eq_zero_of_notMem_tsupport hz
        rw [hχzero, zero_pow (by norm_num), zero_mul]
        exact mul_nonneg hA (mul_nonneg (sq_nonneg _)
          (coordinateGradientSq_nonneg (q n) z))
    have henergyχ :
        (∫ z : ℂ, χ z ^ 2 * coordinateGradientSq (q n) z ∂volume) ≤
          A * ∫ z : ℂ, η z ^ 2 * coordinateGradientSq (q n) z ∂volume := by
      have hχInt := integrable_cutoffSq_coordinateGradientSq
        ((hq n).of_le (by exact WithTop.coe_le_coe.mpr le_top)) χ
      have hηInt := integrable_cutoffSq_coordinateGradientSq
        ((hq n).of_le (by exact WithTop.coe_le_coe.mpr le_top)) η
      calc
        (∫ z : ℂ, χ z ^ 2 * coordinateGradientSq (q n) z ∂volume) ≤
            ∫ z : ℂ, A *
              (η z ^ 2 * coordinateGradientSq (q n) z) ∂volume :=
          integral_mono hχInt (hηInt.const_mul A) hlocalPoint
        _ = A * ∫ z : ℂ,
            η z ^ 2 * coordinateGradientSq (q n) z ∂volume := by
          rw [integral_const_mul]
    have hcacc := integral_cutoffSq_approximatedMaximumGap_le
      hu hv huΔ hvΔ n η
    change (∫ z : ℂ, η z ^ 2 * coordinateGradientSq (q n) z ∂volume) ≤
      2 * (∫ z : ℂ, cutoffSqMul η (q n) (hq n) z *
        Δ (smoothByTestFunction (Ζa n) u) z ∂volume) +
      4 * ∫ z : ℂ, q n z ^ 2 * testFunctionGradientSq η z ∂volume at hcacc
    have hsourcePart : (2 * A) *
        (∫ z : ℂ, cutoffSqMul η (q n) (hq n) z *
          Δ (smoothByTestFunction (Ζa n) u) z ∂volume) <
        b / 2 := by
      calc
        (2 * A) * (∫ z : ℂ, cutoffSqMul η (q n) (hq n) z *
            Δ (smoothByTestFunction (Ζa n) u) z ∂volume) ≤
            (2 * A) * s :=
          mul_le_mul_of_nonneg_left hnSource.le (mul_nonneg (by norm_num) hA)
        _ < b / 2 := hsourceChoice
    calc
      (∫ z : ℂ, χ z ^ 2 * coordinateGradientSq (q n) z ∂volume) ≤
          A * ∫ z : ℂ, η z ^ 2 * coordinateGradientSq (q n) z ∂volume :=
        henergyχ
      _ ≤ A * (2 * (∫ z : ℂ, cutoffSqMul η (q n) (hq n) z *
            Δ (smoothByTestFunction (Ζa n) u) z ∂volume) +
          4 * ∫ z : ℂ, q n z ^ 2 * testFunctionGradientSq η z ∂volume) :=
        mul_le_mul_of_nonneg_left hcacc hA
      _ < b := by
        have hbpart : A *
            (4 * ∫ z : ℂ, q n z ^ 2 * testFunctionGradientSq η z ∂volume) ≤
              A * (4 * (δ ^ 2 * G)) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hboundary (by norm_num)) hA
        have : A *
            (2 * (∫ z : ℂ, cutoffSqMul η (q n) (hq n) z *
              Δ (smoothByTestFunction (Ζa n) u) z ∂volume) +
            4 * ∫ z : ℂ, q n z ^ 2 * testFunctionGradientSq η z ∂volume) =
            (2 * A) * (∫ z : ℂ, cutoffSqMul η (q n) (hq n) z *
              Δ (smoothByTestFunction (Ζa n) u) z ∂volume) +
            A * (4 * ∫ z : ℂ,
              q n z ^ 2 * testFunctionGradientSq η z ∂volume) := by ring
        rw [this]
        linarith

end Erdos1040

namespace Erdos1040

open Set Topology MeasureTheory Filter
open scoped ENNReal

def ExtendedLogPotentialDominationPrinciple : Prop :=
  ∀ {K E : Set ℂ} (_hK : IsCompact K) (_hE : IsCompact E)
    (μ : ProbabilityMeasure K) (σ : Measure E),
    IsFiniteMeasure σ → NullSingletonClass μ.toMeasure →
    σ Set.univ ≤ 1 →
    Integrable
      (fun p : K × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (μ.toMeasure.prod μ.toMeasure) →
    Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ.toMeasure) →
    ∀ d : ℝ,
      (σ Set.univ < 1 ∨ d ≤ 0) →
      (∀ᵐ a : K ∂μ.toMeasure,
        logPotentialE σ (a : ℂ) + (d : EReal) ≤
          logPotentialE μ.toMeasure (a : ℂ)) →
      ∀ z : ℂ,
        logPotentialE σ z + (d : EReal) ≤ logPotentialE μ.toMeasure z

def EquilibriumLogPotentialDominationPrinciple : Prop :=
  ∀ {K E : Set ℂ} (_hK : IsCompact K) (_hE : IsCompact E)
    (μ : ProbabilityMeasure K) (σ : Measure E),
    IsProbabilityMeasure σ →
    IsLogEquilibriumMeasure μ → 0 ≤ logEnergy μ →
    Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ.toMeasure) →
    (∀ᵐ a : K ∂μ.toMeasure,
      logPotentialE σ (a : ℂ) ≤ logPotentialE μ.toMeasure (a : ℂ)) →
    ∀ z : ℂ, logPotentialE σ z ≤ logPotentialE μ.toMeasure z

def EquilibriumRegularizedLogPotentialDominationPrinciple : Prop :=
  ∀ {K E : Set ℂ} (_hK : IsCompact K) (_hE : IsCompact E)
    (μ : ProbabilityMeasure K) (σ : Measure E),
    IsProbabilityMeasure σ →
    IsLogEquilibriumMeasure μ → 0 ≤ logEnergy μ →
    Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ.toMeasure) →
    (∀ᵐ a : K ∂μ.toMeasure,
      logPotentialE σ (a : ℂ) ≤ logPotentialE μ.toMeasure (a : ℂ)) →
    ∀ n : ℕ, ∀ z : ℂ,
      regularizedLogPotential σ (((n : ℝ) + 1)⁻¹) z ≤
      regularizedLogPotential μ.toMeasure (((n : ℝ) + 1)⁻¹) z

def EquilibriumLocalizedEnergyVanishingPrinciple : Prop :=
  ∀ {K E : Set ℂ} (_hK : IsCompact K) (_hE : IsCompact E)
    (μ : ProbabilityMeasure K) (σ : Measure E),
    IsProbabilityMeasure σ →
    IsLogEquilibriumMeasure μ → 0 ≤ logEnergy μ →
    Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ.toMeasure) →
    (∀ᵐ a : K ∂μ.toMeasure,
      logPotentialE σ (a : ℂ) ≤ logPotentialE μ.toMeasure (a : ℂ)) →
    ∀ χ : TestFunction complexPlane ℝ ⊤,
      Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq
          (approximatedMaximumGap n
            (logPotential μ.toMeasure) (logPotential σ)) z ∂volume)
        atTop (𝓝 0)

def EquilibriumTruncatedBoundaryPrinciple : Prop :=
  ∀ {K E : Set ℂ} (_hK : IsCompact K) (_hE : IsCompact E)
    (μ : ProbabilityMeasure K) (σ : Measure E),
    IsProbabilityMeasure σ →
    IsLogEquilibriumMeasure μ → 0 ≤ logEnergy μ →
    Integrable
      (fun p : E × K => Real.log ‖(p.1 : ℂ) - (p.2 : ℂ)‖)
      (σ.prod μ.toMeasure) →
    (∀ᵐ a : K ∂μ.toMeasure,
      logPotentialE σ (a : ℂ) ≤ logPotentialE μ.toMeasure (a : ℂ)) →
    ∀ δ : ℝ, 0 < δ → ∃ n : ℕ, ∃ O : Set ℂ,
      IsOpen O ∧ complexMeasureSupport μ.toMeasure ⊆ O ∧
        ∀ z ∈ O, -δ ≤ logPotential μ.toMeasure z -
          truncatedLogPotential σ (n : ℝ) z

@[simp]
theorem logPotentialE_zero {K : Set ℂ} (z : ℂ) :
    logPotentialE (0 : Measure K) z = 0 := by
  simp [logPotentialE, truncatedLogPotential]

theorem logPotentialE_eq_coe_logPotential_of_norm_gt
    {K : Set ℂ} (hK : IsCompact K)
    (μ : Measure K) [IsFiniteMeasure μ]
    (R : ℝ) (hR : ∀ a ∈ K, ‖a‖ ≤ R)
    {z : ℂ} (hz : R < ‖z‖) :
    logPotentialE μ z = (logPotential μ z : EReal) := by
  apply logPotentialE_eq_coe_logPotential_of_integrable hK μ z
    (integrable_logKernel_of_norm_gt hK μ R hR hz)
  apply ae_of_all
  intro a ha
  have hza : ‖z‖ ≤ R := by
    rw [← ha]
    exact hR a a.property
  exact (not_le_of_gt hz) hza

theorem logPotential_eqOn_exterior_of_extended_le
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (R : ℝ) (hRK : ∀ a ∈ K, ‖a‖ ≤ R) (hRE : ∀ a ∈ E, ‖a‖ ≤ R)
    (hle : ∀ z : ℂ, logPotentialE σ z ≤ logPotentialE μ z) :
    Set.EqOn (logPotential σ) (logPotential μ) {z : ℂ | R < ‖z‖} := by
  apply logPotential_eqOn_exterior_of_leOn hK hE μ σ R hRK hRE
  intro z hz
  have hσeq := logPotentialE_eq_coe_logPotential_of_norm_gt hE σ R hRE hz
  have hμeq := logPotentialE_eq_coe_logPotential_of_norm_gt hK μ R hRK hz
  have hzle := hle z
  rw [hσeq, hμeq] at hzle
  exact EReal.coe_le_coe_iff.mp hzle

theorem logEnergy_toReal_le_logPotentialE_of_equilibrium
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (hmax : IsLogEquilibriumMeasure μ) (henergy : 0 ≤ logEnergy μ) :
    ∀ z : ℂ, ((logEnergy μ).toReal : EReal) ≤ logPotentialE μ.toMeasure z := by
  let _ : NullSingletonClass μ.toMeasure :=
    nullSingletonClass_of_nonnegative_logEnergy hK μ henergy
  have hreal := logEnergy_toReal_le_logPotential_of_equilibrium
    hK μ hmax henergy
  have hμne : μ.toMeasure ≠ 0 := by
    intro hzero
    have hzero_univ : μ.toMeasure Set.univ = 0 := by rw [hzero]; rfl
    have hone_univ : μ.toMeasure Set.univ = 1 := measure_univ
    rw [hone_univ] at hzero_univ
    exact one_ne_zero hzero_univ
  intro z
  have hint : Integrable
      (fun a : K => Real.log ‖z - (a : ℂ)‖) μ.toMeasure := by
    by_cases hzS : z ∈ complexMeasureSupport μ.toMeasure
    · rcases hzS with ⟨q, hq, rfl⟩
      apply integrable_logKernel_of_le_logPotentialE hK μ (q : ℂ)
        (logEnergy μ).toReal
      exact logEnergy_toReal_le_logPotentialE_on_measureSupport
        hK μ hmax henergy hq
    · apply integrable_logKernel_of_ne_measureSupport
        hK μ.toMeasure hμne z
      intro a ha hza
      exact hzS ⟨a, ha, hza.symm⟩
  have heq := logPotentialE_eq_coe_logPotential_of_integrable
    hK μ.toMeasure z hint (ae_subtype_coe_ne μ.toMeasure z)
  rw [heq]
  exact EReal.coe_le_coe_iff.mpr (hreal z)

theorem measurable_logPotential {K : Set ℂ}
    (μ : Measure K) [SFinite μ] : Measurable (logPotential μ) := by
  unfold logPotential
  exact ((by fun_prop : StronglyMeasurable
    (Function.uncurry fun z : ℂ => fun a : K =>
      Real.log ‖z - (a : ℂ)‖))).integral_prod_right.measurable

theorem upperSemicontinuous_logPotential_of_le_logPotentialE
    {K : Set ℂ} (hK : IsCompact K) (μ : ProbabilityMeasure K)
    (b : ℝ) (hlower : ∀ z : ℂ,
      (b : EReal) ≤ logPotentialE μ.toMeasure z) :
    UpperSemicontinuous (logPotential μ.toMeasure) := by
  rw [upperSemicontinuous_iff]
  intro z y hzy
  have heq (w : ℂ) : logPotentialE μ.toMeasure w =
      (logPotential μ.toMeasure w : EReal) :=
    logPotentialE_eq_coe_logPotential_of_le hK μ w b (hlower w)
  have hE : ∀ᶠ w : ℂ in 𝓝 z,
      logPotentialE μ.toMeasure w < (y : EReal) :=
    (upperSemicontinuous_logPotentialE hK μ.toMeasure) z (y : EReal) <| by
      change logPotentialE μ.toMeasure z < (y : EReal)
      rw [heq z, EReal.coe_lt_coe_iff]
      exact hzy
  filter_upwards [hE] with w hw
  rw [heq w, EReal.coe_lt_coe_iff] at hw
  exact hw

theorem exists_pos_lt_circle_ae_le
    {f g : ℂ → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hle : f ≤ᵐ[volume] g) (c : ℂ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ r : ℝ, 0 < r ∧ r < ρ ∧
      (fun θ : ℝ => f (circleMap c r θ)) ≤ᵐ[
        volume.restrict (Ioo (-Real.pi) Real.pi)]
          (fun θ : ℝ => g (circleMap c r θ)) := by
  let ν : Measure ℝ := volume.restrict (Ioo (0 : ℝ) ρ)
  have hgood := ae_ae_circleMap_of_ae_le hf hg hle c
  have hsub : Ioo (0 : ℝ) ρ ⊆ Ioi (0 : ℝ) := Ioo_subset_Ioi_self
  have hνle : ν ≤ volume.restrict (Ioi (0 : ℝ)) :=
    Measure.restrict_mono hsub le_rfl
  have hgood' : ∀ᵐ r : ℝ ∂ν,
      (fun θ : ℝ => f (circleMap c r θ)) ≤ᵐ[
        volume.restrict (Ioo (-Real.pi) Real.pi)]
          (fun θ : ℝ => g (circleMap c r θ)) :=
    hgood.filter_mono (ae_mono hνle)
  have hνnonzero : ν ≠ 0 := by
    dsimp only [ν]
    intro hzero
    have hz := Measure.restrict_eq_zero.mp hzero
    rw [Real.volume_Ioo, sub_zero] at hz
    exact (ENNReal.ofReal_ne_zero_iff.mpr hρ) hz
  let _ : NeZero ν := ⟨hνnonzero⟩
  obtain ⟨r, hr⟩ := (hgood'.and (ae_restrict_mem measurableSet_Ioo)).exists
  exact ⟨r, hr.2.1, hr.2.2, hr.1⟩

theorem integrable_negPi_pi_of_circleIntegrable
    {f : ℂ → ℝ} {c : ℂ} {R : ℝ} (hf : CircleIntegrable f c R) :
    Integrable (fun θ : ℝ => f (circleMap c R θ))
      (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
  have hf' : IntervalIntegrable
      (fun θ : ℝ => f (circleMap c R θ)) volume 0 (2 * Real.pi) :=
    (circleIntegrable_def f c R).mp hf
  have hstd : IntervalIntegrable
      (fun θ : ℝ => f (circleMap c R θ)) volume
      0 (0 + 2 * Real.pi) := by
    simpa only [zero_add] using hf'
  have hper : Function.Periodic
      (fun θ : ℝ => f (circleMap c R θ)) (2 * Real.pi) := by
    intro θ
    exact congrArg f (periodic_circleMap c R θ)
  have hshift := hper.intervalIntegrable_iff
    (t₁ := -Real.pi) (t₂ := 0) |>.mpr hstd
  have hend : -Real.pi + 2 * Real.pi = Real.pi := by ring
  rw [hend] at hshift
  have hneg : IntervalIntegrable
      (fun θ : ℝ => f (circleMap c R θ)) volume
      (-Real.pi) Real.pi := by
    simpa only [Function.comp_apply] using hshift
  change IntegrableOn (fun θ : ℝ => f (circleMap c R θ))
    (Ioo (-Real.pi) Real.pi) volume
  rw [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have hpi : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have hioc := hneg.def'
  rw [uIoc_of_le hpi] at hioc
  change Integrable (fun θ : ℝ => f (circleMap c R θ))
    (volume.restrict (Ioc (-Real.pi) Real.pi)) at hioc
  exact hioc

theorem logPotentialE_le_of_ae_logPotential_le
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : ProbabilityMeasure K) (σ : Measure E) [IsFiniteMeasure σ]
    (b : ℝ) (hlower : ∀ z : ℂ,
      (b : EReal) ≤ logPotentialE μ.toMeasure z)
    (hae : logPotential σ ≤ᵐ[volume] logPotential μ.toMeasure) :
    ∀ z : ℂ, logPotentialE σ z ≤ logPotentialE μ.toMeasure z := by
  have hμusc : UpperSemicontinuous (logPotential μ.toMeasure) :=
    upperSemicontinuous_logPotential_of_le_logPotentialE hK μ b hlower
  have hμmeas : Measurable (logPotential μ.toMeasure) :=
    measurable_logPotential μ.toMeasure
  have hσmeas : Measurable (logPotential σ) :=
    measurable_logPotential σ
  intro c
  have hμeq : logPotentialE μ.toMeasure c =
      (logPotential μ.toMeasure c : EReal) :=
    logPotentialE_eq_coe_logPotential_of_le hK μ c b (hlower c)
  rw [hμeq]
  by_contra hnot
  have hlt : (logPotential μ.toMeasure c : EReal) < logPotentialE σ c :=
    lt_of_not_ge hnot
  obtain ⟨y, hcy, hyσ⟩ := EReal.exists_between_coe_real hlt
  have hnear : ∀ᶠ z : ℂ in 𝓝 c,
      logPotential μ.toMeasure z < y := by
    apply hμusc c y
    exact EReal.coe_lt_coe_iff.mp hcy
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.mp hnear
  obtain ⟨r, hr0, hrρ, hrle⟩ :=
    exists_pos_lt_circle_ae_le hσmeas hμmeas hae c hρ
  have hσcircle : Integrable
      (fun θ : ℝ => logPotential σ (circleMap c r θ))
      (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    exact integrable_negPi_pi_of_circleIntegrable
      (circleIntegrable_logPotential_general hE σ c r hr0)
  have hμcircle : Integrable
      (fun θ : ℝ => logPotential μ.toMeasure (circleMap c r θ))
      (volume.restrict (Ioo (-Real.pi) Real.pi)) := by
    exact integrable_negPi_pi_of_circleIntegrable
      (circleIntegrable_logPotential_general hK μ.toMeasure c r hr0)
  have havgle : Real.circleAverage (logPotential σ) c r ≤
      Real.circleAverage (logPotential μ.toMeasure) c r :=
    circleAverage_le_of_ae_negPi_pi c r hσcircle hμcircle hrle
  have hμavg : Real.circleAverage (logPotential μ.toMeasure) c r ≤ y := by
    apply Real.circleAverage_mono_on_of_le_circle
      (circleIntegrable_logPotential_general hK μ.toMeasure c r hr0)
    intro z hz
    apply le_of_lt
    apply hball
    rw [Metric.mem_ball]
    rw [Metric.mem_sphere, abs_of_pos hr0] at hz
    exact hz.trans_lt hrρ
  have hsubmean : logPotentialE σ c ≤
      ((Real.circleAverage (logPotential σ) c r : ℝ) : EReal) := by
    calc
      logPotentialE σ c ≤ regularizedCircleMeanE σ c r :=
        logPotentialE_le_regularizedCircleMeanE hE σ c r hr0
      _ = ((Real.circleAverage (logPotential σ) c r : ℝ) : EReal) :=
        regularizedCircleMeanE_eq_coe_circleAverage hE σ c r hr0
  have hbound : logPotentialE σ c ≤ (y : EReal) :=
    hsubmean.trans (EReal.coe_le_coe_iff.mpr (havgle.trans hμavg))
  exact (not_le_of_gt hyσ) hbound

theorem ae_maxLogPotentialGap_eq_zero_of_tendsto_energy
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : Measure K) [IsProbabilityMeasure μ]
    (σ : Measure E) [IsProbabilityMeasure σ]
    (henergy : ∀ χ : TestFunction complexPlane ℝ ⊤,
      Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq
          (approximatedMaximumGap n (logPotential μ) (logPotential σ)) z
          ∂volume) atTop (𝓝 0)) :
    maxLogPotentialGap μ σ =ᵐ[volume] 0 := by
  let u : ℂ → ℝ := logPotential μ
  let v : ℂ → ℝ := logPotential σ
  let qn : ℕ → ℂ → ℝ := fun n => approximatedMaximumGap n u v
  let q : ℂ → ℝ := maxLogPotentialGap μ σ
  have hu : LocallyIntegrable u volume := locallyIntegrable_logPotential hK μ
  have hv : LocallyIntegrable v volume := locallyIntegrable_logPotential hE σ
  have hq : LocallyIntegrable q volume :=
    locallyIntegrable_maxLogPotentialGap hK hE μ σ
  have hqn (n : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (qn n) :=
    contDiff_top_approximatedMaximumGap n hu hv
  have hL1 : ∀ (L : Set ℂ), IsCompact L →
      Tendsto (fun n => ∫ z : ℂ in L, |qn n z - q z| ∂volume)
        atTop (𝓝 0) := by
    intro L hL
    simpa only [qn, q, u, v, maxLogPotentialGap] using
      tendsto_setIntegral_abs_approximatedMaximumGap hu hv hL
  have henergy' : ∀ χ : TestFunction complexPlane ℝ ⊤,
      Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq (qn n) z ∂volume)
          atTop (𝓝 0) := by
    simpa only [qn, u, v] using henergy
  have hdu1 (φ : TestFunction complexPlane ℝ ⊤) :
      (∫ z : ℂ, q z *
        ((TestFunction.lineDerivCLM ℝ (1 : ℂ) φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0 :=
    integral_mul_lineDeriv_one_eq_zero_of_l1_of_energy
      qn q hqn hq hL1 henergy' φ
  have hduI (φ : TestFunction complexPlane ℝ ⊤) :
      (∫ z : ℂ, q z *
        ((TestFunction.lineDerivCLM ℝ Complex.I φ :
          TestFunction complexPlane ℝ ⊤) z) ∂volume) = 0 :=
    integral_mul_lineDeriv_I_eq_zero_of_l1_of_energy
      qn q hqn hq hL1 henergy' φ
  have hconst : ∃ c : ℝ, q =ᵐ[volume] fun _ => c :=
    exists_ae_eq_const_of_distributional_gradient_zero hq hdu1 hduI
  apply ae_eq_zero_of_ae_eq_const_of_nonneg_of_small_at_infinity
    (fun z => maxLogPotentialGap_nonneg μ σ z) hconst
  intro δ hδ
  obtain ⟨R, hR, hfar⟩ :=
    exists_logPotential_sub_logPotential_lower_at_infinity
      hK hE μ σ hδ
  refine ⟨R, hR, ?_⟩
  intro z hz
  have hdiff : logPotential σ z - logPotential μ z ≤ δ := by
    linarith [hfar z hz]
  unfold maxLogPotentialGap
  by_cases huv : logPotential μ z ≤ logPotential σ z
  · rw [max_eq_right huv]
    exact hdiff
  · rw [max_eq_left (le_of_not_ge huv), sub_self]
    exact hδ.le

theorem equilibriumLogPotentialDomination_of_tendsto_energy
    {K E : Set ℂ} (hK : IsCompact K) (hE : IsCompact E)
    (μ : ProbabilityMeasure K) (σ : Measure E)
    (hσ : IsProbabilityMeasure σ)
    (hmax : IsLogEquilibriumMeasure μ) (hlogEnergy : 0 ≤ logEnergy μ)
    (henergy : ∀ χ : TestFunction complexPlane ℝ ⊤,
      Tendsto (fun n => ∫ z : ℂ,
        χ z ^ 2 * coordinateGradientSq
          (approximatedMaximumGap n
            (logPotential μ.toMeasure) (logPotential σ)) z ∂volume)
        atTop (𝓝 0)) :
    ∀ z : ℂ, logPotentialE σ z ≤ logPotentialE μ.toMeasure z := by
  let _ : IsProbabilityMeasure σ := hσ
  have hgap : maxLogPotentialGap μ.toMeasure σ =ᵐ[volume] 0 :=
    ae_maxLogPotentialGap_eq_zero_of_tendsto_energy
      hK hE μ.toMeasure σ henergy
  have hae : logPotential σ ≤ᵐ[volume] logPotential μ.toMeasure := by
    filter_upwards [hgap] with z hz
    simp only [Pi.zero_apply] at hz
    unfold maxLogPotentialGap at hz
    linarith [le_max_right (logPotential μ.toMeasure z) (logPotential σ z)]
  let e : ℝ := (logEnergy μ).toReal
  have hlower : ∀ z : ℂ,
      (e : EReal) ≤ logPotentialE μ.toMeasure z := by
    simpa only [e] using
      logEnergy_toReal_le_logPotentialE_of_equilibrium
        hK μ hmax hlogEnergy
  exact logPotentialE_le_of_ae_logPotential_le hK hE μ σ e hlower hae

theorem equilibriumLogPotentialDomination_of_localizedEnergyVanishing
    (hvanish : EquilibriumLocalizedEnergyVanishingPrinciple) :
    EquilibriumLogPotentialDominationPrinciple := by
  intro K E hK hE μ σ hσ hmax hlogEnergy hprod hae
  exact equilibriumLogPotentialDomination_of_tendsto_energy
    hK hE μ σ hσ hmax hlogEnergy
      (hvanish hK hE μ σ hσ hmax hlogEnergy hprod hae)

theorem equilibriumLocalizedEnergyVanishing :
    EquilibriumLocalizedEnergyVanishingPrinciple := by
  intro K E hK hE μ σ hσ hmax henergy _hprod hae χ
  let _ : IsProbabilityMeasure σ := hσ
  let e : ℝ := (logEnergy μ).toReal
  have hμlower : ∀ z : ℂ, e ≤ logPotential μ.toMeasure z := by
    simpa only [e] using
      logEnergy_toReal_le_logPotential_of_equilibrium hK μ hmax henergy
  have hμeq :=
    ae_logPotentialE_eq_logEnergy_toReal_of_equilibrium
      hK μ hmax henergy
  have hcontact : ∀ᵐ a : K ∂μ.toMeasure,
      logPotentialE σ (a : ℂ) ≤ (e : EReal) := by
    filter_upwards [hae, hμeq] with a ha hμa
    rw [hμa] at ha
    simpa only [e] using ha
  simpa only [e] using
    tendsto_localizedEnergy_of_contact
      hK hE μ.toMeasure σ e hμlower hcontact χ

theorem equilibriumLogPotentialDomination :
    EquilibriumLogPotentialDominationPrinciple :=
  equilibriumLogPotentialDomination_of_localizedEnergyVanishing
    equilibriumLocalizedEnergyVanishing

theorem candidatePotentialObstructionCore_of_equilibriumLogPotentialDomination
    (hdom : EquilibriumLogPotentialDominationPrinciple)
    {K : Set ℂ} (hK : IsCompact K) (hKne : K.Nonempty)
    (hdiam : 1 ≤ transfiniteDiameter K) :
    CandidatePotentialObstructionCore K := by
  obtain ⟨μ, hmax, henergy, hnull⟩ :=
    exists_nonatomic_logEquilibriumMeasure_nonnegative_energy hK hKne hdiam
  let _ : NullSingletonClass μ.toMeasure := hnull
  let e : ℝ := (logEnergy μ).toReal
  have he : 0 ≤ e := EReal.toReal_nonneg henergy
  have hfrostman : ∀ z : ℂ, (e : EReal) ≤ logPotentialE μ.toMeasure z := by
    simpa only [e] using
      logEnergy_toReal_le_logPotentialE_of_equilibrium hK μ hmax henergy
  have hint (z : ℂ) :
      Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ.toMeasure :=
    integrable_logKernel_of_le_logPotentialE hK μ z e (hfrostman z)
  have hidentify (z : ℂ) :
      logPotentialE μ.toMeasure z = (logPotential μ.toMeasure z : EReal) :=
    logPotentialE_eq_coe_logPotential_of_le hK μ z e (hfrostman z)
  have hnonneg (z : ℂ) : 0 ≤ logPotential μ.toMeasure z := by
    have hz : (e : EReal) ≤ (logPotential μ.toMeasure z : EReal) := by
      rw [← hidentify z]
      exact hfrostman z
    exact he.trans (EReal.coe_le_coe_iff.mp hz)
  obtain ⟨R, hRset⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  have hRK : ∀ a ∈ K, ‖a‖ ≤ R := by
    intro a ha
    simpa only [Metric.mem_closedBall, dist_zero_right] using hRset ha
  have hRK' : ∀ a ∈ K, ‖a‖ ≤ R + 2 := by
    intro a ha
    linarith [hRK a ha]
  have hboundary : CauchyBoundarySingularity μ.toMeasure (R + 2) :=
    cauchyBoundarySingularity_of_compact_probability hK μ.toMeasure
      (R + 2) hRK'
  obtain ⟨z₀, p, w, hz₀, hp, hsingular⟩ := hboundary
  refine ⟨μ.toMeasure, inferInstance,
    (fun a => measure_singleton a), hint, R, hRK,
    (fun z _hz => hnonneg z), z₀, w, ?_⟩
  intro E hE hEsub σ hσ hprod hae
  let _ : IsProbabilityMeasure σ := hσ
  have hRE : ∀ a ∈ E, ‖a‖ ≤ R + 2 := by
    intro a ha
    simpa only [Metric.mem_closedBall, dist_zero_right] using
      (hEsub ha).1.1
  have havoid : Disjoint E (segment ℝ z₀ w) := by
    rw [Set.disjoint_left]
    intro q hqE hqSeg
    exact (hEsub hqE).2 hqSeg
  have hσidentify :=
    ae_logPotentialE_eq_coe_logPotential_of_prod_integrable
      hE μ.toMeasure σ hprod
  have hμnonnegE (a : K) :
      (0 : EReal) ≤ logPotentialE μ.toMeasure (a : ℂ) := by
    exact (EReal.coe_nonneg.mpr he).trans (hfrostman (a : ℂ))
  have hpremise : ∀ᵐ a : K ∂μ.toMeasure,
      logPotentialE σ (a : ℂ) ≤ logPotentialE μ.toMeasure (a : ℂ) := by
    filter_upwards [hσidentify, hae] with a hσa hσzero
    rw [hσa, hσzero]
    simpa only [Pi.zero_apply, EReal.coe_zero] using hμnonnegE a
  have hextended := hdom hK hE μ σ hσ hmax henergy hprod hpremise
  have hpotential : Set.EqOn (logPotential σ) (logPotential μ.toMeasure)
      {z : ℂ | R + 2 < ‖z‖} :=
    logPotential_eqOn_exterior_of_extended_le hK hE μ.toMeasure σ
      (R + 2) hRK' hRE hextended
  have hcauchy : Set.EqOn (cauchyTransform σ) (cauchyTransform μ.toMeasure)
      {z : ℂ | R + 2 < ‖z‖} :=
    cauchyTransform_eqOn_exterior_of_logPotential_eq hK hE μ.toMeasure σ
      (R + 2) hRK' hRE hpotential
  exact (cauchyTransform_segment_obstruction hK hE μ.toMeasure σ
    (R + 2) hRK' hz₀ hp hsingular havoid) hcauchy

theorem secondQuestion_of_equilibriumLogPotentialDomination
    (hdom : EquilibriumLogPotentialDominationPrinciple) : SecondQuestion := by
  apply secondQuestion_of_compact
  intro K hK hKi hdiam
  exact mu_eq_zero_of_smallNonpositivePotentials <|
    smallNonpositivePotentials_of_obstructionCore hK <|
      candidatePotentialObstructionCore_of_equilibriumLogPotentialDomination
        hdom hK hKi.nonempty hdiam

theorem erdos1040_secondQuestion : SecondQuestion :=
  secondQuestion_of_equilibriumLogPotentialDomination
    equilibriumLogPotentialDomination

end Erdos1040

namespace Erdos1040

open Set
open MeasureTheory

def CandidatePotentialTheoryCore (K : Set ℂ) : Prop :=
  ∃ μ : Measure K, IsProbabilityMeasure μ ∧
    (∀ a : K, μ {a} = 0) ∧
    (∀ z : ℂ, Integrable (fun a : K => Real.log ‖z - (a : ℂ)‖) μ) ∧
    ∃ R : ℝ, (∀ a ∈ K, ‖a‖ ≤ R) ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (R + 2), 0 ≤ logPotential μ z) ∧
      ∀ (E : Set ℂ) (_hE : IsCompact E) (σ : Measure E),
        IsProbabilityMeasure σ →
        (fun a : K => logPotential σ (a : ℂ)) =ᵐ[μ] 0 →
        ∀ z : ℂ, logPotential σ z ≤ logPotential μ z

end Erdos1040

namespace Erdos1040

end Erdos1040

namespace OMA.E1040Bridge

open MeasureTheory
open scoped ENNReal

theorem diam_of (F : Set ℂ) (hT : OMA.S_erdos_1040.TransfiniteDiamGeOne F) :
    1 ≤ Erdos1040.transfiniteDiameter F := by
  unfold Erdos1040.transfiniteDiameter
  refine le_iInf fun n => ?_
  unfold Erdos1040.finiteDiameter
  refine ENNReal.le_of_forall_nnreal_lt fun r hr => ?_
  have hr1 : (r : ℝ) < 1 := by exact_mod_cast (ENNReal.coe_lt_one_iff.mp hr)
  obtain ⟨z, hz, hprod⟩ := hT (n + 2) (by omega) r r.2 hr1
  let a : Fin (n + 2) → F := fun i => ⟨z i, hz i⟩
  refine le_trans ?_ (le_iSup _ a)
  set N := (n + 2).choose 2 with hNdef
  have hNR : (N : ℝ) = ((n : ℝ) + 2) * ((n : ℝ) + 1) / 2 := by
    rw [hNdef, Nat.cast_choose_two]
    push_cast
    ring
  have hNpos : 0 < N := by rw [hNdef]; exact Nat.choose_pos (by omega)
  have hexp : (2 : ℝ) / (((n : ℝ) + 2) * ((n : ℝ) + 1)) = ((N : ℝ))⁻¹ := by
    rw [hNR]
    field_simp
  set P : ℝ := ∏ i : Fin (n + 2), ∏ j : Fin (n + 2), if i < j then ‖z i - z j‖ else 1 with hP
  have hPnn : 0 ≤ P := by
    rw [hP]
    refine Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => ?_
    split_ifs <;> positivity
  have hdp : Erdos1040.distanceProduct n a = ENNReal.ofReal P := by
    unfold Erdos1040.distanceProduct
    rw [hP, ENNReal.ofReal_prod_of_nonneg]
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [ENNReal.ofReal_prod_of_nonneg, Finset.prod_filter]
      · refine Finset.prod_congr rfl fun j _ => ?_
        split_ifs <;> simp [a]
      · intro j _
        split_ifs <;> positivity
    · intro i _
      refine Finset.prod_nonneg fun j _ => ?_
      split_ifs <;> positivity
  rw [hdp, hexp]
  have hc0 : (0 : ℝ) ≤ r := r.2
  have hle : ENNReal.ofReal ((r : ℝ) ^ N) ≤ ENNReal.ofReal P := ENNReal.ofReal_le_ofReal hprod
  have hmono := ENNReal.rpow_le_rpow hle (by positivity : (0 : ℝ) ≤ ((N : ℝ))⁻¹)
  refine le_trans (le_of_eq ?_) hmono
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    Real.pow_rpow_inv_natCast hc0 hNpos.ne']
  simp

theorem muZero_of (F : Set ℂ) (h : Erdos1040.mu F = 0) : OMA.S_erdos_1040.MuZero F := by
  intro ε hε
  have hlt : Erdos1040.mu F < ENNReal.ofReal ε := by
    rw [h]; exact ENNReal.ofReal_pos.mpr hε
  unfold Erdos1040.mu at hlt
  obtain ⟨n, hn⟩ := iInf_lt_iff.mp hlt
  obtain ⟨a, ha⟩ := iInf_lt_iff.mp hn
  refine ⟨(Finset.univ : Finset (Fin (n + 1))).val.map (fun i => (a i : ℂ)), ?_, ?_, ?_⟩
  · intro h0
    have := congrArg Multiset.card h0
    simp at this
  · intro w hw
    obtain ⟨i, _, rfl⟩ := Multiset.mem_map.mp hw
    exact (a i).2
  · convert ha using 2
    ext z
    simp only [Set.mem_setOf_eq, Erdos1040.lemniscate, Erdos1040.rootProduct, Multiset.map_map,
      Function.comp_def]
    rw [← Finset.prod_eq_multiset_prod]

end OMA.E1040Bridge

theorem OMA.solution : type_of% @OMA.S_erdos_1040.main := by
  intro F hF hinf hT
  exact OMA.E1040Bridge.muZero_of F
    (Erdos1040.erdos1040_secondQuestion F hF hinf (OMA.E1040Bridge.diam_of F hT))
