import OMAStatements.S_oeis_a332937
import Mathlib

/-
Equidistribution source by Georgios Alexandros Georgantzas, commit 65f57a03.
MIT License

Copyright (c) 2025 Georgios Alexandros Georgantzas

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

-/
noncomputable section

open scoped BigOperators ENNReal NNReal Topology ComplexConjugate
open Filter Set MeasureTheory ProbabilityTheory TopologicalSpace ContinuousMap

namespace NumStability

/-!
# Equidistribution on the additive circle

Finite uniform orbit measures on the unit additive circle, their convergence
to Haar probability for infinite-order rotations, and the resulting frequency
laws for balls and half-open arcs.
-/

instance : Fact (0 < (1 : ℝ)) := ⟨by norm_num⟩

def finUniformProbability (N : ℕ) : ProbabilityMeasure (Fin (N + 1)) :=
  ⟨uniformOn Set.univ, inferInstance⟩

def empiricalProbability (a : AddCircle (1 : ℝ)) (N : ℕ) :
    ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  (finUniformProbability N).map
    (Measurable.aemeasurable (measurable_of_finite fun i : Fin (N + 1) ↦ i.val • a))

def haarProbability : ProbabilityMeasure (AddCircle (1 : ℝ)) :=
  ⟨AddCircle.haarAddCircle, inferInstance⟩

lemma integral_finUniformProbability (N : ℕ) (f : Fin (N + 1) → ℂ) :
    ∫ i, f i ∂(finUniformProbability N : Measure (Fin (N + 1))) =
      ((N + 1 : ℕ) : ℂ)⁻¹ * ∑ i, f i := by
  have hmeasure :
      (finUniformProbability N : Measure (Fin (N + 1))) =
        (((N + 1 : ℕ) : ℝ≥0∞)⁻¹) • Measure.count := by
    ext s hs
    rw [show (finUniformProbability N : Measure (Fin (N + 1))) =
        uniformOn Set.univ by rfl,
      ProbabilityTheory.uniformOn_univ]
    simp [Measure.smul_apply, ENNReal.div_eq_inv_mul]
  rw [hmeasure, integral_smul_measure, integral_count]
  simp only [ENNReal.toReal_inv, ENNReal.toReal_natCast]
  change (((((N + 1 : ℕ) : ℝ))⁻¹ : ℝ) : ℂ) * ∑ a, f a =
    (((N + 1 : ℕ) : ℂ)⁻¹) * ∑ a, f a
  rw [Complex.ofReal_inv]
  have hcast : ((((N + 1 : ℕ) : ℝ) : ℂ)) = ((N + 1 : ℕ) : ℂ) := by
    norm_cast
  rw [hcast]

lemma integral_empiricalProbability (a : AddCircle (1 : ℝ)) (N : ℕ)
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    ∫ x, f x ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ))) =
      ((N + 1 : ℕ) : ℂ)⁻¹ * ∑ i : Fin (N + 1), f (i.val • a) := by
  rw [empiricalProbability, ProbabilityMeasure.toMeasure_map,
    integral_map (Measurable.aemeasurable (measurable_of_finite
      fun i : Fin (N + 1) ↦ i.val • a))]
  · exact integral_finUniformProbability N _
  · exact (map_continuous f).aestronglyMeasurable

lemma fourier_nsmul (h : ℤ) (a : AddCircle (1 : ℝ)) (k : ℕ) :
    fourier h (k • a) = fourier h a ^ k := by
  simp only [fourier_apply, smul_comm h k a, AddCircle.toCircle_nsmul,
    Circle.coe_pow]

lemma fourier_ne_one_of_infinite_addOrder
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0) {h : ℤ} (hh : h ≠ 0) :
    fourier h a ≠ 1 := by
  intro heq
  have hz : h • a = 0 := by
    apply AddCircle.injective_toCircle (by norm_num)
    rw [AddCircle.toCircle_zero]
    apply Circle.coe_eq_one.mp
    simpa [fourier_apply] using heq
  have hdvd : (addOrderOf a : ℤ) ∣ h :=
    addOrderOf_dvd_iff_zsmul_eq_zero.mpr hz
  rw [ha] at hdvd
  exact hh (zero_dvd_iff.mp hdvd)

lemma integral_fourier (h : ℤ) :
    ∫ x : AddCircle (1 : ℝ), fourier h x ∂AddCircle.haarAddCircle =
      if h = 0 then 1 else 0 := by
  split_ifs with hh
  · simp [hh]
  · convert integral_eq_zero_of_add_right_eq_neg
        (μ := AddCircle.haarAddCircle)
        (fourier_add_half_inv_index (T := (1 : ℝ)) hh (by norm_num))

lemma fourier_geom_sum_norm_bounded
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0) {h : ℤ} (hh : h ≠ 0) :
    IsBoundedUnder (· ≤ ·) atTop
      (norm ∘ fun N : ℕ ↦ ∑ k ∈ Finset.range (N + 1), fourier h a ^ k) := by
  let z : ℂ := fourier h a
  have hz : z ≠ 1 := fourier_ne_one_of_infinite_addOrder ha hh
  have hznorm : ‖z‖ = 1 := by
    exact Circle.norm_coe _
  refine Filter.isBoundedUnder_of ⟨2 / ‖z - 1‖, ?_⟩
  intro N
  rw [Function.comp_apply, geom_sum_eq hz, norm_div]
  have hnum : ‖z ^ (N + 1) - 1‖ ≤ 2 := by
    calc
      ‖z ^ (N + 1) - 1‖ ≤ ‖z ^ (N + 1)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by norm_num [norm_pow, hznorm]
  exact div_le_div_of_nonneg_right hnum (norm_nonneg _)

lemma tendsto_fourier_average
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0) (h : ℤ) :
    Tendsto
      (fun N : ℕ ↦
        ((N + 1 : ℕ) : ℂ)⁻¹ *
          ∑ i : Fin (N + 1), fourier h (i.val • a))
      atTop (𝓝 (if h = 0 then 1 else 0)) := by
  by_cases hh : h = 0
  · subst h
    have heq :
        (fun N : ℕ ↦
          ((N + 1 : ℕ) : ℂ)⁻¹ *
            ∑ i : Fin (N + 1), fourier (T := (1 : ℝ)) 0 (i.val • a)) =
          fun _ ↦ (1 : ℂ) := by
      funext N
      have hne : (((N + 1 : ℕ) : ℂ)) ≠ 0 := by
        exact_mod_cast Nat.succ_ne_zero N
      simp only [fourier_zero, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
      exact inv_mul_cancel₀ hne
    rw [heq]
    exact tendsto_const_nhds
  have hzero :
      Tendsto
        (fun N : ℕ ↦
          ((N + 1 : ℕ) : ℂ)⁻¹ *
            ∑ k ∈ Finset.range (N + 1), fourier h a ^ k)
        atTop (𝓝 0) := by
    have hinv : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ))
    have hbounded := fourier_geom_sum_norm_bounded ha hh
    simpa [smul_eq_mul, Pi.mul_def] using
      (NormedField.tendsto_zero_smul_of_tendsto_zero_of_bounded hinv hbounded)
  simp only [hh, if_false]
  simpa only [fourier_nsmul, Fin.sum_univ_eq_sum_range] using hzero

lemma tendsto_integral_empirical_fourier
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0) (h : ℤ) :
    Tendsto
      (fun N : ℕ ↦ ∫ x, fourier (T := (1 : ℝ)) h x
        ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ))))
      atTop
      (𝓝 (∫ x, fourier (T := (1 : ℝ)) h x
        ∂(AddCircle.haarAddCircle (T := (1 : ℝ))))) := by
  simp_rw [integral_empiricalProbability]
  rw [integral_fourier]
  exact tendsto_fourier_average ha h

lemma norm_integral_sub_le_norm
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (f g : C(AddCircle (1 : ℝ), ℂ)) :
    ‖(∫ x, f x ∂μ) - ∫ x, g x ∂μ‖ ≤ ‖f - g‖ := by
  have hfint : Integrable f μ := by
    refine ⟨f.continuous.measurable.aestronglyMeasurable, ?_⟩
    exact HasFiniteIntegral.of_bounded
      (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
  have hgint : Integrable g μ := by
    refine ⟨g.continuous.measurable.aestronglyMeasurable, ?_⟩
    exact HasFiniteIntegral.of_bounded
      (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
  rw [← integral_sub hfint hgint]
  have h := norm_integral_le_of_norm_le_const
    (μ := μ) (f := fun x ↦ f x - g x) (C := ‖f - g‖)
    (Eventually.of_forall fun x ↦ (f - g).norm_coe_le_norm x)
  simpa using h

lemma tendsto_integral_empirical_span_fourier
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0)
    (f : C(AddCircle (1 : ℝ), ℂ))
    (hf : f ∈ Submodule.span ℂ (Set.range (fourier (T := (1 : ℝ))))) :
    Tendsto
      (fun N : ℕ ↦ ∫ x, f x
        ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ))))
      atTop (𝓝 (∫ x, f x ∂AddCircle.haarAddCircle)) := by
  refine Submodule.span_induction (p := fun f _ ↦
    Tendsto
      (fun N : ℕ ↦ ∫ x, f x
        ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ))))
      atTop (𝓝 (∫ x, f x ∂AddCircle.haarAddCircle))) ?_ ?_ ?_ ?_ hf
  · rintro _ ⟨h, rfl⟩
    exact tendsto_integral_empirical_fourier ha h
  · simp
  · intro f g _ _ hf hg
    have hfint (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] :
        Integrable f μ := by
      refine ⟨f.continuous.measurable.aestronglyMeasurable, ?_⟩
      exact HasFiniteIntegral.of_bounded
        (Eventually.of_forall fun x ↦ f.norm_coe_le_norm x)
    have hgint (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] :
        Integrable g μ := by
      refine ⟨g.continuous.measurable.aestronglyMeasurable, ?_⟩
      exact HasFiniteIntegral.of_bounded
        (Eventually.of_forall fun x ↦ g.norm_coe_le_norm x)
    have hseq :
        (fun N : ℕ ↦ ∫ x, (f + g) x
          ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ)))) =
          fun N : ℕ ↦
            (∫ x, f x ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ)))) +
              ∫ x, g x ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ))) := by
      funext N
      exact integral_add
        (hfint (empiricalProbability a N : Measure (AddCircle (1 : ℝ))))
        (hgint (empiricalProbability a N : Measure (AddCircle (1 : ℝ))))
    have hlim :
        (∫ x, (f + g) x ∂(AddCircle.haarAddCircle (T := (1 : ℝ)))) =
          (∫ x, f x ∂(AddCircle.haarAddCircle (T := (1 : ℝ)))) +
            ∫ x, g x ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) :=
      integral_add
        (hfint (AddCircle.haarAddCircle (T := (1 : ℝ))))
        (hgint (AddCircle.haarAddCircle (T := (1 : ℝ))))
    rw [hseq, hlim]
    exact hf.add hg
  · intro c f _ hf
    have hseq :
        (fun N : ℕ ↦ ∫ x, (c • f) x
          ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ)))) =
          fun N : ℕ ↦ c •
            ∫ x, f x ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ))) := by
      funext N
      simpa [smul_eq_mul, Pi.mul_def] using
        (MeasureTheory.integral_const_mul c (fun x ↦ f x))
    have hlim :
        (∫ x, (c • f) x ∂(AddCircle.haarAddCircle (T := (1 : ℝ)))) =
          c • ∫ x, f x ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) :=
      by simpa [smul_eq_mul, Pi.mul_def] using
        (MeasureTheory.integral_const_mul c (fun x ↦ f x))
    rw [hseq, hlim]
    simpa [smul_eq_mul, Pi.mul_def] using (tendsto_const_nhds (x := c)).mul hf

lemma tendsto_integral_empirical_continuous
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0)
    (f : C(AddCircle (1 : ℝ), ℂ)) :
    Tendsto
      (fun N : ℕ ↦ ∫ x, f x
        ∂(empiricalProbability a N : Measure (AddCircle (1 : ℝ))))
      atTop (𝓝 (∫ x, f x ∂AddCircle.haarAddCircle)) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  have hfmem :
      f ∈ (Submodule.span ℂ
        (Set.range (fourier (T := (1 : ℝ))))).topologicalClosure := by
    rw [span_fourier_closure_eq_top]
    exact Submodule.mem_top
  have hfmem' :
      f ∈ closure (↑(Submodule.span ℂ
        (Set.range (fourier (T := (1 : ℝ))))) : Set C(AddCircle (1 : ℝ), ℂ)) := by
    rw [← Submodule.topologicalClosure_coe]
    exact hfmem
  have hfmetric := Metric.mem_closure_iff.mp hfmem'
  obtain ⟨g, hgspan, hfg⟩ := hfmetric (ε / 4) (by positivity)
  have hg := tendsto_integral_empirical_span_fourier ha g hgspan
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.1 hg) (ε / 4) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  have hleft :
      dist
          (∫ x, f x ∂(empiricalProbability a n : Measure (AddCircle (1 : ℝ))))
          (∫ x, g x ∂(empiricalProbability a n : Measure (AddCircle (1 : ℝ)))) <
        ε / 4 := by
    rw [dist_eq_norm]
    exact lt_of_le_of_lt (norm_integral_sub_le_norm f g) (by simpa [dist_eq_norm] using hfg)
  have hright :
      dist (∫ x, g x ∂AddCircle.haarAddCircle)
          (∫ x, f x ∂AddCircle.haarAddCircle) < ε / 4 := by
    rw [dist_eq_norm]
    have hle := norm_integral_sub_le_norm g f
      (μ := AddCircle.haarAddCircle)
    exact lt_of_le_of_lt hle (by simpa [dist_eq_norm, norm_sub_rev] using hfg)
  calc
    dist
        (∫ x, f x ∂(empiricalProbability a n : Measure (AddCircle (1 : ℝ))))
        (∫ x, f x ∂AddCircle.haarAddCircle) ≤
      dist
          (∫ x, f x ∂(empiricalProbability a n : Measure (AddCircle (1 : ℝ))))
          (∫ x, g x ∂(empiricalProbability a n : Measure (AddCircle (1 : ℝ)))) +
        dist
          (∫ x, g x ∂(empiricalProbability a n : Measure (AddCircle (1 : ℝ))))
          (∫ x, g x ∂AddCircle.haarAddCircle) +
        dist (∫ x, g x ∂AddCircle.haarAddCircle)
          (∫ x, f x ∂AddCircle.haarAddCircle) := by
            exact dist_triangle4 _ _ _ _
    _ < ε / 4 + ε / 4 + ε / 4 :=
      add_lt_add (add_lt_add hleft (hN n hn)) hright
    _ < ε := by linarith

theorem empiricalProbability_tendsto_haar
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0) :
    Tendsto (empiricalProbability a) atTop (𝓝 haarProbability) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ]
  intro f
  simpa [haarProbability] using
    tendsto_integral_empirical_continuous ha f.toContinuousMap

lemma haar_eq_volume_unit :
    AddCircle.haarAddCircle (T := (1 : ℝ)) =
      (volume : Measure (AddCircle (1 : ℝ))) := by
  simpa using (AddCircle.volume_eq_smul_haarAddCircle (T := (1 : ℝ))).symm

lemma volume_sphere_eq_zero (c : AddCircle (1 : ℝ)) (r : ℝ) :
    (volume : Measure (AddCircle (1 : ℝ))) (Metric.sphere c r) = 0 := by
  have hae :
      Metric.closedBall c r \ Metric.ball c r =ᵐ[
        (volume : Measure (AddCircle (1 : ℝ)))]
        (∅ : Set (AddCircle (1 : ℝ))) := by
    filter_upwards [(AddCircle.closedBall_ae_eq_ball (x := c) (ε := r))] with x hx
    apply propext
    constructor
    · rintro ⟨hclosed, hnotBall⟩
      exact (hnotBall (hx.mp hclosed)).elim
    · intro hfalse
      exact hfalse.elim
  rw [← Metric.closedBall_sdiff_ball, ← ae_eq_empty]
  exact hae

lemma haar_frontier_ball_eq_zero (c : AddCircle (1 : ℝ)) (r : ℝ) :
    AddCircle.haarAddCircle (frontier (Metric.ball c r)) = 0 := by
  rw [haar_eq_volume_unit]
  exact measure_mono_null Metric.frontier_ball_subset_sphere
    (volume_sphere_eq_zero c r)

lemma haar_ball_eq_of_two_mul_le_one
    (c : AddCircle (1 : ℝ)) {r : ℝ} (_hr : 0 ≤ r) (hr1 : 2 * r ≤ 1) :
    AddCircle.haarAddCircle (Metric.ball c r) = ENNReal.ofReal (2 * r) := by
  rw [haar_eq_volume_unit]
  calc
    volume (Metric.ball c r) = volume (Metric.closedBall c r) :=
      measure_congr AddCircle.closedBall_ae_eq_ball.symm
    _ = ENNReal.ofReal (min 1 (2 * r)) :=
      AddCircle.volume_closedBall (T := (1 : ℝ)) r
    _ = ENNReal.ofReal (2 * r) := by rw [min_eq_right hr1]

theorem empiricalProbability_ball_tendsto
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0)
    (c : AddCircle (1 : ℝ)) {r : ℝ} (hr : 0 ≤ r) (hr1 : 2 * r ≤ 1) :
    Tendsto
      (fun N : ℕ ↦
        (empiricalProbability a N : Measure (AddCircle (1 : ℝ)))
          (Metric.ball c r))
      atTop (𝓝 (ENNReal.ofReal (2 * r))) := by
  have hweak := empiricalProbability_tendsto_haar ha
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hweak (E := Metric.ball c r) (by
      simpa [haarProbability] using haar_frontier_ball_eq_zero c r)
  simpa [haarProbability, haar_ball_eq_of_two_mul_le_one c hr hr1] using hport

lemma empiricalProbability_apply
    (a : AddCircle (1 : ℝ)) (N : ℕ) {E : Set (AddCircle (1 : ℝ))}
    (hE : MeasurableSet E) :
    (empiricalProbability a N : Measure (AddCircle (1 : ℝ))) E =
      (({i : Fin (N + 1) | i.val • a ∈ E}.ncard : ℕ) : ℝ≥0∞) /
        ((N + 1 : ℕ) : ℝ≥0∞) := by
  let f : Fin (N + 1) → AddCircle (1 : ℝ) := fun i ↦ i.val • a
  have hf : AEMeasurable f (finUniformProbability N) :=
    Measurable.aemeasurable (measurable_of_finite f)
  rw [empiricalProbability, ProbabilityMeasure.toMeasure_map,
    Measure.map_apply_of_aemeasurable hf hE]
  rw [show (finUniformProbability N : Measure (Fin (N + 1))) =
      uniformOn Set.univ by rfl,
    ProbabilityTheory.uniformOn_univ]
  let S : Set (Fin (N + 1)) := f ⁻¹' E
  have hS : S.Finite := Set.toFinite S
  rw [show f ⁻¹' E = S by rfl, Measure.count_apply_finite S hS]
  have hcard : hS.toFinset.card = S.ncard :=
    (Set.ncard_eq_toFinset_card S hS).symm
  rw [hcard]
  rw [Fintype.card_fin]
  change
    ((S.ncard : ℕ) : ℝ≥0∞) / ((N + 1 : ℕ) : ℝ≥0∞) =
      (({i : Fin (N + 1) | i.val • a ∈ E}.ncard : ℕ) : ℝ≥0∞) /
        ((N + 1 : ℕ) : ℝ≥0∞)
  have hSe : S = {i : Fin (N + 1) | i.val • a ∈ E} := by
    rfl
  rw [hSe]

theorem orbit_ball_frequency_tendsto
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0)
    (c : AddCircle (1 : ℝ)) {r : ℝ} (hr : 0 ≤ r) (hr1 : 2 * r ≤ 1) :
    Tendsto
      (fun N : ℕ ↦
        (({i : Fin (N + 1) | i.val • a ∈ Metric.ball c r}.ncard : ℕ) : ℝ≥0∞) /
          ((N + 1 : ℕ) : ℝ≥0∞))
      atTop (𝓝 (ENNReal.ofReal (2 * r))) := by
  simpa [empiricalProbability_apply a _ measurableSet_ball] using
    empiricalProbability_ball_tendsto ha c hr hr1

/-- A short interval on the real line, viewed modulo one, is the corresponding
metric ball on the unit additive circle.  The existential integer is the
choice of real lift of the circle point. -/
lemma mem_centered_ball_coe_iff_exists_int_sub_mem_Ioo
    {lo hi x : ℝ} (hlen : hi - lo ≤ 1) :
    (x : AddCircle (1 : ℝ)) ∈
        Metric.ball (((lo + hi) / 2 : ℝ) : AddCircle (1 : ℝ)) ((hi - lo) / 2) ↔
      ∃ e : ℤ, x - (e : ℝ) ∈ Ioo lo hi := by
  rw [Metric.mem_ball, dist_eq_norm, ← QuotientAddGroup.mk_sub]
  constructor
  · intro hx
    rw [AddCircle.norm_eq] at hx
    refine ⟨round (x - (lo + hi) / 2), ?_⟩
    simp only [inv_one, one_mul, mul_one] at hx
    rw [abs_lt] at hx
    constructor <;> linarith
  · rintro ⟨e, helo, hehi⟩
    have habs :
        |(x - (e : ℝ)) - (lo + hi) / 2| < (hi - lo) / 2 := by
      rw [abs_lt]
      constructor <;> linarith
    have hhalf : |(x - (e : ℝ)) - (lo + hi) / 2| ≤ (1 : ℝ) / 2 := by
      exact (le_of_lt habs).trans (by linarith)
    have hcoe :
        ((x - (lo + hi) / 2 : ℝ) : AddCircle (1 : ℝ)) =
          (((x - (e : ℝ)) - (lo + hi) / 2 : ℝ) : AddCircle (1 : ℝ)) := by
      rw [show x - (lo + hi) / 2 =
          ((x - (e : ℝ)) - (lo + hi) / 2) + (e : ℝ) by ring,
        AddCircle.coe_add]
      simp
    rw [hcoe, (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) (by norm_num)).2
      (by simpa using hhalf)]
    exact habs

/-- Equality modulo one, expressed by an integer choice of lift. -/
lemma coe_eq_coe_iff_exists_int_sub_eq
    {x y : ℝ} :
    (x : AddCircle (1 : ℝ)) = (y : AddCircle (1 : ℝ)) ↔
      ∃ e : ℤ, x - (e : ℝ) = y := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    have he' : (e : ℝ) = x - y := by
      simpa [zsmul_eq_mul] using he
    linarith
  · rintro ⟨e, he⟩
    refine ⟨e, ?_⟩
    have he' : (e : ℝ) = x - y := by
      linarith
    simpa [zsmul_eq_mul] using he'

/-- The half-open arc corresponding to `[lo, hi)` in a non-wrapping real
lift.  Adding the left endpoint to the open ball makes the convention agree
with the usual leading-digit convention. -/
def halfOpenArc (lo hi : ℝ) : Set (AddCircle (1 : ℝ)) :=
  Metric.ball (((lo + hi) / 2 : ℝ) : AddCircle (1 : ℝ)) ((hi - lo) / 2) ∪
    {((lo : ℝ) : AddCircle (1 : ℝ))}

lemma mem_halfOpenArc_coe_iff_exists_int_sub_mem_Ico
    {lo hi x : ℝ} (hlohi : lo < hi) (hlen : hi - lo ≤ 1) :
    (x : AddCircle (1 : ℝ)) ∈ halfOpenArc lo hi ↔
      ∃ e : ℤ, x - (e : ℝ) ∈ Ico lo hi := by
  rw [halfOpenArc, mem_union, mem_singleton_iff,
    mem_centered_ball_coe_iff_exists_int_sub_mem_Ioo hlen,
    coe_eq_coe_iff_exists_int_sub_eq]
  constructor
  · rintro (⟨e, helo, hehi⟩ | ⟨e, he⟩)
    · exact ⟨e, helo.le, hehi⟩
    · exact ⟨e, he.ge, he ▸ hlohi⟩
  · rintro ⟨e, helo, hehi⟩
    by_cases hstrict : lo < x - (e : ℝ)
    · exact Or.inl ⟨e, hstrict, hehi⟩
    · exact Or.inr ⟨e, le_antisymm (le_of_not_gt hstrict) helo⟩

lemma measurableSet_halfOpenArc (lo hi : ℝ) :
    MeasurableSet (halfOpenArc lo hi) := by
  exact measurableSet_ball.union (measurableSet_singleton _)

lemma haar_singleton_eq_zero (x : AddCircle (1 : ℝ)) :
    AddCircle.haarAddCircle ({x} : Set (AddCircle (1 : ℝ))) = 0 := by
  rw [haar_eq_volume_unit]
  simpa using volume_sphere_eq_zero x 0

lemma haar_frontier_singleton_eq_zero (x : AddCircle (1 : ℝ)) :
    AddCircle.haarAddCircle (frontier ({x} : Set (AddCircle (1 : ℝ)))) = 0 := by
  apply measure_mono_null frontier_subset_closure
  simpa using haar_singleton_eq_zero x

lemma haar_frontier_halfOpenArc_eq_zero (lo hi : ℝ) :
    AddCircle.haarAddCircle (frontier (halfOpenArc lo hi)) = 0 := by
  let c : AddCircle (1 : ℝ) := (((lo + hi) / 2 : ℝ) : AddCircle (1 : ℝ))
  let r : ℝ := (hi - lo) / 2
  have hsub :
      frontier (Metric.ball c r ∪ {((lo : ℝ) : AddCircle (1 : ℝ))}) ⊆
        frontier (Metric.ball c r) ∪
          frontier ({((lo : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) := by
    exact (frontier_union_subset _ _).trans
      (union_subset_union inter_subset_left inter_subset_right)
  rw [halfOpenArc]
  exact measure_mono_null hsub
    (measure_union_null (haar_frontier_ball_eq_zero c r)
      (haar_frontier_singleton_eq_zero ((lo : ℝ) : AddCircle (1 : ℝ))))

lemma haar_halfOpenArc_eq_of_two_mul_le_one
    (lo hi : ℝ) (hr : 0 ≤ (hi - lo) / 2) (hr1 : 2 * ((hi - lo) / 2) ≤ 1) :
    AddCircle.haarAddCircle (halfOpenArc lo hi) = ENNReal.ofReal (hi - lo) := by
  have hae :
      halfOpenArc lo hi =ᵐ[AddCircle.haarAddCircle]
        Metric.ball (((lo + hi) / 2 : ℝ) : AddCircle (1 : ℝ)) ((hi - lo) / 2) := by
    unfold halfOpenArc
    exact union_ae_eq_left_of_ae_eq_empty
      (ae_eq_empty.mpr (haar_singleton_eq_zero ((lo : ℝ) : AddCircle (1 : ℝ))))
  calc
    AddCircle.haarAddCircle (halfOpenArc lo hi) =
        AddCircle.haarAddCircle
          (Metric.ball (((lo + hi) / 2 : ℝ) : AddCircle (1 : ℝ)) ((hi - lo) / 2)) :=
      measure_congr hae
    _ = ENNReal.ofReal (2 * ((hi - lo) / 2)) :=
      haar_ball_eq_of_two_mul_le_one _ hr hr1
    _ = ENNReal.ofReal (hi - lo) := by
      congr 1
      ring

theorem empiricalProbability_halfOpenArc_tendsto
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0)
    (lo hi : ℝ) (hr : 0 ≤ (hi - lo) / 2) (hr1 : 2 * ((hi - lo) / 2) ≤ 1) :
    Tendsto
      (fun N : ℕ ↦
        (empiricalProbability a N : Measure (AddCircle (1 : ℝ)))
          (halfOpenArc lo hi))
      atTop (𝓝 (ENNReal.ofReal (hi - lo))) := by
  have hweak := empiricalProbability_tendsto_haar ha
  have hport := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto'
    hweak (E := halfOpenArc lo hi) (by
      simpa [haarProbability] using haar_frontier_halfOpenArc_eq_zero lo hi)
  simpa [haarProbability, haar_halfOpenArc_eq_of_two_mul_le_one lo hi hr hr1] using hport

theorem orbit_halfOpenArc_frequency_tendsto
    {a : AddCircle (1 : ℝ)} (ha : addOrderOf a = 0)
    (lo hi : ℝ) (hr : 0 ≤ (hi - lo) / 2) (hr1 : 2 * ((hi - lo) / 2) ≤ 1) :
    Tendsto
      (fun N : ℕ ↦
        (({i : Fin (N + 1) | i.val • a ∈ halfOpenArc lo hi}.ncard : ℕ) : ℝ≥0∞) /
          ((N + 1 : ℕ) : ℝ≥0∞))
      atTop (𝓝 (ENNReal.ofReal (hi - lo))) := by
  simpa [empiricalProbability_apply a _ (measurableSet_halfOpenArc lo hi)] using
    empiricalProbability_halfOpenArc_tendsto ha lo hi hr hr1

end NumStability

end

namespace Wythoff
open OMA.S_oeis_a332937 Filter Topology Finset
open scoped goldenRatio

noncomputable def hits (d N : ℕ) :=
  (Icc 1 N).filter (fun k => d ∣ k ∧ d ∣ base (k+1))
noncomputable def freq (d N : ℕ) : ℝ := ((hits d N).card : ℝ) / N

private noncomputable abbrev orbitLo (d : ℕ) : ℝ := -φ-φ/d
private noncomputable abbrev orbitHi (d : ℕ) : ℝ := 1/d-φ-φ/d
private abbrev orbitEvent (d j : ℕ) : Prop :=
  j • ((φ : ℝ) : AddCircle (1:ℝ)) ∈ NumStability.halfOpenArc (orbitLo d) (orbitHi d)

private theorem arc_iff (d j : ℕ) (hd : 0 < d) :
    orbitEvent d j ↔ d ∣ base ((j+1)*d+1) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hlo : orbitLo d < orbitHi d := by dsimp [orbitLo,orbitHi]; linarith [one_div_pos.mpr hd']
  have hlen : orbitHi d-orbitLo d ≤ 1 := by
    dsimp [orbitHi,orbitLo]
    linarith [(div_le_one hd').mpr hd1]
  have hφ := Real.goldenRatio_pos
  have hpos : 0 ≤ (((j+1)*d+1 : ℕ):ℝ)*φ := by positivity
  unfold orbitEvent
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul,
    NumStability.mem_halfOpenArc_coe_iff_exists_int_sub_mem_Ico hlo hlen]
  simp only [Set.mem_Ico, orbitLo, orbitHi]
  constructor
  · rintro ⟨e, hl, hh⟩
    have hU : ((j:ℝ)+1)*d*φ+φ < d*(e:ℝ)+1 := by
      have H := mul_lt_mul_of_pos_right hh hd'
      simp only [div_mul_cancel₀ _ hd'.ne', sub_mul] at H
      nlinarith
    have he : 0 ≤ e := by
      by_contra! he
      have he' : (e:ℝ) ≤ -1 := by exact_mod_cast (show e ≤ -1 by omega)
      nlinarith [mul_le_mul_of_nonneg_left he' hd'.le, mul_nonneg (by positivity : 0 ≤ ((j:ℝ)+1)*d) hφ.le]
    refine ⟨e.toNat, (Nat.floor_eq_iff hpos).mpr ?_⟩
    push_cast
    have eh : (e.toNat : ℝ) = (e : ℝ) := by exact_mod_cast Int.toNat_of_nonneg he
    rw [eh]
    have H := mul_le_mul_of_nonneg_right hl hd'.le
    simp only [sub_mul, div_mul_cancel₀ _ hd'.ne'] at H
    constructor <;> nlinarith
  · rintro ⟨q, hq⟩
    obtain ⟨hl, hu⟩ := (Nat.floor_eq_iff hpos).mp hq
    refine ⟨q, ?_⟩
    push_cast at hl hu ⊢
    constructor
    · apply (mul_le_mul_iff_of_pos_right hd').mp
      simp only [sub_mul, div_mul_cancel₀ _ hd'.ne']
      nlinarith
    · apply (mul_lt_mul_iff_of_pos_right hd').mp
      simp only [sub_mul, div_mul_cancel₀ _ hd'.ne']
      nlinarith

private noncomputable def orbitCount (d t : ℕ) : ℕ :=
  {i : Fin (t+1) | orbitEvent d i.val}.ncard

private theorem orbit_count_eq (d t N : ℕ) (hd : 0 < d) (ht : N/d=t+1) :
    orbitCount d t = (hits d N).card := by
  classical
  unfold orbitCount
  rw [← Set.ncard_coe_finset (hits d N)]
  apply Set.ncard_congr (fun i _ => (i.val+1)*d)
  · intro i hi
    obtain hi' := (arc_iff d i.val hd).mp hi
    change (i.val+1)*d ∈ (Icc 1 N).filter _ 
    apply mem_filter.mpr
    exact ⟨mem_Icc.mpr ⟨Nat.mul_pos (Nat.succ_pos _) hd, (Nat.le_div_iff_mul_le hd).mp (by omega)⟩,
      dvd_mul_left _ _, hi'⟩
  · intro i _ j _ h
    apply Fin.ext
    have := Nat.eq_of_mul_eq_mul_right hd h
    omega
  · intro k hk
    obtain ⟨hk, ⟨q, hq⟩, hp⟩ := mem_filter.mp (show k ∈ (Icc 1 N).filter _ from hk)
    obtain ⟨h1,h2⟩ := mem_Icc.mp hk
    rw [mul_comm] at hq
    subst k
    have hqpos : 0 < q := by by_contra! h; simp [show q=0 by omega] at h1
    have hq' := (Nat.le_div_iff_mul_le hd).mpr h2
    let i : Fin (t+1) := ⟨q-1, by omega⟩
    have he : i.val+1=q := by dsimp [i]; omega
    exact ⟨i, (arc_iff d i.val hd).mpr (by simpa [he] using hp), by rw [he]⟩

private theorem fixed_divisor (d : ℕ) (hd : 0 < d) :
    Tendsto (freq d) atTop (𝓝 (1/(d:ℝ)^2)) := by
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hl : orbitHi d-orbitLo d = 1/(d:ℝ) := by dsimp [orbitHi,orbitLo]; ring
  have ha : addOrderOf ((φ:ℝ) : AddCircle (1:ℝ)) = 0 := by
    apply AddCircle.denseRange_zsmul_iff.mp
    apply AddCircle.denseRange_zsmul_coe_iff.mpr
    simpa using Real.goldenRatio_irrational
  have h := NumStability.orbit_halfOpenArc_frequency_tendsto ha (orbitLo d) (orbitHi d)
    (by rw [hl]; positivity) (by rw [hl]; nlinarith [(div_le_one hd').mpr hd1])
  rw [hl] at h
  have H := (ENNReal.continuousAt_toReal (ENNReal.ofReal_ne_top)).tendsto.comp h
  have H' : Tendsto (fun t : ℕ => (orbitCount d t : ℝ) / ((t+1:ℕ):ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    simpa [orbitCount, orbitEvent, Function.comp_def, ENNReal.toReal_div, ENNReal.toReal_add,
      ENNReal.toReal_ofReal (one_div_nonneg.mpr hd'.le)] using H
  have hdiv : Tendsto (fun N : ℕ => N/d) atTop atTop := by
    apply tendsto_atTop.2
    intro k
    filter_upwards [eventually_ge_atTop (k*d)] with n hn using (Nat.le_div_iff_mul_le hd).mpr hn
  have hrat : Tendsto (fun N : ℕ => ((N/d : ℕ):ℝ)/(N:ℝ)) atTop (𝓝 (1/(d:ℝ))) := by
    have z := (tendsto_nat_floor_mul_div_atTop (one_div_nonneg.mpr hd'.le)).comp
      (tendsto_natCast_atTop_atTop : Tendsto ((↑) : ℕ → ℝ) atTop atTop)
    refine z.congr (fun n => ?_)
    change (⌊(1/(d:ℝ))*(n:ℝ)⌋₊ : ℝ) / n = _
    rw [show (1/(d:ℝ))*(n:ℝ) = n/d by ring, Nat.floor_div_natCast, Nat.floor_natCast]
  have ht := H'.comp ((tendsto_sub_atTop_nat 1).comp hdiv)
  have hf := ht.mul hrat
  rw [show (1/(d:ℝ))*(1/d)=1/d^2 by ring] at hf
  refine hf.congr' ?_
  filter_upwards [eventually_ge_atTop d] with N hN
  have hq : 1 ≤ N/d := (Nat.le_div_iff_mul_le hd).mpr (by simpa)
  have he : N/d = N/d-1+1 := by omega
  have hne : ((N/d:ℕ):ℝ) ≠ 0 := by exact_mod_cast (by omega : N/d ≠ 0)
  change (orbitCount d (N/d-1) : ℝ) / ((N/d-1+1:ℕ):ℝ) * _ = _
  rw [orbit_count_eq d _ N hd he, ← he]
  unfold freq
  exact div_mul_div_cancel₀ hne

private lemma bounds : (1618/1000:ℝ) < φ ∧ φ < 1619/1000 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 5)
  have h' := Real.sqrt_nonneg (5:ℝ)
  dsimp [Real.goldenRatio]
  constructor <;> nlinarith

private lemma gcd_base (m : ℕ) : a m = (m-1).gcd (base m) := by
  unfold a W
  norm_num [Nat.fib]
  rw [show 2*base m+(m-1)=base m+(base m+(m-1)) by omega,
    Nat.gcd_add_self_right,Nat.gcd_comm,add_comm (base m) (m-1),Nat.gcd_add_self_right]
  exact Nat.gcd_comm _ _

private lemma all_pairs (m k : ℕ) : Nat.gcd (W m k) (W m (k+1)) = a m := by
  have hrec (j : ℕ) : W m (j+2)=W m (j+1)+W m j := by
    unfold W
    rw [@Nat.fib_add_two (j+1),@Nat.fib_add_two j]
    ring
  induction k with
  | zero => simp [W,Nat.fib,gcd_base,Nat.gcd_comm]
  | succ k ih =>
    rw [hrec,Nat.gcd_self_add_right,Nat.gcd_comm]
    exact ih

private lemma sandwich (m : ℕ) :
    (base m:ℝ) ≤ (m:ℝ)*φ ∧ (m:ℝ)*φ < (base m:ℝ)+1 :=
  ⟨Nat.floor_le (mul_nonneg (by positivity) Real.goldenRatio_pos.le),Nat.lt_floor_add_one _⟩

private lemma two_step (m : ℕ) : base m+3 ≤ base (m+2) := by
  by_contra! h
  have h' : (base (m+2):ℝ) ≤ (base m:ℝ)+2 := by exact_mod_cast (by omega : base (m+2) ≤ base m+2)
  have H := (sandwich (m+2)).2
  push_cast at H
  linarith [bounds.1,(sandwich m).1]

private lemma four_step (m : ℕ) : base (m+4) ≤ base m+7 := by
  by_contra! h
  have h' : (base m:ℝ)+8 ≤ (base (m+4):ℝ) := by exact_mod_cast (by omega : base m+8 ≤ base (m+4))
  have H := (sandwich (m+4)).1
  push_cast at H
  linarith [bounds.2,(sandwich m).2]

private lemma oddbase {m : ℕ} (hm : m%2=1) (ha : a m=1) : base m%2=1 := by
  rw [gcd_base] at ha
  by_contra! h
  have hd := Nat.dvd_gcd (by omega : 2∣m-1) (by omega : 2∣base m)
  rw [ha] at hd
  omega

private lemma three_odd (m : ℕ) (hm : m%2=1) :
    ¬(a m=1 ∧ a (m+2)=1 ∧ a (m+4)=1) := by
  rintro ⟨h₁,h₂,h₃⟩
  have hy₁ := oddbase hm h₁
  have hy₂ := oddbase (by omega : (m+2)%2=1) h₂
  have hy₃ := oddbase (by omega : (m+4)%2=1) h₃
  have u := two_step m
  have v := two_step (m+2)
  have w := four_step m
  change base (m+2)+3 ≤ base (m+4) at v
  omega

private lemma no_six (m : ℕ) (_hm : 1 ≤ m) : ∃ i < 6, a (m+i) ≠ 1 := by
  by_contra! h
  by_cases hodd : m%2=1
  · exact three_odd m hodd ⟨by simpa using h 0 (by decide),h 2 (by decide),h 4 (by decide)⟩
  · exact three_odd (m+1) (by omega) ⟨h 1 (by decide),h 3 (by decide),h 5 (by decide)⟩

private lemma witness (i : ℕ) (hi : i<5) : a (36+i)=1 := by
  rw [gcd_base]
  have h := bounds
  have hbase (n b : ℕ) (hl : (b:ℝ) ≤ n*(1618/1000:ℝ))
      (hu : (n:ℝ)*(1619/1000) < b+1) : base n=b := by
    apply (Nat.floor_eq_iff (mul_nonneg (Nat.cast_nonneg n) Real.goldenRatio_pos.le)).mpr
    constructor
    · exact hl.trans (mul_le_mul_of_nonneg_left h.1.le (by positivity))
    · exact (mul_le_mul_of_nonneg_left h.2.le (by positivity)).trans_lt hu
  interval_cases i <;> norm_num [hbase 36 58 (by norm_num) (by norm_num),
    hbase 37 59 (by norm_num) (by norm_num),hbase 38 61 (by norm_num) (by norm_num),
    hbase 39 63 (by norm_num) (by norm_num),hbase 40 64 (by norm_num) (by norm_num)]

private lemma prime_row (p : ℕ) (hp : p.Prime) (h : 3<p) : a (p+1)=1 := by
  rw [gcd_base,Nat.add_sub_cancel]
  apply hp.coprime_iff_not_dvd.mpr
  have hl : 5 ≤ p := by
    by_contra! H
    have : p=4 := by omega
    subst p
    norm_num at hp
  have hl' : (5:ℝ) ≤ p := by exact_mod_cast hl
  have H := sandwich (p+1)
  push_cast at H
  have s : (p:ℝ)<base (p+1) := by nlinarith [bounds.1,H.2,mul_pos (by linarith : (0:ℝ)<p) (sub_pos.mpr bounds.1)]
  have t : (base (p+1):ℝ)<2*p := by nlinarith [H.1,bounds.2,mul_nonneg (sub_nonneg.mpr hl') (sub_nonneg.mpr bounds.2.le)]
  have hh : p<base (p+1) := by exact_mod_cast s
  have ht : base (p+1)<2*p := by exact_mod_cast t
  rintro ⟨l,hl⟩
  rcases Nat.lt_or_ge l 2 with h | h
  · interval_cases l <;> simp_all
  · have := Nat.mul_le_mul_left p h
    omega

/-- The conjugate norm of l-jφ is a nonzero integer. -/
private lemma norm_lower (j : ℕ) (hj : 0 < j) (l : ℤ) :
    1 ≤ |(l:ℝ)-j*φ| * |(l:ℝ)-j*ψ| := by
  let z : ℤ := l^2-l*j-(j:ℤ)^2
  have H : (z:ℝ)=((l:ℝ)-j*φ)*((l:ℝ)-j*ψ) := by
    dsimp [z]
    push_cast
    rw [←Real.one_sub_goldenConj]
    linear_combination (j:ℝ)^2 * Real.goldenRatio_sq
  have hf := (Real.goldenRatio_irrational.natCast_mul hj.ne').ne_int l
  have hg := (Real.goldenConj_irrational.natCast_mul hj.ne').ne_int l
  have hne : (z:ℝ)≠0 := by rw [H]; exact mul_ne_zero (sub_ne_zero.mpr hf.symm) (sub_ne_zero.mpr hg.symm)
  have hz : z ≠ 0 := by exact_mod_cast hne
  have hp := abs_pos.mpr hz
  have h : (1:ℤ) ≤ |z| := by omega
  have h' : (1:ℝ) ≤ |(z:ℝ)| := by exact_mod_cast h
  simpa only [H,abs_mul] using h'

private lemma separated (d j : ℕ) (hd : 0<d) (hj : 0<j) (l : ℤ)
    (he : |(l:ℝ)-j*φ| * d ≤ 2) : d ≤ 16*j := by
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hj' : (1:ℝ) ≤ j := by exact_mod_cast hj
  have H : |(l:ℝ)-j*φ| ≤ 2 :=
    (le_mul_of_one_le_right (abs_nonneg _) hd').trans he
  have hdiff : |(l:ℝ)-j*ψ| ≤ 5*j := by
    have h := abs_le.mp H
    rw [abs_le]
    have hj0 : (0:ℝ) ≤ j := by positivity
    have hgap : φ-ψ ≤ 3 := by linarith [Real.goldenRatio_lt_two,Real.neg_one_lt_goldenConj]
    have hpos : 0 ≤ φ-ψ := by linarith [Real.goldenRatio_pos,Real.goldenConj_neg]
    constructor <;> nlinarith [mul_le_mul_of_nonneg_right hgap hj0,
      mul_nonneg hj0 hpos]
  have hn := norm_lower j hj l
  have h1 := mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg d)
  have h2 := mul_le_mul he hdiff (abs_nonneg _) (by norm_num)
  exact_mod_cast (by nlinarith only [h1,h2,hj'] : (d:ℝ) ≤ 16*j)

private def bounded (d k : ℕ) : Prop := ∃ m t : ℕ, k=d*m ∧
    0 ≤ ((t:ℝ)-m*φ)*d ∧ ((t:ℝ)-m*φ)*d ≤ 2

private lemma bounded_zero (d : ℕ) : bounded d 0 := ⟨0,0,by simp,by simp,by simp⟩

private lemma bounded_hit {d N k : ℕ} (h : k ∈ hits d N) : bounded d k := by
  obtain ⟨_,⟨m,hm⟩,⟨t,ht⟩⟩ := mem_filter.mp h
  have H := sandwich (k+1)
  rw [ht,hm] at H
  push_cast at H
  refine ⟨m,t,hm,?_,?_⟩ <;> linarith [H.1,H.2,Real.one_lt_goldenRatio,Real.goldenRatio_lt_two]

private lemma gap {d k k' : ℕ} (hd : 0<d) (h : bounded d k) (h' : bounded d k')
    (hkk : k<k') : k*16 + d^2 ≤ k'*16 := by
  obtain ⟨m,t,rfl,hl,hu⟩ := h
  obtain ⟨m',t',rfl,hl',hu'⟩ := h'
  have hlt : m < m' := Nat.lt_of_mul_lt_mul_left hkk
  let j := m'-m
  have hj : 0<j := by dsimp [j]; omega
  have H : |(((t':ℤ)-t:ℤ):ℝ)-(j:ℝ)*φ| * d ≤ 2 := by
    rw [←abs_of_nonneg (show (0:ℝ) ≤ (d:ℝ) by positivity),←abs_mul,abs_le]
    dsimp [j]
    push_cast [Nat.cast_sub hlt.le]
    constructor <;> linarith
  have hg := separated d j hd hj ((t':ℤ)-t) H
  have hh := Nat.mul_le_mul_left d hg
  have hj' : j+m=m' := by dsimp [j]; omega
  rw [←hj']
  nlinarith

private lemma card_cap (d N : ℕ) (hd : 0<d) :
    (hits d N).card ≤ 16*N / d^2 := by
  let f := fun k : ℕ => 16*k / d^2
  have hs : 0 < d^2 := by positivity
  have hsep (k k' : ℕ) (hk : bounded d k) (hk' : bounded d k') (h : k<k') :
      f k < f k' := by
    have H := gap hd hk hk' h
    rw [Nat.mul_comm k 16,Nat.mul_comm k' 16] at H
    have HH := Nat.div_le_div_right (c:=d^2) H
    rwa [Nat.add_div_right _ hs] at HH
  have hf : (hits d N).card ≤ (Icc 1 (16*N/d^2)).card := by
    apply card_le_card_of_injOn f
    · intro k hk
      obtain ⟨hlo,hhi⟩ := mem_Icc.mp (mem_filter.mp hk).1
      apply mem_Icc.mpr
      exact ⟨by have H := hsep 0 k (bounded_zero d) (bounded_hit hk) hlo; rw [show f 0=0 by simp [f]] at H; exact H,
        Nat.div_le_div_right (Nat.mul_le_mul_left 16 hhi)⟩
    · intro k hk k' hk' he
      rcases lt_trichotomy k k' with h|h|h
      · exact False.elim ((hsep k k' (bounded_hit hk) (bounded_hit hk') h).ne he)
      · exact h
      · exact False.elim ((hsep k' k (bounded_hit hk') (bounded_hit hk) h).ne he.symm)
  simpa using hf

private lemma freq_cap (d N : ℕ) (hd : 0<d) : freq d N ≤ 16/(d:ℝ)^2 := by
  rcases N.eq_zero_or_pos with rfl|hn
  · simp only [freq,Nat.cast_zero,div_zero]; positivity
  rw [freq,div_le_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast (Nat.le_div_iff_mul_le (by positivity : 0<d^2)).mp (card_cap d N hd)

open ArithmeticFunction
open scoped Moebius

private noncomputable def I (k : ℕ) : ℝ := if a k=1 then 1 else 0
private noncomputable def mu (d : ℕ) : ℝ := (μ d:ℤ)

private lemma mu_bound (d : ℕ) : |mu d| ≤ 1 := by
  unfold mu
  exact_mod_cast (abs_moebius_le_one (n:=d))

private lemma mu_sum (n : ℕ) : (∑ d ∈ n.divisors, mu d) = if n=1 then 1 else 0 := by
  unfold mu
  rw [←Int.cast_sum,←coe_mul_zeta_apply,moebius_mul_coe_zeta,one_apply]
  split_ifs <;> norm_num

private lemma expand (k N : ℕ) (h : k ∈ Icc 1 N) :
    (∑ d ∈ range (N+1), if d∣k ∧ d∣base (k+1) then mu d else 0) = I (k+1) := by
  have H := mem_Icc.mp h
  have hg : k.gcd (base (k+1))≠0 := by simp [Nat.gcd_eq_zero_iff,show k≠0 by omega]
  have hf : (range (N+1)).filter (fun d => d∣k ∧ d∣base (k+1)) = (k.gcd (base (k+1))).divisors := by
    ext d
    simp only [mem_filter,mem_range,Nat.mem_divisors,Nat.dvd_gcd_iff,hg,ne_eq,not_false_eq_true,and_true]
    constructor
    · exact And.right
    · intro hd
      exact ⟨by have := Nat.le_of_dvd H.1 hd.1; omega,hd⟩
  rw [←sum_filter,hf,mu_sum,I,gcd_base,Nat.add_sub_cancel]

private lemma weight (N : ℕ) :
    (∑' d,mu d * freq d N) = (∑ k ∈ Icc 1 N,I (k+1)) / N := by
  rw [tsum_eq_sum (s:=range (N+1)) (fun d hd => ?_)]
  · rw [←Finset.sum_congr rfl fun k hk => expand k N hk, sum_comm,Finset.sum_div]
    apply sum_congr rfl
    intro d _
    rw [freq,mul_div_assoc']
    congr 1
    simp only [hits,Finset.card_filter, Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,
      Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    split_ifs <;> simp
  · have he : hits d N = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro k hk
      obtain ⟨h,hh,_⟩ := mem_filter.mp hk
      have H := mem_Icc.mp h
      have := Nat.le_of_dvd H.1 hh
      simp only [mem_range] at hd
      omega
    simp [freq,he]

private lemma shift (N : ℕ) :
    (∑ k ∈ Icc 1 N, I (k+1))+I 1 = (∑ k ∈ Icc 1 N,I k)+I (N+1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega),Finset.sum_Icc_succ_top (by omega)]
    linarith

private lemma row_fraction (N : ℕ) :
    fraction N = (∑' d,mu d * freq d N) + (I 1-I (N+1))/N := by
  rw [weight,←add_div,fraction]
  congr 1
  have h := shift N
  rw [Finset.card_filter]
  push_cast
  change (∑ k ∈ Icc 1 N, I k) = _
  linarith

private lemma shift_negligible : Tendsto (fun N : ℕ => (I 1-I (N+1))/N) atTop (𝓝 0) := by
  have H : Tendsto (fun N : ℕ => (N:ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le (g:=fun N : ℕ => -(N:ℝ)⁻¹)
    (h:=fun N : ℕ => (N:ℝ)⁻¹)
  · simpa using H.neg
  · exact tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  · intro N
    dsimp only
    rw [div_eq_mul_inv,←neg_one_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    unfold I
    split_ifs <;> norm_num
  · intro N
    dsimp only
    rw [div_eq_mul_inv]
    calc _ ≤ 1*(N:ℝ)⁻¹ := by
           apply mul_le_mul_of_nonneg_right _ (by positivity)
           unfold I
           split_ifs <;> norm_num
         _ = _ := one_mul _

private lemma basel : (∑' d : ℕ,mu d * (1/(d:ℝ)^2)) = 6/Real.pi^2 := by
  have hs : 1 < (2:ℂ).re := by norm_num
  have H := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs,riemannZeta_two] at H
  have hseries : ((∑' d : ℕ, mu d * (1/(d:ℝ)^2) : ℝ) : ℂ) =
      LSeries (fun n : ℕ => (μ n:ℂ)) 2 := by
    rw [Complex.ofReal_tsum,LSeries]
    apply tsum_congr
    intro d
    rcases d.eq_zero_or_pos with rfl|hd
    · simp [LSeries.term_def,mu]
    · simp [hd.ne',mu,Complex.cpow_ofNat,div_eq_mul_inv]
  change ((Real.pi:ℂ)^2 /6) * LSeries (fun n : ℕ => (μ n:ℂ)) 2 = 1 at H
  rw [←hseries] at H
  have H' : Real.pi^2/6*(∑' d:ℕ,mu d*(1/(d:ℝ)^2))=1 := by exact_mod_cast H
  apply (eq_div_iff (pow_ne_zero _ Real.pi_ne_zero)).mpr
  linarith

private lemma density (fixed : ∀ d : ℕ, 0 < d → Tendsto (freq d) atTop (𝓝 (1/(d:ℝ)^2))) :
    Tendsto fraction atTop (𝓝 (6/Real.pi^2)) := by
  have hab (d : ℕ) : Tendsto (fun N => mu d * freq d N) atTop (𝓝 (mu d*(1/(d:ℝ)^2))) := by
    rcases d.eq_zero_or_pos with rfl|hd
    · simp [mu]
    · exact tendsto_const_nhds.mul (fixed d hd)
  have bound (N d : ℕ) : ‖mu d * freq d N‖ ≤ 16/(d:ℝ)^2 := by
    rcases d.eq_zero_or_pos with rfl|hd
    · simp [mu]
    · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (show 0 ≤ freq d N by unfold freq; positivity)]
      exact (mul_le_of_le_one_left (by unfold freq; positivity) (mu_bound d)).trans (freq_cap d N hd)
  have summable_bound : Summable (fun d : ℕ => 16/(d:ℝ)^2) := by
    simpa [div_eq_mul_inv] using (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).mul_left (16:ℝ)
  have H := tendsto_tsum_of_dominated_convergence summable_bound hab (Eventually.of_forall bound)
  rw [basel] at H
  simpa only [←row_fraction,add_zero] using H.add shift_negligible

end Wythoff

theorem OMA.solution : type_of% @OMA.S_oeis_a332937.main :=
  ⟨Wythoff.all_pairs,Wythoff.no_six,Wythoff.witness,Wythoff.prime_row,
    Wythoff.density Wythoff.fixed_divisor⟩
