import OMAReductions.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1
/- Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0),
   lean/OAI/Analysis/Fourier/{Wave/Basic,LocalSmoothing/Definitions,WavePackets/*}:
   the dependency closure of WavePackets/Euclidean.lean, minimally updated to the
   pinned Mathlib; final step adapts Euclidean.lean (N = 0) and Logarithmic.lean. -/
-- OAI.Analysis.Fourier.WavePackets.Oscillatory
section
/-!
Integration by parts for the oscillatory kernels in `sections/transfer.tex`.
The derivative and integrability hypotheses below are the explicit analytic
conditions to be checked for each amplitude; the identities themselves are proved.
-/

namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

theorem hasLineDerivAt_euclidean_norm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (ξ v : E) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (fun y : E => ‖y‖) (⟪ξ, v⟫ / ‖ξ‖) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hnorm := hline.norm_sq
  have hsqrt := hnorm.sqrt (by simp [hξ])
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0
  convert hsqrt using 1
  · ext t
    simp
  · simp
    ring

/-- The phase in the semiclassically rescaled Euclidean half-wave kernel. -/
noncomputable def euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X : E) (T : ℝ) (ξ : E) : ℝ :=
  ⟪X, ξ⟫ - T * ‖ξ‖

theorem hasLineDerivAt_euclideanWavePhase {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (X ξ v : E) (T : ℝ) (hξ : ξ ≠ 0) :
    HasLineDerivAt ℝ (euclideanWavePhase X T)
      (⟪X, v⟫ - T * (⟪ξ, v⟫ / ‖ξ‖)) ξ v := by
  have hline : HasDerivAt (fun t : ℝ => ξ + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add ξ
  have hi := (innerSL ℝ X).hasFDerivAt.comp_hasDerivAt 0 hline
  have hn := hasLineDerivAt_euclidean_norm ξ v hξ
  change HasDerivAt (fun t : ℝ => ‖ξ + t • v‖) _ 0 at hn
  change HasDerivAt (fun t : ℝ => ⟪X, ξ + t • v⟫ - T * ‖ξ + t • v‖) _ 0
  exact hi.sub (hn.const_mul T)



noncomputable def oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) : ℂ :=
  Complex.exp (((φ x / h : ℝ) : ℂ) * Complex.I)

theorem continuous_oscillation {E : Type*} [TopologicalSpace E]
    {φ : E → ℝ} (hφ : Continuous φ) (h : ℝ) : Continuous (oscillation φ h) := by
  unfold oscillation
  fun_prop

theorem norm_oscillation {E : Type*} (φ : E → ℝ) (h : ℝ) (x : E) :
    ‖oscillation φ h x‖ = 1 := by
  simp [oscillation, Complex.norm_exp]

theorem hasLineDerivAt_oscillation {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {φ : E → ℝ} {d h : ℝ} {x v : E}
    (hφ : HasLineDerivAt ℝ φ d x v) :
    HasLineDerivAt ℝ (oscillation φ h)
      ((Complex.I / (h : ℂ)) * (d : ℂ) * oscillation φ h x) x v := by
  change HasDerivAt (fun t : ℝ => oscillation φ h (x + t • v)) _ 0
  change HasDerivAt (fun t : ℝ => φ (x + t • v)) d 0 at hφ
  convert ((hφ.div_const h).ofReal_comp.mul_const Complex.I).cexp using 1
  · ext t
    rfl
  · simp [oscillation, Complex.ofReal_div]
    ring

/-- One integration by parts in a fixed direction, with the amplitude written
as the directional phase derivative times `b`. This is the division by the
nonstationary phase gradient used in the off-cone argument. -/
theorem oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {b b' : E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E)
    (hφ : ∀ x ∈ tsupport b, HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ x, HasLineDerivAt ℝ b (b' x) x v)
    (hint : Integrable (fun x => oscillation φ h x * ((d x : ℂ) * b x)) μ)
    (hint' : Integrable (fun x => oscillation φ h x * b' x) μ)
    (hintb : Integrable (fun x => oscillation φ h x * b x) μ) :
    (∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) =
      Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * b' x ∂μ := by
  have hleft : Integrable
      (fun x => ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x) μ := by
    convert hint.const_mul (Complex.I / (h : ℂ)) using 1
    ext x
    ring
  have hi := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable
    (B := ContinuousLinearMap.mul ℝ ℂ) hleft hint' hintb
    (fun x hx => hasLineDerivAt_oscillation (hφ x hx)) (fun x _ => hb x)
  change (∫ x, oscillation φ h x * b' x ∂μ) =
    -(∫ x, ((Complex.I / (h : ℂ)) * (d x : ℂ) * oscillation φ h x) * b x ∂μ) at hi
  have hi' : (∫ x, oscillation φ h x * b' x ∂μ) =
      -(Complex.I / (h : ℂ) * ∫ x, oscillation φ h x * ((d x : ℂ) * b x) ∂μ) := by
    rw [← integral_const_mul]
    convert hi using 2
    congr 1
    ext x
    ring
  rw [hi']
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp
  simp [Complex.I_sq]

/-- Repeated integration by parts with explicit amplitude recursion. At each
stage `a k = d * b k` and `a (k+1)` is the derivative of `b k`. -/
theorem iterated_oscillatory_integration_by_parts
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : h ≠ 0) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    (∫ x, oscillation φ h x * a 0 x ∂μ) =
      (Complex.I * (h : ℂ)) ^ N * ∫ x, oscillation φ h x * a N x ∂μ := by
  have step (k : ℕ) (hk : k < N) :
      (∫ x, oscillation φ h x * a k x ∂μ) =
        Complex.I * (h : ℂ) * ∫ x, oscillation φ h x * a (k + 1) x ∂μ := by
    have hi := oscillatory_integration_by_parts hh v (hφ k hk) (hb k hk)
      (by simpa only [← ha k hk] using hinta k hk.le)
      (hinta (k + 1) hk) (hintb k hk)
    simpa only [← ha k hk] using hi
  have induction_step : ∀ k, k ≤ N →
      (∫ x, oscillation φ h x * a 0 x ∂μ) =
        (Complex.I * (h : ℂ)) ^ k * ∫ x, oscillation φ h x * a k x ∂μ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk), step k hk, pow_succ]
      ring
  exact induction_step N le_rfl

/-- The explicit decay bound obtained after `N` integrations by parts. -/
theorem norm_integral_oscillation_mul_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {φ d : E → ℝ} {a b : ℕ → E → ℂ} {h : ℝ} (hh : 0 < h) (v : E) (N : ℕ)
    (hφ : ∀ k < N, ∀ x ∈ tsupport (b k), HasLineDerivAt ℝ φ (d x) x v)
    (hb : ∀ k < N, ∀ x, HasLineDerivAt ℝ (b k) (a (k + 1) x) x v)
    (ha : ∀ k < N, ∀ x, a k x = (d x : ℂ) * b k x)
    (hinta : ∀ k ≤ N, Integrable (fun x => oscillation φ h x * a k x) μ)
    (hintb : ∀ k < N, Integrable (fun x => oscillation φ h x * b k x) μ) :
    ‖∫ x, oscillation φ h x * a 0 x ∂μ‖ ≤ h ^ N * ∫ x, ‖a N x‖ ∂μ := by
  rw [iterated_oscillatory_integration_by_parts hh.ne' v N hφ hb ha hinta hintb]
  simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hh]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le _)
  simpa only [norm_mul, norm_oscillation, one_mul] using
    norm_integral_le_integral_norm (fun x => oscillation φ h x * a N x)



noncomputable def quotientAmplitude {E : Type*} (d : E → ℂ) (a : E → ℂ) : E → ℂ :=
  fun ξ => a ξ / d ξ

theorem tsupport_quotientAmplitude_subset {E : Type*} [TopologicalSpace E]
    (d a : E → ℂ) : tsupport (quotientAmplitude d a) ⊆ tsupport a := by
  unfold quotientAmplitude
  simp_rw [div_eq_mul_inv]
  exact tsupport_mul_subset_left



noncomputable def differentiateAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : E → ℂ) (v : E) (a : E → ℂ) : E → ℂ :=
  fun ξ => fderiv ℝ (quotientAmplitude d a) ξ v


noncomputable def iteratedAmplitude {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (d : E → ℂ) (v : E) (a : E → ℂ) : ℕ → E → ℂ
  | 0 => a
  | k + 1 => differentiateAmplitude d v (iteratedAmplitude d v a k)




end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Uniform
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

section JointAmplitudes

variable {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def jointAmplitudeStep (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) (q : P × E) : ℂ :=
  fderiv ℝ (quotientAmplitude d a) q (0, v q.1)

theorem tsupport_jointAmplitudeStep_subset (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : tsupport (jointAmplitudeStep d v a) ⊆ tsupport a := by
  apply (show tsupport (jointAmplitudeStep d v a) ⊆ tsupport (quotientAmplitude d a) from ?_).trans
    (tsupport_quotientAmplitude_subset d a)
  apply closure_minimal ?_ (isClosed_tsupport _)
  intro q hq
  by_contra h
  have hz := fderiv_of_notMem_tsupport ℝ h
  exact hq (by simp [jointAmplitudeStep, hz])

theorem joint_quotient_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ))
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (quotientAmplitude d a) (U ×ˢ Set.univ) := by
  intro q hq
  apply ContDiffAt.contDiffWithinAt
  by_cases hqs : q.2 ∈ S
  · have haq : ContDiffAt ℝ ∞ a q := ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds hq)
    unfold quotientAmplitude
    simp_rw [div_eq_mul_inv]
    exact haq.mul ((hd q ⟨hq.1, hqs⟩).inv (hd₀ q ⟨hq.1, hqs⟩))
  · have hqz : q ∉ tsupport (quotientAmplitude d a) := by
      intro h
      exact hqs (hs (tsupport_quotientAmplitude_subset d a h)).2
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hqz)

theorem jointAmplitudeStep_contDiffOn {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) :
    ContDiffOn ℝ ∞ (jointAmplitudeStep d v a) (U ×ˢ Set.univ) := by
  have hq := joint_quotient_contDiffOn hU ha hs hd hd₀
  apply (hq.fderiv_of_isOpen (hU.prod isOpen_univ) (by simp)).clm_apply
  exact (contDiff_const.prodMk (hv.comp contDiff_fst)).contDiffOn

noncomputable def jointAmplitude (d : P × E → ℂ) (v : P → E)
    (a : P × E → ℂ) : ℕ → P × E → ℂ
  | 0 => a
  | k + 1 => jointAmplitudeStep d v (jointAmplitude d v a k)

theorem jointAmplitude_regular {U : Set P} (hU : IsOpen U)
    {S : Set E} {a d : P × E → ℂ} {v : P → E}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) (hv : ContDiff ℝ ∞ v)
    (hs : tsupport a ⊆ Set.univ ×ˢ S)
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ d q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0) (k : ℕ) :
    ContDiffOn ℝ ∞ (jointAmplitude d v a k) (U ×ˢ Set.univ) ∧
      tsupport (jointAmplitude d v a k) ⊆ Set.univ ×ˢ S := by
  induction k with
  | zero => exact ⟨ha, hs⟩
  | succ k ih =>
    exact ⟨jointAmplitudeStep_contDiffOn hU ih.1 hv ih.2 hd hd₀,
      (tsupport_jointAmplitudeStep_subset d v _).trans ih.2⟩

theorem contDiff_slice {U : Set P} (hU : IsOpen U) {a : P × E → ℂ}
    (ha : ContDiffOn ℝ ∞ a (U ×ˢ Set.univ)) {p : P} (hp : p ∈ U) :
    ContDiff ℝ ∞ (fun ξ => a (p, ξ)) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  exact (ha.contDiffAt ((hU.prod isOpen_univ).mem_nhds ⟨hp, trivial⟩)).comp ξ
    (contDiffAt_const.prodMk contDiffAt_id)

omit [NormedSpace ℝ P] [NormedSpace ℝ E] in
theorem tsupport_slice_subset {S : Set E} (hS : IsClosed S) {a : P × E → ℂ}
    (ha : tsupport a ⊆ Set.univ ×ˢ S) (p : P) :
    tsupport (fun ξ => a (p, ξ)) ⊆ S := by
  apply closure_minimal ?_ hS
  intro ξ hξ
  exact (ha (subset_tsupport _ hξ)).2

end JointAmplitudes

theorem integral_norm_le_of_compact_support_bound
    {E : Type*} [TopologicalSpace E] [MeasurableSpace E] [BorelSpace E] [T2Space E]
    {μ : Measure E} [IsFiniteMeasureOnCompacts μ] {S : Set E} (hS : IsCompact S)
    {f : E → ℂ} (hf : Function.support f ⊆ S) {C : ℝ}
    (hC : ∀ ξ ∈ S, ‖f ξ‖ ≤ C) : (∫ ξ, ‖f ξ‖ ∂μ) ≤ C * μ.real S := by
  have heq : (∫ ξ, ‖f ξ‖ ∂μ) = ∫ ξ in S, ‖f ξ‖ ∂μ := by
    rw [← integral_indicator hS.measurableSet]
    congr 1
    ext ξ
    by_cases hξ : ξ ∈ S
    · simp [hξ]
    · have hz : f ξ = 0 := by
        by_contra hn
        exact hξ (hf hn)
      simp [hξ, hz]
  rw [heq]
  have hb := norm_setIntegral_le_of_norm_le_const_ae' (μ := μ) (s := S) (f := fun ξ => ‖f ξ‖)
    hS.measure_lt_top (Filter.Eventually.of_forall fun ξ hξ => by simpa using hC ξ hξ)
  have hn : 0 ≤ ∫ ξ in S, ‖f ξ‖ ∂μ := integral_nonneg (fun ξ => norm_nonneg (f ξ))
  simpa only [Real.norm_eq_abs, abs_of_nonneg hn] using hb

/-- Compact parameter sets give uniform constants for repeated nonstationary
phase integration. The same compact frequency support is used at every stage. -/
theorem uniform_rapid_decay_of_nonstationary_phase
    {P E : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {U K : Set P} {S : Set E} (hU : IsOpen U) (hK : IsCompact K) (hKU : K ⊆ U)
    (hS : IsCompact S) {φ : P → E → ℝ} {d : P × E → ℝ} {v : P → E} {a : E → ℂ}
    (hφc : ∀ p ∈ U, Continuous (φ p)) (hv : ContDiff ℝ ∞ v)
    (hφ : ∀ p ∈ U, ∀ ξ ∈ S, HasLineDerivAt ℝ (φ p) (d (p, ξ)) ξ (v p))
    (hd : ∀ q ∈ U ×ˢ S, ContDiffAt ℝ ∞ (fun q => (d q : ℂ)) q)
    (hd₀ : ∀ q ∈ U ×ˢ S, d q ≠ 0)
    (ha : ContDiff ℝ ∞ a) (hs : tsupport a ⊆ S) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ K, ∀ h : ℝ, 0 < h →
      ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  let A := jointAmplitude (fun q => (d q : ℂ)) v (fun q : P × E => a q.2)
  let B := fun k => quotientAmplitude (fun q => (d q : ℂ)) (A k)
  have hdn : ∀ q ∈ U ×ˢ S, (d q : ℂ) ≠ 0 := by
    intro q hq
    exact_mod_cast hd₀ q hq
  have hstart : tsupport (fun q : P × E => a q.2) ⊆ Set.univ ×ˢ S := by
    intro q hq
    exact ⟨trivial, hs (tsupport_comp_subset_preimage a continuous_snd hq)⟩
  have hA (k : ℕ) : ContDiffOn ℝ ∞ (A k) (U ×ˢ Set.univ) ∧
      tsupport (A k) ⊆ Set.univ ×ˢ S :=
    jointAmplitude_regular hU (ha.comp contDiff_snd).contDiffOn hv hstart hd hdn k
  have hB (k : ℕ) : ContDiffOn ℝ ∞ (B k) (U ×ˢ Set.univ) ∧
      tsupport (B k) ⊆ Set.univ ×ˢ S :=
    ⟨joint_quotient_contDiffOn hU (hA k).1 (hA k).2 hd hdn,
      (tsupport_quotientAmplitude_subset _ _).trans (hA k).2⟩
  have hcont : ContinuousOn (A N) (K ×ˢ S) :=
    (hA N).1.continuousOn.mono (fun q hq => ⟨hKU hq.1, trivial⟩)
  obtain ⟨C, hCp, hC⟩ := ((hK.prod hS).image_of_continuousOn hcont).isBounded.exists_pos_norm_le
  refine ⟨C * μ.real S, mul_nonneg hCp.le ENNReal.toReal_nonneg, ?_⟩
  intro p hp h hh
  have hpU := hKU hp
  have hslice (k : ℕ) : tsupport (fun ξ => A k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hA k).2 p
  have hbslice (k : ℕ) : tsupport (fun ξ => B k (p, ξ)) ⊆ S :=
    tsupport_slice_subset hS.isClosed (hB k).2 p
  have hdecay : ‖∫ ξ, oscillation (φ p) h ξ * a ξ ∂μ‖ ≤
      h ^ N * ∫ ξ, ‖A N (p, ξ)‖ ∂μ := by
    apply norm_integral_oscillation_mul_le (a := fun k ξ => A k (p, ξ))
      (b := fun k ξ => B k (p, ξ)) (d := fun ξ => d (p, ξ)) hh (v p) N
    · intro k _ ξ hξ
      exact hφ p hpU ξ (hbslice k hξ)
    · intro k _ ξ
      have hdiff := ((hB k).1.contDiffAt
        ((hU.prod isOpen_univ).mem_nhds (show (p, ξ) ∈ U ×ˢ Set.univ from ⟨hpU, trivial⟩))).differentiableAt (by simp)
      simpa [HasLineDerivAt, A, jointAmplitude, jointAmplitudeStep] using
        hdiff.hasFDerivAt.hasLineDerivAt (0, v p)
    · intro k _ ξ
      dsimp [B, quotientAmplitude]
      by_cases hξ : ξ ∈ S
      · field_simp [hdn (p, ξ) ⟨hpU, hξ⟩]
      · have hz : A k (p, ξ) = 0 := image_eq_zero_of_notMem_tsupport
          (fun hmem => hξ ((hA k).2 hmem).2)
        simp [hz]
    · intro k _
      have hsa : HasCompactSupport (fun ξ => A k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hA k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsa.mul_left
    · intro k _
      have hsb : HasCompactSupport (fun ξ => B k (p, ξ)) :=
        hS.of_isClosed_subset (isClosed_tsupport _) (hbslice k)
      exact ((continuous_oscillation (hφc p hpU) h).mul
        (contDiff_slice hU (hB k).1 hpU).continuous).integrable_of_hasCompactSupport
        hsb.mul_left
  apply hdecay.trans
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hh.le N)
  apply integral_norm_le_of_compact_support_bound hS
    (subset_trans (subset_tsupport _) (hslice N))
  intro ξ hξ
  exact hC _ ⟨(p, ξ), ⟨hp, hξ⟩, rfl⟩

section WaveParameters

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def waveParameterDomain : Set (E × ℝ) :=
  {p | (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10}

def waveParameterCompact : Set (E × ℝ) :=
  Metric.sphere 0 1 ×ˢ Set.Icc 0 ((2 : ℝ) / 3)

noncomputable def jointWaveSlope (q : (E × ℝ) × E) : ℝ :=
  ‖q.1.1‖ ^ 2 - q.1.2 * (⟪q.2, q.1.1⟫ / ‖q.2‖)

omit [InnerProductSpace ℝ E] in
theorem isOpen_waveParameterDomain : IsOpen (waveParameterDomain (E := E)) := by
  apply (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
  exact isOpen_lt (continuous_abs.comp continuous_snd) continuous_const

omit [InnerProductSpace ℝ E] in
theorem waveParameterCompact_subset_domain :
    waveParameterCompact (E := E) ⊆ waveParameterDomain := by
  intro p hp
  have hn : ‖p.1‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.1
  change (3 : ℝ) / 4 < ‖p.1‖ ∧ |p.2| < (7 : ℝ) / 10
  rw [hn, abs_of_nonneg hp.2.1]
  constructor <;> linarith [hp.2.2]

theorem jointWaveSlope_pos {p : E × ℝ} (hp : p ∈ waveParameterDomain) (ξ : E) :
    0 < jointWaveSlope (p, ξ) := by
  have hr : |⟪ξ, p.1⟫ / ‖ξ‖| ≤ ‖p.1‖ := by
    by_cases hz : ξ = 0
    · simp [hz]
    · rw [abs_div, abs_of_pos (norm_pos_iff.mpr hz)]
      apply (div_le_iff₀ (norm_pos_iff.mpr hz)).mpr
      simpa only [mul_comm] using abs_real_inner_le_norm ξ p.1
  have hm := mul_le_mul_of_nonneg_left hr (abs_nonneg p.2)
  have ht : p.2 * (⟪ξ, p.1⟫ / ‖ξ‖) ≤ |p.2| * ‖p.1‖ := by
    calc
      _ ≤ |p.2 * (⟪ξ, p.1⟫ / ‖ξ‖)| := le_abs_self _
      _ ≤ _ := by simpa only [abs_mul] using hm
  have hn : 0 < ‖p.1‖ := by have := hp.1; linarith
  have hd : |p.2| < ‖p.1‖ := by have := hp.1; have := hp.2; linarith
  have hprod := mul_lt_mul_of_pos_right hd hn
  dsimp [jointWaveSlope]
  nlinarith

theorem jointWaveSlope_contDiffAt {q : (E × ℝ) × E} (hq : q.2 ≠ 0) :
    ContDiffAt ℝ ∞ (fun q => (jointWaveSlope q : ℂ)) q := by
  have hw : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.1) q := contDiffAt_fst.fst
  have ht : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.1.2) q := contDiffAt_fst.snd
  have hξ : ContDiffAt ℝ ∞ (fun q : (E × ℝ) × E => q.2) q := contDiffAt_snd
  have hn := (contDiffAt_norm ℝ hq).comp q hξ
  have hs : ContDiffAt ℝ ∞ jointWaveSlope q :=
    (hw.norm_sq ℝ).sub (ht.mul ((hξ.inner ℝ hw).div hn (norm_ne_zero_iff.mpr hq)))
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp q hs

theorem uniform_normalized_wave_decay [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (omega : E) (t : ℝ), ‖omega‖ = 1 → 0 ≤ t → t ≤ (2 : ℝ) / 3 →
      ∀ h : ℝ, 0 < h →
        ‖∫ ξ, oscillation (euclideanWavePhase omega t) h ξ * a ξ ∂μ‖ ≤ h ^ N * C := by
  have hk : IsCompact (waveParameterCompact (E := E)) :=
    (isCompact_sphere 0 1).prod isCompact_Icc
  obtain ⟨C, hC, hb⟩ := uniform_rapid_decay_of_nonstationary_phase
    (μ := μ) (φ := fun p => euclideanWavePhase p.1 p.2) (d := jointWaveSlope)
    (v := fun p : E × ℝ => p.1) isOpen_waveParameterDomain hk
    waveParameterCompact_subset_domain hs
    (by intro p _; unfold euclideanWavePhase; fun_prop) contDiff_fst
    (by
      intro p _ ξ hξ
      have hξ₀ : ξ ≠ 0 := by intro hz; exact hzero (hz ▸ hξ)
      simpa only [jointWaveSlope, real_inner_self_eq_norm_sq] using
        hasLineDerivAt_euclideanWavePhase p.1 ξ p.1 p.2 hξ₀)
    (by
      intro q hq
      apply jointWaveSlope_contDiffAt
      intro hz
      exact hzero (hz ▸ hq.2))
    (by intro q hq; exact (jointWaveSlope_pos hq.1 q.2).ne') ha (Set.Subset.refl _) N
  refine ⟨C, hC, ?_⟩
  intro omega t homega ht₀ ht₁ h hh
  apply hb (omega, t) ?_ h hh
  exact ⟨by simpa [Metric.mem_sphere, dist_zero_right] using homega, ht₀, ht₁⟩

/-- Uniform off-cone decay, before inserting the semiclassical kernel's
Jacobian prefactor. The constant is independent of `X`, `T`, and `h`. -/
theorem uniform_wave_integral_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ ≤ (h / ‖X‖) ^ N * C := by
  obtain ⟨C, hC, hb⟩ := uniform_normalized_wave_decay (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  let omega : E := ‖X‖⁻¹ • X
  let t : ℝ := T / ‖X‖
  have homega : ‖omega‖ = 1 := by
    simp only [omega, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
    exact inv_mul_cancel₀ hr.ne'
  have ht₀ : 0 ≤ t := div_nonneg hT₀ hr.le
  have ht₁ : t ≤ (2 : ℝ) / 3 := by
    apply (div_le_iff₀ hr).mpr
    nlinarith
  have heq (ξ : E) : oscillation (euclideanWavePhase omega t) (h / ‖X‖) ξ =
      oscillation (euclideanWavePhase X T) h ξ := by
    have hp : euclideanWavePhase omega t ξ / (h / ‖X‖) = euclideanWavePhase X T ξ / h := by
      simp only [euclideanWavePhase, omega, t, real_inner_smul_left]
      field_simp
    simp only [oscillation, hp]
  simpa only [heq] using hb omega t homega ht₀ ht₁ (h / ‖X‖) (div_pos hh hr)

/-- The rescaled Euclidean kernel, with the Fourier normalization absorbed
into the amplitude. -/
noncomputable def semiclassicalWaveKernel [MeasurableSpace E]
    (μ : Measure E) (a : E → ℂ) (h T : ℝ) (X : E) : ℂ :=
  ((h : ℂ) ^ Module.finrank ℝ E)⁻¹ *
    ∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ

/-- The full uniform off-cone kernel estimate, in the equivalent decay weight
`(1 + ‖X‖)⁻ᴺ`. This includes the dimension-dependent Jacobian `h⁻ⁿ`. -/
theorem semiclassicalWaveKernel_off_cone [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [Measure.IsAddHaarMeasure μ]
    {a : E → ℂ} (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : E) (T h : ℝ), 3 ≤ ‖X‖ → 0 ≤ T → T ≤ 2 → 0 < h →
      ‖semiclassicalWaveKernel μ a h T X‖ ≤ C * h ^ N / (1 + ‖X‖) ^ N := by
  let n := Module.finrank ℝ E
  obtain ⟨C, hC, hb⟩ := uniform_wave_integral_off_cone (μ := μ) ha hzero hs (N + n)
  refine ⟨C * 2 ^ N, mul_nonneg hC (by positivity), ?_⟩
  intro X T h hX hT₀ hT₁ hh
  have hr : 0 < ‖X‖ := by linarith
  have hr₁ : 1 ≤ ‖X‖ := by linarith
  have hbase : 1 + ‖X‖ ≤ 2 * ‖X‖ := by linarith
  have hpowers : (1 + ‖X‖) ^ N ≤ 2 ^ N * ‖X‖ ^ (N + n) := by
    calc
      _ ≤ (2 * ‖X‖) ^ N := pow_le_pow_left₀ (by positivity) hbase N
      _ = 2 ^ N * ‖X‖ ^ N := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr₁ (Nat.le_add_right N n)) (by positivity)
  calc
    ‖semiclassicalWaveKernel μ a h T X‖ =
        (h ^ n)⁻¹ * ‖∫ ξ, oscillation (euclideanWavePhase X T) h ξ * a ξ ∂μ‖ := by
      simp only [semiclassicalWaveKernel, n, norm_mul, norm_inv, norm_pow,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hh]
    _ ≤ (h ^ n)⁻¹ * ((h / ‖X‖) ^ (N + n) * C) :=
      mul_le_mul_of_nonneg_left (hb X T h hX hT₀ hT₁ hh) (by positivity)
    _ = C * h ^ N / ‖X‖ ^ (N + n) := by
      rw [div_pow, pow_add h]
      field_simp
    _ ≤ C * 2 ^ N * h ^ N / (1 + ‖X‖) ^ N := by
      apply (div_le_div_iff₀ (pow_pos hr _) (by positivity)).mpr
      convert mul_le_mul_of_nonneg_left hpowers (mul_nonneg hC (pow_nonneg hh.le N)) using 1
      ring


end WaveParameters

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Tail
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]


/-- The kernel restricted to the region separated from the wave cone. -/
noncomputable def waveTail (μ : Measure E) (a : E → ℂ) (h T : ℝ) : E → ℂ :=
  {X : E | 3 ≤ ‖X‖}.indicator (semiclassicalWaveKernel μ a h T)


/-- Spatially integrable polynomial majorant for the tail. Both its constant
and its spatial weight are independent of time and semiclassical scale. -/
theorem waveTail_uniform_majorant {a : E → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : E) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (T h : ℝ), 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      ∀ X, ‖waveTail μ a h T X‖ ≤
        C * h ^ N * (1 + ‖X‖) ^ (-(Module.finrank ℝ E + 1 : ℝ)) := by
  let d := Module.finrank ℝ E + 1
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs (N + d)
  refine ⟨C, hC, ?_⟩
  intro T h hT₀ hT₁ hh hh₁ X
  by_cases hX : 3 ≤ ‖X‖
  · rw [waveTail, Set.indicator_of_mem (show X ∈ {X : E | 3 ≤ ‖X‖} from hX)]
    have hw : 1 ≤ 1 + ‖X‖ := by linarith [norm_nonneg X]
    have hp : h ^ (N + d) ≤ h ^ N := by
      rw [pow_add]
      exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
    have hwp : (1 + ‖X‖) ^ d ≤ (1 + ‖X‖) ^ (N + d) :=
      pow_le_pow_right₀ hw (Nat.le_add_left d N)
    calc
      _ ≤ C * h ^ (N + d) / (1 + ‖X‖) ^ (N + d) := hb X T h hX hT₀ hT₁ hh
      _ ≤ C * h ^ N / (1 + ‖X‖) ^ d := by
        apply div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le _))
          (mul_le_mul_of_nonneg_left hp hC) (by positivity) hwp
      _ = _ := by
        rw [Real.rpow_neg (by positivity), ← Nat.cast_one, ← Nat.cast_add,
          Real.rpow_natCast]
        rfl
  · simp only [waveTail, Set.indicator_of_notMem (show X ∉ {X : E | 3 ≤ ‖X‖} from hX), norm_zero]
    positivity


end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Young
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal NNReal

/-- Hölder's inequality against the constant function, with no finiteness
assumption on the measure or integral. -/
theorem lintegral_rpow_le_mass_mul {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {f : α → ℝ≥0∞} (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, f x ∂ν) ^ p ≤ ν Set.univ ^ (p - 1) * ∫⁻ x, f x ^ p ∂ν := by
  have hp₀ : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hi : 0 ≤ 1 / p := by positivity
  have hi₁ : 0 ≤ 1 - 1 / p := by
    have : 1 / p ≤ 1 := (div_le_one hp₀).mpr hp
    linarith
  have hhold := ENNReal.lintegral_mul_norm_pow_le
    (μ := ν) (f := fun x => f x ^ p) (g := fun _ => 1)
    (hf.pow_const p).aemeasurable measurable_const.aemeasurable
    hi hi₁ (by ring)
  simp only [← ENNReal.rpow_mul, mul_one_div_cancel hp₀.ne', ENNReal.rpow_one,
    ENNReal.one_rpow, mul_one, lintegral_const] at hhold
  have hpow := ENNReal.rpow_le_rpow hhold hp₀.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp₀.le, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul] at hpow
  have hi_id : 1 / p * p = 1 := by field_simp
  have hi_id' : (1 - 1 / p) * p = p - 1 := by field_simp
  simpa only [hi_id, hi_id', ENNReal.rpow_one, one_mul, mul_comm] using hpow

/-- Weighted Hölder in a form suited to convolution. -/
theorem lintegral_weighted_rpow_le {α : Type*} [MeasurableSpace α]
    {ν : Measure α} {k f : α → ℝ≥0∞} (hk : Measurable k) (hf : Measurable f)
    {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, k x * f x ∂ν) ^ p ≤
      (∫⁻ x, k x ∂ν) ^ (p - 1) * ∫⁻ x, k x * f x ^ p ∂ν := by
  have hb := lintegral_rpow_le_mass_mul (ν := ν.withDensity k) hf hp
  simpa only [lintegral_withDensity_eq_lintegral_mul _ hk hf,
    lintegral_withDensity_eq_lintegral_mul _ hk (hf.pow_const p),
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, Pi.mul_apply] using hb

section Convolution

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]
  [MeasurableAdd₂ G] [MeasurableNeg G]
  {μ : Measure G} [SFinite μ] [μ.IsAddRightInvariant]

/-- Young's inequality for the nonnegative convolution, before taking the
`p`-th root. It allows infinite integrals. -/
theorem lintegral_convolution_rpow_le {k f : G → ℝ≥0∞}
    (hk : Measurable k) (hf : Measurable f) {p : ℝ} (hp : 1 ≤ p) :
    (∫⁻ x, (∫⁻ y, k y * f (x - y) ∂μ) ^ p ∂μ) ≤
      (∫⁻ y, k y ∂μ) ^ p * ∫⁻ x, f x ^ p ∂μ := by
  calc
    _ ≤ ∫⁻ x, (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, k y * f (x - y) ^ p ∂μ) ∂μ := by
      apply lintegral_mono
      intro x
      exact lintegral_weighted_rpow_le hk (hf.comp (measurable_const.sub measurable_id)) hp
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ x, ∫⁻ y, k y * f (x - y) ^ p ∂μ ∂μ) := by
      apply lintegral_const_mul''
      fun_prop
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        (∫⁻ y, ∫⁻ x, k y * f (x - y) ^ p ∂μ ∂μ) := by
      rw [lintegral_lintegral_swap (by fun_prop)]
    _ = (∫⁻ y, k y ∂μ) ^ (p - 1) *
        ((∫⁻ y, k y ∂μ) * ∫⁻ x, f x ^ p ∂μ) := by
      congr 1
      have hid (y : G) : (∫⁻ x, k y * f (x - y) ^ p ∂μ) =
          k y * ∫⁻ x, f x ^ p ∂μ := by
        have hm : AEMeasurable (fun x : G => f (x - y) ^ p) μ := by fun_prop
        rw [lintegral_const_mul'' (k y) hm,
          lintegral_sub_right_eq_self (fun x => f x ^ p) y]
      simp_rw [hid]
      exact lintegral_mul_const'' _ hk.aemeasurable
    _ = _ := by
      rw [← mul_assoc]
      congr 1
      calc
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1) * (∫⁻ y, k y ∂μ) ^ (1 : ℝ) := by
          rw [ENNReal.rpow_one]
        _ = (∫⁻ y, k y ∂μ) ^ (p - 1 + 1) :=
          (ENNReal.rpow_add_of_nonneg _ _ (sub_nonneg.mpr hp) zero_le_one).symm
        _ = _ := by congr 1; ring









end Convolution

section WaveTail

open scoped ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]



end WaveTail

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Spacetime
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

/-- On a probability parameter space, a uniform bound for the spatial
`Lᵖ` norm is also a bound for the product-space `Lᵖ` norm. -/
theorem eLpNorm_prod_le_of_slice_bound {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {ν : Measure A} {μ : Measure B} [SFinite ν] [SFinite μ]
    (hmass : ν Set.univ = 1) {F : A × B → ℂ}
    (hF : AEStronglyMeasurable F (ν.prod μ)) {p : ℝ≥0∞}
    (hp₀ : p ≠ 0) (hp_top : p ≠ ∞) {C : ℝ≥0∞}
    (hb : ∀ᵐ t ∂ν, eLpNorm (fun x => F (t, x)) p μ ≤ C) :
    eLpNorm F p (ν.prod μ) ≤ C := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp₀ hp_top
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top,
    lintegral_prod _ (hF.enorm.pow_const p.toReal)]
  have hs : (∫⁻ t, ∫⁻ x, ‖F (t, x)‖ₑ ^ p.toReal ∂μ ∂ν) ≤ C ^ p.toReal := by
    calc
      _ ≤ ∫⁻ _t, C ^ p.toReal ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [hb, hF.prodMk_left] with t ht htm
        rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp₀ hp_top] at ht
        have htp := ENNReal.rpow_le_rpow ht hpr.le
        simpa only [← ENNReal.rpow_mul, one_div_mul_cancel hpr.ne', ENNReal.rpow_one] using htp
      _ = _ := by rw [lintegral_const, hmass, mul_one]
  have hsp := ENNReal.rpow_le_rpow hs (show 0 ≤ 1 / p.toReal by positivity)
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel hpr.ne', ENNReal.rpow_one] using hsp

section WaveTail

open scoped ContDiff RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

omit [FiniteDimensional ℝ E] in
theorem continuous_semiclassicalWaveKernel_spacetime {a : E → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Continuous (fun q : ℝ × E => semiclassicalWaveKernel μ a h q.1 q.2) := by
  apply continuous_const.mul
  apply continuous_of_dominated (bound := fun ξ => ‖a ξ‖)
  · intro q
    apply Continuous.aestronglyMeasurable
    exact (continuous_oscillation (by unfold euclideanWavePhase; fun_prop) h).mul ha
  · intro q
    exact Filter.Eventually.of_forall fun ξ => by simp [norm_oscillation]
  · exact (ha.integrable_of_hasCompactSupport hs).norm
  · apply Filter.Eventually.of_forall
    intro ξ
    unfold oscillation euclideanWavePhase
    fun_prop





end WaveTail

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Periodization
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

/-- The standard integer lattice, realized as a discrete submodule of
Euclidean space so that lattice summation uses its Euclidean norm. -/
noncomputable def integerLattice (n : ℕ) : Submodule ℤ (EuclideanSpace ℝ (Fin n)) :=
  Submodule.span ℤ (Set.range (EuclideanSpace.basisFun (Fin n) ℝ).toBasis)

instance (n : ℕ) : DiscreteTopology (integerLattice n) := by
  unfold integerLattice
  infer_instance

instance (n : ℕ) : IsZLattice ℝ (integerLattice n) := by
  unfold integerLattice
  infer_instance

theorem integerLattice_coordinate {n : ℕ} (k : integerLattice n) (i : Fin n) :
    ∃ m : ℤ, (m : ℝ) = (k : EuclideanSpace ℝ (Fin n)) i := by
  have hi := ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ
    (k : EuclideanSpace ℝ (Fin n))).mp k.property i
  simpa using hi

theorem integerLattice_norm_ge_one {n : ℕ} {k : integerLattice n} (hk : k ≠ 0) :
    1 ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
  have hex : ∃ i, (k : EuclideanSpace ℝ (Fin n)) i ≠ 0 := by
    by_contra! h
    apply hk
    apply Subtype.ext
    ext i
    exact h i
  obtain ⟨i, hi⟩ := hex
  obtain ⟨m, hm⟩ := integerLattice_coordinate k i
  have hm₀ : m ≠ 0 := by intro hz; apply hi; simpa [hz] using hm.symm
  have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : 0 < |m| := abs_pos.mpr hm₀
    exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
  calc
    (1 : ℝ) ≤ |(k : EuclideanSpace ℝ (Fin n)) i| := hm ▸ hm₁
    _ ≤ ‖(k : EuclideanSpace ℝ (Fin n))‖ := by
      simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le (k : EuclideanSpace ℝ (Fin n)) i

theorem euclidean_norm_le_of_coordinate_abs_le {n : ℕ}
    {x y : EuclideanSpace ℝ (Fin n)} (h : ∀ i, |x i| ≤ |y i|) : ‖x‖ ≤ ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg x) (norm_nonneg y)).mp
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
  apply Finset.sum_le_sum
  intro i _
  simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg (x i)) (abs_nonneg (y i))).mpr (h i)

/-- The exact separated-copy geometry in the source: coordinate displacement
at most `5.5` and lattice period `100` yield a factor `94.5`. -/
theorem periodization_separation {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) (k : integerLattice n) :
    (189 : ℝ) / 2 * ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
      ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have hc : ∀ i, |(((189 : ℝ) / 2) • (k : EuclideanSpace ℝ (Fin n))) i| ≤
      |(z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))) i| := by
    intro i
    obtain ⟨m, hm⟩ := integerLattice_coordinate k i
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, ← hm, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)]
    by_cases hm₀ : m = 0
    · simp [hm₀]
    · have hm₁ : (1 : ℝ) ≤ |(m : ℝ)| := by
        have : 0 < |m| := abs_pos.mpr hm₀
        exact_mod_cast (show (1 : ℤ) ≤ |m| by omega)
      have ht : 100 * |(m : ℝ)| ≤ |z i + 100 * (m : ℝ)| + |z i| := by
        calc
          _ = |(z i + 100 * (m : ℝ)) - z i| := by
            rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 100)]
          _ ≤ _ := abs_sub _ _
      linarith [hz i]
  have hb := euclidean_norm_le_of_coordinate_abs_le hc
  simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 189 / 2)] using hb

/-- All nontrivial lattice copies are outside the wave cone. -/
theorem periodization_off_cone {n : ℕ} (z : EuclideanSpace ℝ (Fin n))
    (hz : ∀ i, |z i| ≤ (11 : ℝ) / 2) {k : integerLattice n} (hk : k ≠ 0) :
    3 ≤ ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by
  have h₁ := integerLattice_norm_ge_one hk
  have h₂ := periodization_separation z hz k
  linarith

/-- The nonzero translated kernels in the periodization remainder. -/
noncomputable def periodizationRemainderTerm {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) (k : integerLattice n) : ℂ :=
  if k = 0 then 0 else semiclassicalWaveKernel μ a h T (z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))

noncomputable def periodizationRemainder {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (z : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∑' k : integerLattice n, periodizationRemainderTerm μ a h T z k

/-- Absolute convergence of the nonzero-copy series and its uniform rapid
decay. The constant is independent of displacement, time, and scale. -/
theorem periodizationRemainder_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (z : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
      (∀ i, |z i| ≤ (11 : ℝ) / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
      Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) ∧
      ‖periodizationRemainder μ a h T z‖ ≤ C * h ^ N := by
  let d := Module.finrank ℤ (integerLattice n) + 1
  let M := N + d
  let w : integerLattice n → ℝ := fun k => ‖k‖⁻¹ ^ M
  have hw : Summable w := ZLattice.summable_norm_pow_inv (integerLattice n) M (by dsimp [M, d]; omega)
  obtain ⟨C, hC, hb⟩ := semiclassicalWaveKernel_off_cone (μ := μ) ha hzero hs M
  refine ⟨C * ∑' k, w k, mul_nonneg hC (tsum_nonneg fun k => by positivity), ?_⟩
  intro z T h hz hT₀ hT₁ hh hh₁
  have hbound (k : integerLattice n) :
      ‖periodizationRemainderTerm μ a h T z k‖ ≤ (C * h ^ N) * w k := by
    by_cases hk : k = 0
    · simp only [periodizationRemainderTerm, if_pos hk, norm_zero]
      positivity
    · simp only [periodizationRemainderTerm, if_neg hk]
      have hk₁ := integerLattice_norm_ge_one hk
      have hk₀ : 0 < ‖(k : EuclideanSpace ℝ (Fin n))‖ := lt_of_lt_of_le zero_lt_one hk₁
      have hr := periodization_separation z hz k
      have hr' : ‖(k : EuclideanSpace ℝ (Fin n))‖ ≤
          1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖ := by linarith
      have hp : h ^ M ≤ h ^ N := by
        dsimp [M]
        rw [pow_add]
        exact mul_le_of_le_one_right (pow_nonneg hh.le N) (pow_le_one₀ hh.le hh₁)
      calc
        _ ≤ C * h ^ M / (1 + ‖z + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n))‖) ^ M :=
          hb _ T h (periodization_off_cone z hz hk) hT₀ hT₁ hh
        _ ≤ C * h ^ N / ‖(k : EuclideanSpace ℝ (Fin n))‖ ^ M :=
          div_le_div₀ (mul_nonneg hC (pow_nonneg hh.le N))
            (mul_le_mul_of_nonneg_left hp hC) (pow_pos hk₀ M)
            (pow_le_pow_left₀ hk₀.le hr' M)
        _ = _ := by simp only [w, div_eq_mul_inv, inv_pow, Submodule.norm_coe]
  have hsbound := hw.mul_left (C * h ^ N)
  have hsnorm : Summable (fun k : integerLattice n => ‖periodizationRemainderTerm μ a h T z k‖) :=
    hsbound.of_nonneg_of_le (fun k => norm_nonneg _) hbound
  refine ⟨hsnorm, ?_⟩
  have hsum := hsnorm.of_norm.hasSum.norm_le_of_bounded hsbound.hasSum hbound
  simpa only [periodizationRemainder, tsum_mul_left, mul_assoc, mul_left_comm, mul_comm] using hsum

theorem measurable_periodizationRemainder_spacetime {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationRemainder μ a h q.1 q.2) := by
  apply Measurable.tsum
  intro k
  by_cases hk : k = 0
  · simp only [periodizationRemainderTerm, if_pos hk]
    fun_prop
  · simp only [periodizationRemainderTerm, if_neg hk]
    apply Continuous.measurable
    have hmap : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        (q.1, q.2 + (100 : ℝ) • (k : EuclideanSpace ℝ (Fin n)))) :=
      continuous_fst.prodMk (continuous_snd.add continuous_const)
    have hc : Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        semiclassicalWaveKernel μ a h q.1 q.2) :=
      continuous_semiclassicalWaveKernel_spacetime (E := EuclideanSpace ℝ (Fin n))
        (μ := μ) ha hs h
    convert hc.comp hmap using 1
    rfl

/-- The centered cube with coordinate radius `r`. -/
def coordinateCube (n : ℕ) (r : ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i, |x i| ≤ r}

theorem coordinateCube_displacement {n : ℕ} {X Y : EuclideanSpace ℝ (Fin n)}
    (hX : X ∈ coordinateCube n (1 / 2)) (hY : Y ∈ coordinateCube n 5) :
    ∀ i, |(X - Y) i| ≤ (11 : ℝ) / 2 := by
  intro i
  calc
    _ ≤ |X i| + |Y i| := abs_sub _ _
    _ ≤ _ := by linarith [hX i, hY i]

/-- Action of the nonzero periodized copies on an input localized to `10Q`. -/
noncomputable def periodizationError {n : ℕ}
    (μ : Measure (EuclideanSpace ℝ (Fin n))) (a f : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (X : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ Y, periodizationRemainder μ a h T (X - Y) * f Y ∂μ

/-- The source's pointwise periodization error estimate on `Q`, with the
integrability of its defining integral included. -/
theorem periodizationError_bound {n : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (X : EuclideanSpace ℝ (Fin n)) (T h : ℝ),
        X ∈ coordinateCube n (1 / 2) → 0 ≤ T → T ≤ 2 → 0 < h → h ≤ 1 →
        Integrable (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ ∧
        ‖periodizationError μ a f h T X‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
  obtain ⟨C, hC, hb⟩ := periodizationRemainder_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport X T h hX hT₀ hT₁ hh hh₁
  have hpoint : ∀ᵐ Y ∂μ, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ≤
      C * h ^ N * ‖f Y‖ := by
    filter_upwards [hsupport] with Y hY
    by_cases hfY : f Y = 0
    · simp [hfY]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right
        (hb (X - Y) T h (coordinateCube_displacement hX (hY hfY)) hT₀ hT₁ hh hh₁).2
        (norm_nonneg _)
  have hmeas : AEStronglyMeasurable
      (fun Y => periodizationRemainder μ a h T (X - Y) * f Y) μ :=
    (((measurable_periodizationRemainder_spacetime ha.continuous hs h).comp
      (measurable_const.prodMk (measurable_const.sub measurable_id))).aestronglyMeasurable).mul
      hf.aestronglyMeasurable
  have hint := (hf.norm.const_mul (C * h ^ N)).mono' hmeas hpoint
  refine ⟨hint, ?_⟩
  calc
    _ ≤ ∫ Y, ‖periodizationRemainder μ a h T (X - Y) * f Y‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ Y, C * h ^ N * ‖f Y‖ ∂μ := integral_mono_ae hint.norm (hf.norm.const_mul _) hpoint
    _ = _ := integral_const_mul _ _

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Local
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff ENNReal

theorem isCompact_coordinateCube (n : ℕ) (r : ℝ) : IsCompact (coordinateCube n r) := by
  have heq : coordinateCube n r =
      WithLp.toLp 2 '' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    constructor
    · intro hx
      refine ⟨WithLp.ofLp x, ⟨?_, ?_⟩, rfl⟩
      · intro i; exact (abs_le.mp (hx i)).1
      · intro i; exact (abs_le.mp (hx i)).2
    · rintro ⟨y, hy, rfl⟩ i
      exact abs_le.mpr ⟨hy.1 i, hy.2 i⟩
  rw [heq]
  exact isCompact_Icc.image (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ))

theorem measurableSet_coordinateCube (n : ℕ) (r : ℝ) : MeasurableSet (coordinateCube n r) :=
  (isCompact_coordinateCube n r).isClosed.measurableSet

theorem volume_coordinateCube (n : ℕ) (r : ℝ) :
    volume (coordinateCube n r) = ENNReal.ofReal (2 * r) ^ n := by
  have heq : coordinateCube n r =
      WithLp.ofLp ⁻¹' Set.Icc (fun _ : Fin n => -r) (fun _ => r) := by
    ext x
    simp only [coordinateCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_Icc,
      Pi.le_def, abs_le, forall_and]
  rw [heq, (PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableSet_Icc.nullMeasurableSet]
  simp [Real.volume_Icc_pi, sub_neg_eq_add, two_mul]

theorem one_sub_inv_toReal_nonneg {p : ℝ≥0∞} (hp : 1 ≤ p) :
    0 ≤ 1 - 1 / p.toReal := by
  by_cases hp_top : p = ⊤
  · simp [hp_top]
  · have hpr : 1 ≤ p.toReal := by
      simpa only [ENNReal.toReal_one] using
        (ENNReal.toReal_le_toReal ENNReal.one_ne_top hp_top).mpr hp
    exact sub_nonneg.mpr ((div_le_one (by linarith)).mpr hpr)

theorem eLpNorm_eq_restrict_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hf : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) (p : ℝ≥0∞) :
    eLpNorm f p μ = eLpNorm f p (μ.restrict s) := by
  rw [← eLpNorm_indicator_eq_eLpNorm_restrict hs]
  apply eLpNorm_congr_ae
  filter_upwards [hf] with x hx
  by_cases hxs : x ∈ s
  · simp [hxs]
  · have hz : f x = 0 := by by_contra h; exact hxs (hx h)
    simp [hxs, hz]

theorem integrable_of_memLp_of_ae_support {α F : Type*} [MeasurableSpace α]
    [NormedAddCommGroup F] {μ : Measure α} {f : α → F} {s : Set α}
    (hs : MeasurableSet s) (hμs : μ s < ⊤) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hf : MemLp f p μ) (hsupport : ∀ᵐ x ∂μ, f x ≠ 0 → x ∈ s) :
    Integrable f μ := by
  apply memLp_one_iff_integrable.mp
  refine ⟨hf.aestronglyMeasurable, ?_⟩
  rw [eLpNorm_eq_restrict_of_ae_support hs hsupport 1]
  apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict).trans_lt
  apply ENNReal.mul_lt_top (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  apply ENNReal.rpow_lt_top_of_nonneg
  · simpa using one_sub_inv_toReal_nonneg hp
  · simpa using hμs.ne

section Periodization

variable {n : ℕ} {μ : Measure (EuclideanSpace ℝ (Fin n))} [μ.IsAddHaarMeasure]

theorem stronglyMeasurable_periodizationError_spacetime
    {a f : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : Continuous a) (hs : HasCompactSupport a) (h : ℝ)
    (hf : AEStronglyMeasurable f μ) :
    StronglyMeasurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) := by
  have hm : StronglyMeasurable (fun q : (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      periodizationRemainder μ a h q.1.1 (q.1.2 - q.2) * hf.mk f q.2) := by
    apply Measurable.stronglyMeasurable
    exact ((measurable_periodizationRemainder_spacetime ha hs h).comp
      ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
      (hf.stronglyMeasurable_mk.measurable.comp measurable_snd)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      periodizationError μ a f h q.1 q.2) =
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        ∫ Y, periodizationRemainder μ a h q.1 (q.2 - Y) * hf.mk f Y ∂μ) := by
    funext q
    apply integral_congr_ae
    filter_upwards [hf.ae_eq_mk] with Y hY
    rw [hY]
  rw [heq]
  exact hm.integral_prod_right'

/-- The local space-time measure on the unit cube and time interval `[1,2]`. -/
noncomputable def localSpacetimeMeasure
    (μ : Measure (EuclideanSpace ℝ (Fin n))) : Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (μ.restrict (coordinateCube n (1 / 2)))

/-- The periodized-copy error has a rapidly decaying local space-time norm.
The two explicit finite-volume factors are precisely the Hölder loss from
`10Q` and the constant-function norm on `Q`. -/
theorem periodizationError_local_eLpNorm_bound
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ),
      Integrable f μ → (∀ᵐ Y ∂μ, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ (p : ℝ≥0∞), 1 ≤ p → ∀ h : ℝ, 0 < h → h ≤ 1 →
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError μ a f h q.1 q.2)
          p (localSpacetimeMeasure μ) ≤
          μ (coordinateCube n (1 / 2)) ^ p.toReal⁻¹ *
            ENNReal.ofReal (C * h ^ N) *
            (eLpNorm f p μ * μ (coordinateCube n 5) ^ (1 - 1 / p.toReal)) := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := μ) ha hzero hs N
  refine ⟨C, hC, ?_⟩
  intro f hf hsupport p hp h hh hh₁
  have hpoint : ∀ᵐ q ∂localSpacetimeMeasure μ,
      ‖periodizationError μ a f h q.1 q.2‖ ≤ C * h ^ N * ∫ Y, ‖f Y‖ ∂μ := by
    have ht := ae_restrict_mem (μ := volume) (s := Set.Icc (1 : ℝ) 2) measurableSet_Icc
    have hx := ae_restrict_mem (μ := μ) (s := coordinateCube n (1 / 2)) (measurableSet_coordinateCube _ _)
    have hboth : ∀ᵐ q ∂localSpacetimeMeasure μ,
        q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
      (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
        (ht.mono fun T hT => hx.mono fun X hX => ⟨hT, hX⟩)
    filter_upwards [hboth] with q hq
    exact (hb f hf hsupport q.2 q.1 h hq.2 (by linarith [hq.1.1]) hq.1.2 hh hh₁).2
  have he := eLpNorm_le_of_ae_bound (p := p) hpoint
  have hm : localSpacetimeMeasure μ Set.univ = μ (coordinateCube n (1 / 2)) := by
    rw [localSpacetimeMeasure, ← Set.univ_prod_univ, Measure.prod_prod]
    norm_num [Real.volume_Icc]
  rw [hm, ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have hnorm : ENNReal.ofReal (∫ Y, ‖f Y‖ ∂μ) = eLpNorm f 1 μ := by
    have heq := (memLp_one_iff_integrable.mpr hf).eLpNorm_eq_integral_rpow_norm
      one_ne_zero ENNReal.one_ne_top
    simpa using heq.symm
  rw [hnorm] at he
  apply he.trans
  rw [← mul_assoc]
  apply mul_le_mul' le_rfl
  rw [eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport 1,
    eLpNorm_eq_restrict_of_ae_support (measurableSet_coordinateCube _ _) hsupport p]
  simpa using eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp hf.aestronglyMeasurable.restrict

end Periodization

/-- With Lebesgue normalization the unit cube has mass one. Consequently
the local periodization error is `O(h^N)` on every `Lᵖ`, uniformly in `p≥1`.
The explicit loss absorbed here is only the volume `10^n` of `10Q`. -/
theorem periodizationError_local_bound {n : ℕ}
    {a : EuclideanSpace ℝ (Fin n) → ℂ}
    (ha : ContDiff ℝ ∞ a) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport a)
    (hs : HasCompactSupport a) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : EuclideanSpace ℝ (Fin n) → ℂ) (p : ℝ≥0∞),
      1 ≤ p → MemLp f p volume →
      (∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5) →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
        MemLp (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ∧
        eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
          p (localSpacetimeMeasure volume) ≤ ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := periodizationError_local_eLpNorm_bound (μ := volume) ha hzero hs N
  refine ⟨C * 10 ^ n, mul_nonneg hC (by positivity), ?_⟩
  intro f p hp hf hsupport h hh hh₁
  have hfi : Integrable f volume := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsupport
  have he := hb f hfi hsupport p hp h hh hh₁
  norm_num [volume_coordinateCube] at he
  have hfac : ((10 : ℝ≥0∞) ^ n) ^ (1 - 1 / p.toReal) ≤ (10 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((10 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le
        · exact one_le_pow₀ (by norm_num)
        · have : 0 ≤ 1 / p.toReal := by positivity
          linarith
      _ = _ := ENNReal.rpow_one _
  have hbound : eLpNorm
      (fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume a f h q.1 q.2)
      p (localSpacetimeMeasure volume) ≤
      ENNReal.ofReal (C * 10 ^ n * h ^ N) * eLpNorm f p volume := by
    apply he.trans
    calc
      _ ≤ ENNReal.ofReal (C * h ^ N) * (eLpNorm f p volume * (10 : ℝ≥0∞) ^ n) := by
        gcongr
        simpa only [one_div] using hfac
      _ = _ := by
        rw [show C * 10 ^ n * h ^ N = (C * h ^ N) * 10 ^ n by ring,
          ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ENNReal.ofReal_pow (by norm_num)]
        norm_num [mul_assoc, mul_comm, mul_left_comm]
  exact ⟨⟨(stronglyMeasurable_periodizationError_spacetime ha.continuous hs h
        hf.aestronglyMeasurable).aestronglyMeasurable,
      hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.eLpNorm_lt_top)⟩, hbound⟩

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Periodic
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Integer frequency vectors in Euclidean coordinates. -/
def integerVector {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (k i : ℝ))

theorem integerVector_injective {n : ℕ} : Function.Injective (@integerVector n) := by
  intro k l h
  ext i
  have hi := congrArg (fun x : EuclideanSpace ℝ (Fin n) => x i) h
  change (k i : ℝ) = (l i : ℝ) at hi
  exact_mod_cast hi

theorem integerVector_mem {n : ℕ} (k : Fin n → ℤ) : integerVector k ∈ integerLattice n := by
  apply ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.mem_span_iff_repr_mem ℤ _).mpr
  intro i
  exact ⟨k i, by simp [integerVector]⟩

noncomputable def integerLatticeEquiv (n : ℕ) : (Fin n → ℤ) ≃ integerLattice n :=
  Equiv.ofBijective (fun k => ⟨integerVector k, integerVector_mem k⟩) (by
    constructor
    · intro k l h
      exact integerVector_injective (congrArg Subtype.val h)
    · intro z
      choose k hk using integerLattice_coordinate z
      refine ⟨k, ?_⟩
      apply Subtype.ext
      ext i
      exact hk i)

/-- Compact symbols meet only finitely many lattice frequencies. -/
theorem finite_support_lattice_sample {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {c : ℝ} (hc : 0 < c) :
    (Function.support (fun k : Fin n → ℤ => φ (c • integerVector k))).Finite := by
  obtain ⟨R, hR, hb⟩ := hs.isBounded.exists_pos_norm_le
  obtain ⟨N, hN⟩ := exists_nat_ge (R / c)
  apply (Set.finite_Icc (fun _ : Fin n => -(N : ℤ)) (fun _ => (N : ℤ))).subset
  intro k hk
  have hsamp : c * ‖integerVector k‖ ≤ R := by
    simpa only [norm_smul, Real.norm_eq_abs, abs_of_pos hc] using
      hb _ (subset_tsupport φ hk)
  have hnorm : ‖integerVector k‖ ≤ N := le_trans ((le_div_iff₀ hc).mpr (by nlinarith)) hN
  constructor
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).1
  · intro i
    have hi : |((k i : ℤ) : ℝ)| ≤ (N : ℝ) := by
      exact le_trans (by simpa [integerVector, Real.norm_eq_abs] using
        PiLp.norm_apply_le (integerVector k) i) hnorm
    exact_mod_cast (abs_le.mp hi).2

/-- The angular frequencies of the physical torus of side `100`. -/
noncomputable def periodicFrequency {n : ℕ} (k : Fin n → ℤ) : EuclideanSpace ℝ (Fin n) :=
  (2 * Real.pi / 100) • integerVector k

noncomputable def periodicSymbol {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (k : Fin n → ℤ) : ℂ :=
  Complex.exp (-Complex.I * ((T * ‖periodicFrequency k‖ : ℝ) : ℂ)) *
    φ (h • periodicFrequency k)

theorem finite_support_periodicSymbol {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (T : ℝ) :
    (Function.support (periodicSymbol φ h T)).Finite := by
  apply (finite_support_lattice_sample hs (show 0 < h * (2 * Real.pi / 100) by positivity)).subset
  intro k hk
  change periodicSymbol φ h T k ≠ 0 at hk
  change φ ((h * (2 * Real.pi / 100)) • integerVector k) ≠ 0
  contrapose! hk
  simp [periodicSymbol, periodicFrequency, smul_smul, hk]

/-- Kernel relative to physical Lebesgue measure on a fundamental cube of
side `100`. `UnitAddTorus` is used as the coordinate model `x/100`. -/
noncomputable def periodicKernel {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ((100 : ℂ) ^ n)⁻¹ *
    ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourier k x

/-- Frequency-localized half-wave on the physical torus of side `100`.
Fourier coefficients use probability Haar measure, cancelling the physical
volume normalization in the convolution formula. -/
noncomputable def periodicHalfWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) : ℂ :=
  ∑' k : Fin n → ℤ, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
    UnitAddTorus.mFourier k x


theorem mFourier_sub {n : ℕ} (k : Fin n → ℤ) (x y : UnitAddTorus (Fin n)) :
    UnitAddTorus.mFourier k (x - y) =
      UnitAddTorus.mFourier k x * UnitAddTorus.mFourier (-k) y := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, Pi.add_apply, Pi.neg_apply,
    fourier_apply, sub_eq_add_neg, zsmul_add, smul_neg, AddCircle.toCircle_add,
    Circle.coe_mul, neg_smul, Finset.prod_mul_distrib]

theorem norm_mFourier_apply {n : ℕ} (k : Fin n → ℤ) (x : UnitAddTorus (Fin n)) :
    ‖UnitAddTorus.mFourier k x‖ = 1 := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply,
    Circle.norm_coe, Finset.prod_const_one]

theorem integrable_mFourier_mul {n : ℕ} {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun y => UnitAddTorus.mFourier k y * f y) := by
  exact hf.bdd_mul (UnitAddTorus.mFourier k).continuous.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y => (norm_mFourier_apply k y).le)

theorem integral_mFourier_sub_mul {n : ℕ} (k : Fin n → ℤ)
    (f : UnitAddTorus (Fin n) → ℂ) (x : UnitAddTorus (Fin n)) :
    (∫ y, UnitAddTorus.mFourier k (x - y) * f y) =
      UnitAddTorus.mFourierCoeff f k * UnitAddTorus.mFourier k x := by
  simp_rw [mFourier_sub, mul_assoc]
  rw [integral_const_mul, mul_comm]
  rfl

/-- Fourier multiplication agrees with convolution by the normalized kernel. -/
theorem periodicHalfWave_eq_kernel_integral {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : UnitAddTorus (Fin n) → ℂ}
    (hf : Integrable f) (x : UnitAddTorus (Fin n)) :
    periodicHalfWave φ h T f x =
      (100 : ℂ) ^ n * ∫ y, periodicKernel φ h T (x - y) * f y := by
  classical
  let S := (finite_support_periodicSymbol hs hh T).toFinset
  have hS {k : Fin n → ℤ} (hk : k ∉ S) : periodicSymbol φ h T k = 0 := by
    simpa only [S, Set.Finite.mem_toFinset, Function.mem_support, not_not] using hk
  have hkernel (z : UnitAddTorus (Fin n)) :
      (∑' k, periodicSymbol φ h T k * UnitAddTorus.mFourier k z) =
        ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourier k z := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hop : periodicHalfWave φ h T f x =
      ∑ k ∈ S, periodicSymbol φ h T k * UnitAddTorus.mFourierCoeff f k *
        UnitAddTorus.mFourier k x := by
    apply tsum_eq_sum
    intro k hk
    simp [hS hk]
  have hint (k : Fin n → ℤ) : Integrable (fun y =>
      (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) := by
    simp_rw [mFourier_sub, mul_assoc]
    exact ((integrable_mFourier_mul hf (-k)).const_mul
      (UnitAddTorus.mFourier k x)).const_mul (periodicSymbol φ h T k)
  rw [hop]
  simp only [periodicKernel, hkernel, mul_assoc]
  rw [integral_const_mul, ← mul_assoc,
    mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum S (fun k _ => hint k)]
  apply Finset.sum_congr rfl
  intro k hk
  rw [show (fun y => (periodicSymbol φ h T k * UnitAddTorus.mFourier k (x - y)) * f y) =
      (fun y => periodicSymbol φ h T k * (UnitAddTorus.mFourier k (x - y) * f y)) by
    funext y; ring, integral_const_mul, integral_mFourier_sub_mul]

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Poisson
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open Topology
open scoped Pointwise ENNReal RealInnerProductSpace FourierTransform

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

def unitCell (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  ZSpan.fundamentalDomain (EuclideanSpace.basisFun (Fin n) ℝ).toBasis

def torusProjection {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) : UnitAddTorus (Fin n) :=
  fun i => (x i : UnitAddCircle)

theorem continuous_torusProjection {n : ℕ} : Continuous (@torusProjection n) := by
  apply continuous_pi
  intro i
  exact continuous_quotient_mk'.comp (PiLp.continuous_apply 2 _ i)

theorem torusProjection_add_integerVector {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (k : Fin n → ℤ) : torusProjection (integerVector k + x) = torusProjection x := by
  ext i
  simp [torusProjection, integerVector]

theorem integral_eq_tsum_unitCell {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) :
    (∫ x, f x) = ∑' k : Fin n → ℤ, ∫ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).integral_eq_tsum'' f hf]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

theorem lintegral_eq_tsum_unitCell {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞) :
    (∫⁻ x, f x) = ∑' k : Fin n → ℤ, ∫⁻ x in unitCell n, f (integerVector k + x) := by
  have : Countable (Submodule.span ℤ
      (Set.range ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis)).toAddSubgroup :=
    inferInstanceAs (Countable (integerLattice n))
  rw [(ZSpan.isAddFundamentalDomain'
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis volume).lintegral_eq_tsum'' f]
  exact (integerLatticeEquiv n).tsum_eq _ |>.symm

theorem integral_torus_eq_unitCell {n : ℕ} (f : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, f x) = ∫ x in unitCell n, f (torusProjection x) := by
  rw [UnitAddTorus.integral_preimage f (fun _ => 0)]
  have hbox : (volume : Measure (Fin n → ℝ)).restrict
      {x | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)} =
      volume.restrict {x | ∀ i, x i ∈ Set.Ico 0 1} := by
    have hset (s : Set ℝ) : {x : Fin n → ℝ | ∀ i, x i ∈ s} = Set.univ.pi (fun _ => s) := by
      ext x
      simp
    rw [hset, hset]
    change (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ioc 0 (0 + 1)) =
      (Measure.pi fun _ : Fin n => (volume : Measure ℝ)).restrict
        (Set.univ.pi fun _ => Set.Ico 0 1)
    simp_rw [Measure.restrict_pi_pi, zero_add, ← restrict_Ico_eq_restrict_Ioc]
  rw [hbox]
  have hpres := (PiLp.volume_preserving_ofLp (Fin n)).setIntegral_preimage_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x => f (fun i => (x i : UnitAddCircle))) {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1}
  convert hpres.symm using 1
  have hcell : unitCell n = WithLp.ofLp ⁻¹'
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ico 0 1} := by
    ext x
    simp [unitCell, ZSpan.fundamentalDomain]
  rw [hcell]
  rfl

/-- Fourier transform samples in the convention with the character `exp(-2π i k·x)`. -/
noncomputable def latticeFourierSample {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) : ℂ :=
  ∫ x, UnitAddTorus.mFourier (-k) (torusProjection x) * f x

theorem integrable_lattice_character_mul {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (k : Fin n → ℤ) :
    Integrable (fun x => UnitAddTorus.mFourier k (torusProjection x) * f x) := by
  exact hf.bdd_mul ((UnitAddTorus.mFourier k).continuous.comp
    continuous_torusProjection).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => (norm_mFourier_apply k (torusProjection x)).le)

/-- The Fourier coefficients of an integrable lattice periodization are the
Euclidean Fourier transform sampled on the dual lattice. -/
theorem mFourierCoeff_periodization {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (F : UnitAddTorus (Fin n) → ℂ)
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (m : Fin n → ℤ) : UnitAddTorus.mFourierCoeff F m = latticeFourierSample f m := by
  let g : EuclideanSpace ℝ (Fin n) → ℂ := fun x =>
    UnitAddTorus.mFourier (-m) (torusProjection x) * f x
  have hg : Integrable g := integrable_lattice_character_mul hf (-m)
  have hgshift (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
      g (integerVector k + x) = UnitAddTorus.mFourier (-m) (torusProjection x) *
        f (integerVector k + x) := by simp [g, torusProjection_add_integerVector]
  change (∫ x, UnitAddTorus.mFourier (-m) x * F x) = ∫ x, g x
  rw [integral_torus_eq_unitCell, integral_eq_tsum_unitCell hg]
  simp_rw [hF, ← tsum_mul_left, ← hgshift]
  apply integral_tsum
  · intro k
    exact (hg.aestronglyMeasurable.comp_measurePreserving
      (measurePreserving_add_left volume (integerVector k))).restrict
  · rw [← lintegral_eq_tsum_unitCell (fun x => ‖g x‖ₑ)]
    exact hg.hasFiniteIntegral.ne

/-- Multidimensional Poisson summation for an integrable function whose
periodization is continuous and whose dual-lattice samples are summable. -/
theorem poisson_of_continuous_periodization {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Integrable f)
    (F : C(UnitAddTorus (Fin n), ℂ))
    (hF : ∀ x, F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x))
    (hs : Summable (latticeFourierSample f)) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, latticeFourierSample f k *
        UnitAddTorus.mFourier k (torusProjection x) := by
  have hcoeff := mFourierCoeff_periodization hf F hF
  have heq : UnitAddTorus.mFourierCoeff F = latticeFourierSample f := funext hcoeff
  have hs' : Summable (UnitAddTorus.mFourierCoeff F) := heq ▸ hs
  rw [← hF]
  simpa only [hcoeff, smul_eq_mul] using
    (UnitAddTorus.hasSum_mFourier_series_apply_of_summable hs' (torusProjection x)).tsum_eq.symm

theorem torusProjection_surjective {n : ℕ} : Function.Surjective (@torusProjection n) := by
  intro x
  choose y hy using fun i => Quotient.exists_rep (x i)
  refine ⟨WithLp.toLp 2 y, ?_⟩
  ext i
  exact hy i

theorem isQuotientMap_torusProjection {n : ℕ} : IsQuotientMap (@torusProjection n) := by
  apply IsOpenMap.isQuotientMap _ continuous_torusProjection torusProjection_surjective
  change IsOpenMap ((Pi.map fun _ : Fin n => ((↑) : ℝ → UnitAddCircle)) ∘ WithLp.ofLp)
  exact (IsOpenMap.piMap (fun _ => QuotientAddGroup.isOpenMap_coe)
    (Filter.Eventually.of_forall fun _ => Quotient.mk''_surjective)).comp
      (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).isOpenMap

theorem torusProjection_fiber {n : ℕ} {x y : EuclideanSpace ℝ (Fin n)}
    (h : torusProjection x = torusProjection y) :
    ∃ k : Fin n → ℤ, x = integerVector k + y := by
  have hi (i : Fin n) : ∃ k : ℤ, (k : ℝ) = x i - y i := by
    have hzero : ((x i - y i : ℝ) : UnitAddCircle) = 0 := by
      simpa [torusProjection] using sub_eq_zero.mpr (congrFun h i)
    simpa only [zsmul_eq_mul, mul_one] using (AddCircle.coe_eq_zero_iff 1).mp hzero
  choose k hk using hi
  refine ⟨k, ?_⟩
  ext i
  change x i = (k i : ℝ) + y i
  linarith [hk i]

theorem integerVector_add {n : ℕ} (k l : Fin n → ℤ) :
    integerVector (k + l) = integerVector k + integerVector l := by
  ext i
  simp [integerVector]

theorem lattice_sum_periodic {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (x : EuclideanSpace ℝ (Fin n)) :
    (∑' l : Fin n → ℤ, f (integerVector l + (integerVector k + x))) =
      ∑' l : Fin n → ℤ, f (integerVector l + x) := by
  simpa only [Equiv.coe_addRight, integerVector_add, add_assoc] using
    (Equiv.addRight k).tsum_eq (fun l : Fin n → ℤ => f (integerVector l + x))

/-- Local normal convergence allows the periodized sum to descend continuously
to the torus. This is a construction, rather than an assumed periodic extension. -/
theorem exists_continuous_periodization {n : ℕ} (f : C(EuclideanSpace ℝ (Fin n), ℂ))
    (hs : ∀ K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)),
      Summable fun k : Fin n → ℤ =>
        ‖(f.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) :
    ∃ F : C(UnitAddTorus (Fin n), ℂ), ∀ x,
      F (torusProjection x) = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
  classical
  let g : C(EuclideanSpace ℝ (Fin n), ℂ) :=
    ∑' k : Fin n → ℤ, f.comp (ContinuousMap.addLeft (integerVector k))
  have hg (x : EuclideanSpace ℝ (Fin n)) :
      g x = ∑' k : Fin n → ℤ, f (integerVector k + x) := by
    exact (ContinuousMap.tsum_apply (ContinuousMap.summable_of_locally_summable_norm hs) x).symm
  let F : UnitAddTorus (Fin n) → ℂ := fun x => g (torusProjection_surjective x).choose
  have hF (x : EuclideanSpace ℝ (Fin n)) : F (torusProjection x) = g x := by
    have hq := (torusProjection_surjective (torusProjection x)).choose_spec
    obtain ⟨k, hk⟩ := torusProjection_fiber hq
    dsimp [F]
    rw [hk, hg, lattice_sum_periodic, ← hg]
  have hc : Continuous F := isQuotientMap_torusProjection.continuous_iff.mpr (by
    have heq : F ∘ torusProjection = g := funext hF
    rw [heq]
    exact g.continuous)
  exact ⟨⟨F, hc⟩, fun x => (hF x).trans (hg x)⟩

theorem summable_integerWeight (n M : ℕ) (hM : Module.finrank ℤ (integerLattice n) < M) :
    Summable (fun k : Fin n → ℤ => ((1 + ‖integerVector k‖) ^ M)⁻¹) := by
  classical
  have hs0 : Summable (Pi.single (0 : integerLattice n) (1 : ℝ)) :=
    (hasSum_single 0 (by intro b hb; simp [hb])).summable
  have hs := hs0.add
    (ZLattice.summable_norm_pow_inv (integerLattice n) M hM)
  have hw : Summable (fun z : integerLattice n => ((1 + ‖z‖) ^ M)⁻¹) := by
    apply hs.of_nonneg_of_le (fun z => by positivity)
    intro z
    by_cases hz : z = 0
    · subst z
      simp only [norm_zero, add_zero, one_pow, inv_one, Pi.single_eq_same]
      exact le_add_of_nonneg_right (pow_nonneg (by simp) M)
    · simp only [Pi.single_eq_of_ne hz, zero_add]
      simpa only [inv_pow] using (inv_le_inv₀ (by positivity : 0 < (1 + ‖z‖) ^ M)
        (pow_pos (norm_pos_iff.mpr hz) M)).mpr
        (pow_le_pow_left₀ (norm_nonneg z) (by linarith [norm_nonneg z]) M)
  convert hw.comp_injective (integerLatticeEquiv n).injective using 1
  all_goals first | rfl | (funext k; rfl)

/-- Schwartz decay gives locally normal convergence of all lattice translates. -/
theorem schwartz_lattice_locally_summable {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n))) :
    Summable (fun k : Fin n → ℤ =>
      ‖(f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K‖) := by
  classical
  let M := Module.finrank ℤ (integerLattice n) + 1
  let C := 2 ^ M * ((Finset.Iic (M, 0)).sup
    (fun m => SchwartzMap.seminorm ℝ m.1 m.2)) f
  have hC : 0 ≤ C := by positivity
  have hb (x : EuclideanSpace ℝ (Fin n)) : (1 + ‖x‖) ^ M * ‖f x‖ ≤ C := by
    simpa [C] using (SchwartzMap.one_add_le_sup_seminorm_apply
      (𝕜 := ℝ) (m := (M, 0)) (k := M) (n := 0) le_rfl le_rfl f x)
  obtain ⟨R, hR, hbound⟩ := K.isCompact.isBounded.exists_pos_norm_le
  have hmajor (k : Fin n → ℤ) (x : K) :
      ‖f (integerVector k + x)‖ ≤ C * (1 + R) ^ M * ((1 + ‖integerVector k‖) ^ M)⁻¹ := by
    have hnorm : 1 + ‖integerVector k‖ ≤ (1 + R) * (1 + ‖integerVector k + x‖) := by
      have ht := norm_sub_le (integerVector k + (x : EuclideanSpace ℝ (Fin n))) x
      have hx := hbound x x.property
      simp only [add_sub_cancel_right] at ht
      nlinarith [norm_nonneg (integerVector k + (x : EuclideanSpace ℝ (Fin n)))]
    have hp := pow_le_pow_left₀ (by positivity : 0 ≤ 1 + ‖integerVector k‖) hnorm M
    rw [mul_pow] at hp
    have hmul := mul_le_mul_of_nonneg_right hp (norm_nonneg (f (integerVector k + x)))
    have hdecay := mul_le_mul_of_nonneg_left (hb (integerVector k + x))
      (pow_nonneg (by linarith : 0 ≤ 1 + R) M)
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
    nlinarith
  apply ((summable_integerWeight n M (by dsimp [M]; omega)).mul_left (C * (1 + R) ^ M)).of_nonneg_of_le
    (fun _ => norm_nonneg _)
  intro k
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro x
  exact hmajor k x

theorem mFourier_torusProjection {n : ℕ} (k : Fin n → ℤ)
    (x : EuclideanSpace ℝ (Fin n)) :
    UnitAddTorus.mFourier k (torusProjection x) =
      Complex.exp (((2 * Real.pi * ⟪x, integerVector k⟫ : ℝ) : ℂ) * Complex.I) := by
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, torusProjection,
    fourier_coe_apply, ← Complex.exp_sum]
  congr 1
  simp only [PiLp.inner_apply, integerVector, RCLike.inner_apply,
    starRingEnd_apply, star_trivial, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sum, Finset.mul_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  ring

theorem latticeFourierSample_eq_fourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (k : Fin n → ℤ) :
    latticeFourierSample f k = 𝓕 f (integerVector k) := by
  rw [latticeFourierSample, Real.fourier_eq']
  apply integral_congr_ae
  filter_upwards [] with x
  rw [mFourier_torusProjection]
  have hneg : integerVector (-k) = -integerVector k := by ext i; simp [integerVector]
  simp only [hneg, inner_neg_right, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_ofNat, smul_eq_mul]
  congr 2
  ring

theorem summable_schwartz_lattice {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) :
    Summable (fun k : Fin n → ℤ => f (integerVector k)) := by
  have hs := ContinuousMap.summable_of_locally_summable_norm (schwartz_lattice_locally_summable f)
  have ha := ((ContinuousMap.evalCLM ℂ (0 : EuclideanSpace ℝ (Fin n))).hasSum hs.hasSum).summable
  convert ha using 1
  all_goals try rfl
  funext k
  simp only [ContinuousMap.evalCLM_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addLeft,
    add_zero]
  rfl

theorem summable_norm_schwartz_lattice_add {n : ℕ}
    (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    Summable (fun k : Fin n → ℤ => ‖f (integerVector k + x)‖) := by
  let K : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin n)) :=
    ⟨{x}, isCompact_singleton⟩
  apply (schwartz_lattice_locally_summable f K).of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  exact ((f.toContinuousMap.comp (ContinuousMap.addLeft (integerVector k))).restrict K).norm_coe_le_norm
    ⟨x, rfl⟩

/-- Poisson summation on the full Euclidean integer lattice, in every finite dimension. -/
theorem schwartz_poisson {n : ℕ} (f : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑' k : Fin n → ℤ, f (integerVector k + x)) =
      ∑' k : Fin n → ℤ, 𝓕 f (integerVector k) *
        UnitAddTorus.mFourier k (torusProjection x) := by
  obtain ⟨F, hF⟩ := exists_continuous_periodization f.toContinuousMap
    (schwartz_lattice_locally_summable f)
  have hs : Summable (latticeFourierSample (f : EuclideanSpace ℝ (Fin n) → ℂ)) := by
    convert summable_schwartz_lattice (𝓕 f) using 1
    funext k
    rw [latticeFourierSample_eq_fourier, SchwartzMap.fourier_coe]
  simpa only [latticeFourierSample_eq_fourier, ← SchwartzMap.fourier_coe] using
    poisson_of_continuous_periodization f.integrable F hF hs x

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.KernelIdentity
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace FourierTransform

noncomputable def waveAmplitude {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    (h T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  Complex.exp (-Complex.I * (((T / h) * ‖ξ‖ : ℝ) : ℂ)) * φ ξ

theorem hasCompactSupport_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hs : HasCompactSupport φ) (h T : ℝ) : HasCompactSupport (waveAmplitude φ h T) :=
  hs.mul_left

theorem contDiff_waveAmplitude {n : ℕ} {φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (h T : ℝ) : ContDiff ℝ ∞ (waveAmplitude φ h T) := by
  rw [contDiff_iff_contDiffAt]
  intro ξ
  by_cases hξ : ξ = 0
  · subst ξ
    have hz : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport (waveAmplitude φ h T) := by
      exact fun hz => hzero (tsupport_mul_subset_right hz)
    exact contDiffAt_const.congr_of_eventuallyEq (notMem_tsupport_iff_eventuallyEq.mp hz)
  · have hc := Complex.ofRealCLM.contDiff.contDiffAt.comp ξ
      ((contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : EuclideanSpace ℝ (Fin n) => T / h) ξ).mul
        (contDiffAt_norm ℝ hξ))
    exact (((contDiffAt_const.mul hc).cexp).mul hφ.contDiffAt)

/-- The Schwartz symbol expressed in the unit-torus dual coordinate. -/
noncomputable def periodicSchwartzSymbol {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) : SchwartzMap (EuclideanSpace ℝ (Fin n)) ℂ :=
  ((hasCompactSupport_waveAmplitude hs h T).comp_smul
    (show h * (2 * Real.pi / 100) ≠ 0 by positivity)).toSchwartzMap
      ((contDiff_waveAmplitude hφ hzero h T).comp (by fun_prop))

theorem periodicSchwartzSymbol_apply {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    periodicSchwartzSymbol hs hφ hzero hh T ξ =
      waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) := rfl

theorem periodicSchwartzSymbol_integer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (k : Fin n → ℤ) :
    periodicSchwartzSymbol hs hφ hzero hh T (integerVector k) = periodicSymbol φ h T k := by
  rw [periodicSchwartzSymbol_apply]
  unfold waveAmplitude periodicSymbol periodicFrequency
  rw [← smul_smul]
  congr 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hh]
  field_simp

/-- The exact Poisson identity for the cutoff wave symbol, with the physical
side-100 kernel normalization. -/
theorem periodicKernel_eq_inverseSymbol_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection x) =
      ∑' k : Fin n → ℤ, ((100 : ℂ) ^ n)⁻¹ *
        (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) (integerVector k + x) := by
  rw [tsum_mul_left, periodicKernel]
  congr 1
  rw [schwartz_poisson, FourierTransform.fourier_fourierInv_eq]
  apply tsum_congr
  intro k
  rw [periodicSchwartzSymbol_integer]

theorem waveFourier_integrand_identity {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) {h : ℝ} (hh : h ≠ 0) (T : ℝ)
    (X ξ : EuclideanSpace ℝ (Fin n)) :
    Complex.exp (((2 * Real.pi * ⟪ξ, (1 / 100 : ℝ) • X⟫ : ℝ) : ℂ) * Complex.I) *
        waveAmplitude φ h T ((h * (2 * Real.pi / 100)) • ξ) =
      oscillation (euclideanWavePhase X T) h ((h * (2 * Real.pi / 100)) • ξ) *
        φ ((h * (2 * Real.pi / 100)) • ξ) := by
  unfold waveAmplitude oscillation euclideanWavePhase
  rw [← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [inner_smul_right, real_inner_comm ξ X]
  push_cast
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh
  field_simp [hh']
  ring

/-- Conversion from the unit-torus Fourier inversion convention to the
semiclassical angular-frequency kernel, including its `(2π)⁻ⁿ` factor. -/
theorem inverseSymbol_eq_semiclassicalKernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    ((100 : ℂ) ^ n)⁻¹ * (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T))
      ((1 / 100 : ℝ) • X) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * semiclassicalWaveKernel volume φ h T X := by
  rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
  simp only [smul_eq_mul, periodicSchwartzSymbol_apply]
  simp_rw [waveFourier_integrand_identity φ hh.ne' T X]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ)
    (h * (2 * Real.pi / 100)) (hR := by positivity)]
  simp only [semiclassicalWaveKernel, finrank_euclideanSpace, Fintype.card_fin,
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_ofNat]
  have hh' : (h : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp [hh', hpi]
  have hfactor : (1 / 50 : ℂ) ^ n * (100 : ℂ) ^ n = (2 : ℂ) ^ n := by
    rw [← mul_pow]
    norm_num
  linear_combination -(∫ ξ, oscillation (euclideanWavePhase X T) h ξ * φ ξ) *
    (Real.pi : ℂ) ^ n * (h : ℂ) ^ n * hfactor

/-- The Fourier-series kernel on the side-100 torus is exactly the lattice
periodization of the Euclidean semiclassical kernel. -/
theorem periodicKernel_eq_lattice_sum {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      ∑' k : Fin n → ℤ, (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k) := by
  rw [periodicKernel_eq_inverseSymbol_sum hs hφ hzero hh]
  apply tsum_congr
  intro k
  have hx : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]

theorem periodicKernel_eq_kernel_add_remainder {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hs : HasCompactSupport φ)
    (hφ : ContDiff ℝ ∞ φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    periodicKernel φ h T (torusProjection ((1 / 100 : ℝ) • X)) =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        (semiclassicalWaveKernel volume φ h T X + periodizationRemainder volume φ h T X) := by
  classical
  have hx (k : Fin n → ℤ) : integerVector k + (1 / 100 : ℝ) • X =
      (1 / 100 : ℝ) • (X + (100 : ℝ) • integerVector k) := by module
  have hsum : Summable (fun k : Fin n → ℤ => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
      semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) := by
    apply ((summable_norm_schwartz_lattice_add
      (𝓕⁻ (periodicSchwartzSymbol hs hφ hzero hh T)) ((1 / 100 : ℝ) • X)).of_norm.mul_left
        (((100 : ℂ) ^ n)⁻¹)).congr
    intro k
    rw [hx, inverseSymbol_eq_semiclassicalKernel hs hφ hzero hh]
  have hzeroEq : integerLatticeEquiv n 0 = 0 := by
    apply Subtype.ext
    ext i
    simp [integerLatticeEquiv, integerVector]
  have hz (k : Fin n → ℤ) : integerLatticeEquiv n k = 0 ↔ k = 0 := by
    rw [← hzeroEq]
    exact (integerLatticeEquiv n).injective.eq_iff
  have htail : (∑' k : Fin n → ℤ,
      if k = 0 then 0 else semiclassicalWaveKernel volume φ h T (X + (100 : ℝ) • integerVector k)) =
      periodizationRemainder volume φ h T X := by
    have he := (integerLatticeEquiv n).tsum_eq (periodizationRemainderTerm volume φ h T X)
    unfold periodizationRemainder
    convert he using 1
    congr 1
    funext k
    simp only [periodizationRemainderTerm, hz]
    rfl
  rw [periodicKernel_eq_lattice_sum hs hφ hzero hh, hsum.tsum_eq_add_tsum_ite 0]
  have hvec : integerVector (0 : Fin n → ℤ) = 0 := by ext i; simp [integerVector]
  simp only [hvec, smul_zero, add_zero]
  rw [mul_add]
  congr 1
  rw [← htail, ← tsum_mul_left]
  apply tsum_congr
  intro k
  split_ifs <;> simp

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.Wave.Basic
section
open _root_.MeasureTheory FourierTransform
open scoped Real
noncomputable section
namespace OAI.Analysis.Fourier.Wave

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev WaveL2 (n : ℕ) := Lp (α := Space n) ℂ 2

/-- In mathlib's Fourier convention this is the symbol of the physical
half-wave propagator, expressed in cycles rather than angular frequency. -/
def wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) : ℂ :=
  Complex.exp (((-2 * Real.pi * t * ‖ξ‖ : ℝ) : ℂ) * Complex.I)

@[simp] theorem norm_wavePhase {n : ℕ} (t : ℝ) (ξ : Space n) :
    ‖wavePhase t ξ‖ = 1 := by
  simp [wavePhase, Complex.norm_exp]

theorem continuous_wavePhase {n : ℕ} (t : ℝ) :
    Continuous (wavePhase (n := n) t) := by
  unfold wavePhase
  fun_prop

private theorem memLp_wavePhase_mul {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    MemLp (fun ξ ↦ wavePhase t ξ * f ξ) 2 := by
  apply (Lp.memLp f).congr_norm
    ((continuous_wavePhase t).aestronglyMeasurable.mul (Lp.aestronglyMeasurable f))
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

/-- Multiplication by the unimodular half-wave symbol on Fourier-side `L²`. -/
def phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (memLp_wavePhase_mul t f).toLp _

theorem phaseMultiply_coe {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    (phaseMultiply t f : Space n → ℂ) =ᵐ[volume] fun ξ ↦ wavePhase t ξ * f ξ :=
  MemLp.coeFn_toLp _

@[simp] theorem norm_phaseMultiply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖phaseMultiply t f‖ = ‖f‖ := by
  rw [phaseMultiply, Lp.norm_toLp, Lp.norm_def]
  congr 1
  apply eLpNorm_congr_norm_ae
  exact Filter.Eventually.of_forall fun ξ ↦ by simp

/-- The Euclidean half-wave propagator, defined using the unitary `L²` Fourier transform. -/
def halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) : WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).symm
    (phaseMultiply t ((Lp.fourierTransformₗᵢ (Space n) ℂ) f))

/-- Conservation of the `L²` norm, without assumptions on dimension or time. -/
@[simp] theorem norm_halfWaveL2 {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    ‖halfWaveL2 t f‖ = ‖f‖ := by
  simp [halfWaveL2]


@[simp] theorem wavePhase_zero {n : ℕ} (ξ : Space n) : wavePhase 0 ξ = 1 := by
  simp [wavePhase]

theorem wavePhase_add {n : ℕ} (s t : ℝ) (ξ : Space n) :
    wavePhase (s + t) ξ = wavePhase s ξ * wavePhase t ξ := by
  simp only [wavePhase, mul_add, add_mul, Complex.ofReal_add, Complex.exp_add]

@[simp] theorem phaseMultiply_zero {n : ℕ} (f : WaveL2 n) :
    phaseMultiply 0 f = f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe 0 f] with ξ hξ
  simpa using hξ

theorem phaseMultiply_add {n : ℕ} (s t : ℝ) (f : WaveL2 n) :
    phaseMultiply (s + t) f = phaseMultiply s (phaseMultiply t f) := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe (s + t) f,
    phaseMultiply_coe s (phaseMultiply t f), phaseMultiply_coe t f] with ξ h₁ h₂ h₃
  rw [h₁, h₂, h₃, wavePhase_add, mul_assoc]

theorem phaseMultiply_map_add {n : ℕ} (t : ℝ) (f g : WaveL2 n) :
    phaseMultiply t (f + g) = phaseMultiply t f + phaseMultiply t g := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (f + g), phaseMultiply_coe t f,
    phaseMultiply_coe t g, Lp.coeFn_add f g,
    Lp.coeFn_add (phaseMultiply t f) (phaseMultiply t g)] with ξ h h₁ h₂ h₃ h₄
  simp only [h, h₄, h₃, Pi.add_apply, h₁, h₂, mul_add]

theorem phaseMultiply_map_smul {n : ℕ} (t : ℝ) (c : ℂ) (f : WaveL2 n) :
    phaseMultiply t (c • f) = c • phaseMultiply t f := by
  apply Lp.ext
  filter_upwards [phaseMultiply_coe t (c • f), phaseMultiply_coe t f,
    Lp.coeFn_smul c f, Lp.coeFn_smul c (phaseMultiply t f)] with ξ h h₁ h₂ h₃
  simp only [h, h₃, h₂, Pi.smul_apply, h₁, smul_eq_mul]
  ring

/-- The spectral phase action is unitary and has inverse at time `-t`. -/
def phaseMultiplyEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n where
  toFun := phaseMultiply t
  invFun := phaseMultiply (-t)
  left_inv f := by rw [← phaseMultiply_add]; simp
  right_inv f := by rw [← phaseMultiply_add]; simp
  map_add' := phaseMultiply_map_add t
  map_smul' := phaseMultiply_map_smul t
  norm_map' := norm_phaseMultiply t

/-- Unitarity of the physical half-wave flow. -/
def halfWaveEquiv {n : ℕ} (t : ℝ) : WaveL2 n ≃ₗᵢ[ℂ] WaveL2 n :=
  (Lp.fourierTransformₗᵢ (Space n) ℂ).trans
    ((phaseMultiplyEquiv t).trans (Lp.fourierTransformₗᵢ (Space n) ℂ).symm)

@[simp] theorem halfWaveEquiv_apply {n : ℕ} (t : ℝ) (f : WaveL2 n) :
    halfWaveEquiv t f = halfWaveL2 t f := rfl

@[simp] theorem halfWaveL2_zero {n : ℕ} (f : WaveL2 n) : halfWaveL2 0 f = f := by
  simp [halfWaveL2]


end OAI.Analysis.Fourier.Wave
end

-- OAI.Analysis.Fourier.LocalSmoothing.Definitions
section
open OAI.Analysis.Fourier.Wave

/-!
Exact analytic targets from `sections/introduction.tex`.

These are propositions, not asserted theorems. Their proofs require the current,
Dirichlet, concentration, and transfer constructions. Fourier integrals use the
angular-frequency normalization of the manuscript. Extended norms retain
infinite values; the hypotheses and conclusions explicitly require integrability
where needed.
-/

open _root_.MeasureTheory
open scoped RealInnerProductSpace ContDiff
noncomputable section
namespace OAI.Analysis.Fourier.LocalSmoothing


/-- The angular-frequency Fourier transform in the introduction. -/
def angularFourier {n : ℕ} (f : Space n → ℂ) (ξ : Space n) : ℂ :=
  ∫ x, Complex.exp (-Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * f x

def angularInverse {n : ℕ} (g : Space n → ℂ) (x : Space n) : ℂ :=
  (((2 * Real.pi) ^ n)⁻¹ : ℝ) •
    ∫ ξ, Complex.exp (Complex.I * ((inner ℝ x ξ : ℝ) : ℂ)) * g ξ




def frequencyHalfWave {n : ℕ} (φ : Space n → ℂ) (h t : ℝ)
    (f : Space n → ℂ) : Space n → ℂ :=
  angularInverse (fun ξ ↦ Complex.exp (-Complex.I * (t * ‖ξ‖ : ℝ)) *
    φ (h • ξ) * angularFourier f ξ)

def observationMeasure (n : ℕ) : Measure (Space n × ℝ) :=
  volume.prod (volume.restrict (Set.Icc 1 2))




end OAI.Analysis.Fourier.LocalSmoothing
end

-- OAI.Analysis.Fourier.WavePackets.ConvolutionIdentity
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ContDiff RealInnerProductSpace

theorem scaled_wave_integral {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) (X : EuclideanSpace ℝ (Fin n)) :
    (∫ ξ, oscillation (euclideanWavePhase X T) 1 ξ * φ (h • ξ)) =
      semiclassicalWaveKernel volume φ h T X := by
  have hp (ξ : EuclideanSpace ℝ (Fin n)) :
      oscillation (euclideanWavePhase X T) 1 ξ =
        oscillation (euclideanWavePhase X T) h (h • ξ) := by
    unfold oscillation euclideanWavePhase
    congr 2
    rw [inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hh]
    field_simp
  simp_rw [hp]
  rw [Measure.integral_comp_smul_of_nonneg volume
    (fun ξ => oscillation (euclideanWavePhase X T) h ξ * φ ξ) h (hR := hh.le)]
  simp only [semiclassicalWaveKernel, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]

theorem wave_phase_factorization {n : ℕ} (X Y ξ : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    Complex.exp (Complex.I * (⟪X, ξ⟫ : ℂ)) *
        (Complex.exp (-Complex.I * ((T * ‖ξ‖ : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (⟪Y, ξ⟫ : ℂ))) =
      oscillation (euclideanWavePhase (X - Y) T) 1 ξ := by
  rw [← Complex.exp_add, ← Complex.exp_add]
  unfold oscillation euclideanWavePhase
  congr 1
  simp only [inner_sub_left, div_one]
  push_cast
  ring

/-- Frequency localization makes the Fourier/convolution interchange absolutely
integrable for every `L¹` input, not just for Schwartz data. -/
theorem frequencyHalfWave_eq_integral_kernel {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ) (hs : HasCompactSupport φ)
    {h : ℝ} (hh : 0 < h) (T : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f) (X : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun Y => semiclassicalWaveKernel volume φ h T (X - Y) * f Y) ∧
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X =
      (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
  let G : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℂ := fun q =>
    oscillation (euclideanWavePhase (X - q.2) T) 1 q.1 * φ (h • q.1) * f q.2
  have hcut : Integrable (fun ξ => φ (h • ξ)) :=
    (hφ.comp (continuous_const.smul continuous_id)).integrable_of_hasCompactSupport
      (hs.comp_smul hh.ne')
  have hosc : Continuous (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) =>
      oscillation (euclideanWavePhase (X - q.2) T) 1 q.1) := by
    unfold oscillation euclideanWavePhase
    fun_prop
  have hG : Integrable G (volume.prod volume) := by
    apply (hcut.norm.mul_prod hf.norm).mono
      ((hosc.aestronglyMeasurable.mul hcut.aestronglyMeasurable.comp_fst).mul
        hf.aestronglyMeasurable.comp_snd)
    filter_upwards [] with q
    simp [norm_mul, norm_oscillation]
  have hinner (Y : EuclideanSpace ℝ (Fin n)) :
      (∫ ξ, G (ξ, Y)) = semiclassicalWaveKernel volume φ h T (X - Y) * f Y := by
    dsimp [G]
    rw [integral_mul_const, scaled_wave_integral φ hh]
  refine ⟨?_, ?_⟩
  · simpa only [hinner] using hG.integral_prod_right
  · unfold OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave OAI.Analysis.Fourier.LocalSmoothing.angularInverse OAI.Analysis.Fourier.LocalSmoothing.angularFourier
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_pow]
    congr 1
    trans ∫ ξ, ∫ Y, G (ξ, Y)
    · apply integral_congr_ae
      filter_upwards [] with ξ
      simp_rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [] with Y
      dsimp [G]
      rw [← wave_phase_factorization X Y ξ T]
      ring
    · rw [integral_integral_swap hG]
      apply integral_congr_ae
      filter_upwards [] with Y
      exact hinner Y


end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Localization
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff RealInnerProductSpace

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Representatives in the centered unit cube, scaled to the physical side-100 torus. -/
noncomputable def torusInput {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F)
    (x : UnitAddTorus (Fin n)) : F :=
  f ((100 : ℝ) • WithLp.toLp 2
    ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val)

theorem torusInput_coe {n : ℕ} {F : Type*} (f : EuclideanSpace ℝ (Fin n) → F) (x : Fin n → ℝ)
    (hx : ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)) :
    torusInput f (fun i => (x i : UnitAddCircle)) = f ((100 : ℝ) • WithLp.toLp 2 x) := by
  have he : (fun i => (x i : UnitAddCircle)) =
      (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm ⟨x, hx⟩ := rfl
  unfold torusInput
  rw [he, MeasurableEquiv.apply_symm_apply]

theorem measurable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f) :
    Measurable (torusInput f) := by
  have hc : Continuous (fun x : Fin n → ℝ => (100 : ℝ) • WithLp.toLp 2 x) := by fun_prop
  exact hf.comp (hc.measurable.comp (measurable_subtype_coe.comp
    (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).measurable))

/-- Pairings on the large torus are physical pairings multiplied by its inverse volume. -/
theorem integral_torusInput_pairing {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hs : Function.support f ⊆ coordinateCube n 5) (g : UnitAddTorus (Fin n) → ℂ) :
    (∫ x, g x * torusInput f x) = ((100 : ℂ) ^ n)⁻¹ *
      ∫ Y, g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y := by
  rw [UnitAddTorus.integral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) *
      torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    dsimp only
    rw [torusInput_coe f x hx]
  rw [integral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ =>
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hf : f ((100 : ℝ) • WithLp.toLp 2 x) ≠ 0 := (mul_ne_zero_iff.mp hx).2
    have hi := hs hf i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx => by
    by_contra hfx
    exact hx (hsupport hfx))]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).integral_comp
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hpoint (x : EuclideanSpace ℝ (Fin n)) :
      g (fun i => (x i : UnitAddCircle)) * f ((100 : ℝ) • x) =
      (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y) ((100 : ℝ) • x) := by
    have he : (1 / 100 : ℝ) • ((100 : ℝ) • x) = x := by module
    dsimp only
    rw [he]
    rfl
  simp_rw [hpoint]
  have hi := Measure.integral_comp_smul_of_nonneg volume
    (fun Y : EuclideanSpace ℝ (Fin n) => g (torusProjection ((1 / 100 : ℝ) • Y)) * f Y)
    (100 : ℝ) (hR := by norm_num)
  simpa only [finrank_euclideanSpace, Fintype.card_fin, Complex.real_smul,
    Complex.ofReal_inv, Complex.ofReal_pow, Complex.ofReal_ofNat] using hi

theorem lintegral_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (hs : Function.support f ⊆ coordinateCube n 5) :
    (∫⁻ x, torusInput f x) = ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, f Y := by
  rw [UnitAddTorus.lintegral_preimage _ (fun _ : Fin n => -(1/2 : ℝ))]
  have hp : (fun x : Fin n → ℝ => torusInput f (fun i => (x i : UnitAddCircle))) =ᵐ[
      volume.restrict {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)}]
      (fun x => f ((100 : ℝ) • WithLp.toLp 2 x)) := by
    apply ae_restrict_of_forall_mem (by measurability)
    intro x hx
    exact torusInput_coe f x hx
  rw [lintegral_congr_ae hp]
  have hsupport : Function.support (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x)) ⊆
      {x : Fin n → ℝ | ∀ i, x i ∈ Set.Ioc (-(1/2 : ℝ)) (-(1/2 : ℝ) + 1)} := by
    intro x hx i
    have hi := hs hx i
    change |100 * x i| ≤ 5 at hi
    constructor <;> nlinarith [abs_le.mp hi]
  rw [setLIntegral_eq_of_support_subset hsupport]
  have hchange := (PiLp.volume_preserving_ofLp (Fin n)).lintegral_comp_emb
    (PiLp.homeomorph 2 (fun _ : Fin n => ℝ)).measurableEmbedding
    (fun x : Fin n → ℝ => f ((100 : ℝ) • WithLp.toLp 2 x))
  rw [← hchange]
  have hi := lintegral_map_equiv (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) f
    (Homeomorph.smulOfNeZero (100 : ℝ) (by norm_num)).toMeasurableEquiv
  change (∫⁻ x, f x ∂Measure.map (fun x => (100 : ℝ) • x) volume) =
    (∫⁻ x, f ((100 : ℝ) • x)) at hi
  change (∫⁻ x, f ((100 : ℝ) • x)) = _
  rw [← hi]
  rw [Measure.map_addHaar_smul volume (by norm_num), lintegral_smul_measure]
  simp [finrank_euclideanSpace, ENNReal.ofReal_pow, ENNReal.ofReal_inv_of_pos]

theorem eLpNorm_torusInput {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (hm : Measurable f) (hs : Function.support f ⊆ coordinateCube n 5)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (torusInput f) p volume =
      (((100 : ℝ≥0∞) ^ n)⁻¹) ^ (1 / p.toReal) * eLpNorm f p volume := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop]
  have hsp : Function.support (fun x => ‖f x‖ₑ ^ p.toReal) ⊆ coordinateCube n 5 := by
    intro x hx
    apply hs
    intro hf
    apply hx
    simp [hf, ENNReal.toReal_pos hp hptop]
  have he : (fun x => ‖torusInput f x‖ₑ ^ p.toReal) =
      torusInput (fun x => ‖f x‖ₑ ^ p.toReal) := rfl
  rw [he, lintegral_torusInput _ hsp, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]

theorem integrable_torusInput {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hm : Measurable f) (hf : Integrable f)
    (hs : Function.support f ⊆ coordinateCube n 5) : Integrable (torusInput f) := by
  apply memLp_one_iff_integrable.mp
  refine ⟨(measurable_torusInput hm).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_torusInput f hm hs one_ne_zero ENNReal.one_ne_top]
  apply ENNReal.mul_lt_top
  · norm_num; positivity
  · exact (memLp_one_iff_integrable.mpr hf).eLpNorm_lt_top

theorem torusProjection_sub {n : ℕ} (X Y : EuclideanSpace ℝ (Fin n)) :
    torusProjection X - torusProjection Y = torusProjection (X - Y) := by
  ext i
  simp [torusProjection]

/-- The actual periodic and Euclidean half-waves differ on the observation
cube by precisely the already estimated periodization error. -/
theorem periodicHalfWave_local_comparison {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hm : Measurable f) (hf : Integrable f)
    (hsf : Function.support f ⊆ coordinateCube n 5)
    {h T : ℝ} (hh : 0 < h) (hh₁ : h ≤ 1) (hT₀ : 0 ≤ T) (hT₁ : T ≤ 2)
    {X : EuclideanSpace ℝ (Fin n)} (hX : X ∈ coordinateCube n (1 / 2)) :
    periodicHalfWave φ h T (torusInput f) (torusProjection ((1 / 100 : ℝ) • X)) =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X +
        (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ * periodizationError volume φ f h T X := by
  obtain ⟨C, hC, hb⟩ := periodizationError_bound (μ := volume) hφ hzero hs 0
  have hR := (hb f hf (Filter.Eventually.of_forall fun Y hY => hsf hY)
    X T h hX hT₀ hT₁ hh hh₁).1
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  rw [periodicHalfWave_eq_kernel_integral hs hh T (integrable_torusInput hm hf hsf),
    integral_torusInput_pairing f hsf]
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n (by norm_num)), one_mul]
  have hq (Y : EuclideanSpace ℝ (Fin n)) :
      torusProjection ((1 / 100 : ℝ) • X) - torusProjection ((1 / 100 : ℝ) • Y) =
        torusProjection ((1 / 100 : ℝ) • (X - Y)) := by
    rw [torusProjection_sub, smul_sub]
  simp_rw [hq, periodicKernel_eq_kernel_add_remainder hs hφ hzero hh, mul_assoc,
    add_mul]
  rw [integral_const_mul, integral_add hK hR,
    (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2]
  unfold periodizationError
  ring

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Lp
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory UnitAddTorus
open scoped ENNReal ContDiff

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem lintegral_local_torus_pullback_le {n : ℕ} (g : UnitAddTorus (Fin n) → ℝ≥0∞) :
    (∫⁻ Y in coordinateCube n (1 / 2), g (torusProjection ((1 / 100 : ℝ) • Y))) ≤
      (100 : ℝ≥0∞) ^ n * ∫⁻ x, g x := by
  let F : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    (coordinateCube n (1 / 2)).indicator (fun Y => g (torusProjection ((1 / 100 : ℝ) • Y)))
  have hsF : Function.support F ⊆ coordinateCube n 5 := by
    intro Y hY i
    have hmem : Y ∈ coordinateCube n (1 / 2) := Set.support_indicator_subset hY
    exact (hmem i).trans (by norm_num)
  have hpoint (x : UnitAddTorus (Fin n)) : torusInput F x ≤ g x := by
    let r := WithLp.toLp 2
      ((UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))) x).val
    have hq : torusProjection r = x := by
      exact (UnitAddTorus.measurableEquivPiIoc (fun _ : Fin n => -(1/2 : ℝ))).symm_apply_apply x
    change F ((100 : ℝ) • r) ≤ g x
    by_cases hr : (100 : ℝ) • r ∈ coordinateCube n (1 / 2)
    · simp only [F, Set.indicator_of_mem hr]
      have he : (1 / 100 : ℝ) • ((100 : ℝ) • r) = r := by module
      rw [he, hq]
    · simp only [F, Set.indicator_of_notMem hr, zero_le]
  have hi : ((100 : ℝ≥0∞) ^ n)⁻¹ * ∫⁻ Y, F Y ≤ ∫⁻ x, g x := by
    rw [← lintegral_torusInput F hsF]
    exact lintegral_mono hpoint
  have hm := mul_le_mul_right hi ((100 : ℝ≥0∞) ^ n)
  rw [← mul_assoc, ENNReal.mul_inv_cancel (by positivity) (by finiteness), one_mul] at hm
  simpa only [F, lintegral_indicator (measurableSet_coordinateCube n (1 / 2))] using hm

noncomputable def periodicSpacetimeMeasure (n : ℕ) : Measure (ℝ × UnitAddTorus (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume

theorem measurable_periodicHalfWave_spacetime {n : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ) (f : UnitAddTorus (Fin n) → ℂ) :
    Measurable (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 f q.2) := by
  apply Measurable.tsum
  intro k
  have hc : Continuous (fun q : ℝ × UnitAddTorus (Fin n) =>
      periodicSymbol φ h q.1 k * mFourierCoeff f k * mFourier k q.2) := by
    unfold periodicSymbol
    fun_prop
  exact hc.measurable

theorem eLpNorm_local_torus_pullback_le {n : ℕ}
    (g : ℝ × UnitAddTorus (Fin n) → ℂ) (hg : Measurable g)
    {p : ℝ≥0∞} (hp : p ≠ 0) (hptop : p ≠ ⊤) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) p (localSpacetimeMeasure volume) ≤
      ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm g p (periodicSpacetimeMeasure n) := by
  have hpull : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      g (q.1, torusProjection ((1 / 100 : ℝ) • q.2))) :=
    hg.comp (measurable_fst.prodMk ((continuous_torusProjection.measurable).comp
      (by fun_prop)))
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp hptop,
    ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
  apply ENNReal.rpow_le_rpow
  · rw [localSpacetimeMeasure, periodicSpacetimeMeasure,
      lintegral_prod _ (hpull.enorm.pow_const _).aemeasurable,
      lintegral_prod _ (hg.enorm.pow_const _).aemeasurable,
      ← lintegral_const_mul' _ _ (by finiteness)]
    apply lintegral_mono
    intro T
    exact lintegral_local_torus_pullback_le (fun x => ‖g (T, x)‖ₑ ^ p.toReal)
  · positivity

/-- The quantitative local transfer inequality. The periodic norm is the
genuine Fourier-series half-wave norm; the error decays to arbitrary order. -/
theorem frequencyHalfWave_local_transfer {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hbound⟩ := periodizationError_local_bound hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro p hp hptop f hm hf hsupport h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hsAE : ∀ᵐ Y ∂volume, f Y ≠ 0 → Y ∈ coordinateCube n 5 :=
    Filter.Eventually.of_forall fun Y hY => hsupport hY
  have hfi : Integrable f := integrable_of_memLp_of_ae_support
    (measurableSet_coordinateCube n 5) (by rw [volume_coordinateCube]; finiteness) hp hf hsAE
  let G := fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 (torusInput f) q.2
  let E := fun q : ℝ × EuclideanSpace ℝ (Fin n) => periodizationError volume φ f h q.1 q.2
  have hG : Measurable G := measurable_periodicHalfWave_spacetime φ h (torusInput f)
  have hboth : ∀ᵐ q ∂localSpacetimeMeasure (volume : Measure (EuclideanSpace ℝ (Fin n))),
      q.1 ∈ Set.Icc (1 : ℝ) 2 ∧ q.2 ∈ coordinateCube n (1 / 2) :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.prod (measurableSet_coordinateCube _ _))).mpr
      ((ae_restrict_mem measurableSet_Icc).mono fun T hT =>
        (ae_restrict_mem (measurableSet_coordinateCube _ _)).mono fun X hX => ⟨hT, hX⟩)
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =ᵐ[
      localSpacetimeMeasure volume]
      (fun q => G (q.1, torusProjection ((1 / 100 : ℝ) • q.2)) - P * E q) := by
    filter_upwards [hboth] with q hq
    have he := periodicHalfWave_local_comparison hφ hs hzero hm hfi hsupport hh hh₁
      (by linarith [hq.1.1]) hq.1.2 hq.2
    dsimp [G, E, P]
    exact (eq_sub_iff_add_eq.mpr he.symm)
  rw [eLpNorm_congr_ae heq]
  apply (eLpNorm_sub_le
    (f := fun q : ℝ × EuclideanSpace ℝ (Fin n) => G (q.1, torusProjection ((1 / 100 : ℝ) • q.2)))
    (g := fun q => P * E q)
    (hG.comp (measurable_fst.prodMk ((continuous_torusProjection.measurable).comp
      (by fun_prop)))).aestronglyMeasurable
    ((stronglyMeasurable_periodizationError_spacetime hφ.continuous hs h
      hfi.aestronglyMeasurable).aestronglyMeasurable.const_mul P) hp).trans
  apply add_le_add (eLpNorm_local_torus_pullback_le G hG hp0 hptop)
  have hmul : eLpNorm (fun q => P * E q) p (localSpacetimeMeasure volume) =
      ENNReal.ofReal ‖P‖ * eLpNorm E p (localSpacetimeMeasure volume) := by
    rw [ofReal_norm]
    convert eLpNorm_const_smul P E p (localSpacetimeMeasure volume) using 1
    rfl
  rw [hmul]
  calc
    _ ≤ ENNReal.ofReal ‖P‖ * (ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume) := by
      gcongr
      exact (hbound f p hp hf hsAE h hh hh₁).2
    _ = ENNReal.ofReal (‖P‖ * C * h ^ N) * eLpNorm f p volume := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring

/-- Any proved periodic bound transfers, with the same main constant, to
Euclidean data supported in `10Q`. This is an implication, not an assertion
that the periodic local-smoothing estimate has already been proved. -/
theorem local_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ)
    (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      Function.support f ⊆ coordinateCube n 5 →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
        OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) p (localSpacetimeMeasure volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := frequencyHalfWave_local_transfer hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf hsf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) hp)
  have hinput : MemLp (torusInput f) p volume := by
    refine ⟨(measurable_torusInput hm).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_torusInput f hm hsf hp0 hptop]
    exact ENNReal.mul_lt_top (by finiteness) hf.eLpNorm_lt_top
  have hscale : ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
      eLpNorm (torusInput f) p volume = eLpNorm f p volume := by
    rw [eLpNorm_torusInput f hm hsf hp0 hptop, ← mul_assoc,
      ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel (by positivity) (by finiteness), ENNReal.one_rpow, one_mul]
  calc
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) =>
            periodicHalfWave φ h q.1 (torusInput f) q.2) p (periodicSpacetimeMeasure n) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := hb p hp hptop f hm hf hsf h hh hh₁
    _ ≤ ((100 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) *
          (B * eLpNorm (torusInput f) p volume) +
          ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
      gcongr
      exact hper (torusInput f) (measurable_torusInput hm) hinput
    _ = _ := by rw [mul_left_comm _ B, hscale, add_mul]

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Cubes
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal

def translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | x - integerVector k ∈ coordinateCube n r}

theorem measurableSet_translatedCube (n : ℕ) (r : ℝ) (k : Fin n → ℤ) :
    MeasurableSet (translatedCube n r k) :=
  (measurableSet_coordinateCube n r).preimage (by fun_prop)



theorem enlarged_cube_multiplicity {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) (a : ℝ≥0∞) :
    (∑' k : Fin n → ℤ, (translatedCube n 5 k).indicator (fun _ => a) x) ≤
      (11 : ℝ≥0∞) ^ n * a := by
  classical
  let S : Finset (Fin n → ℤ) := Fintype.piFinset fun i => Finset.Icc (⌊x i⌋ - 5) (⌊x i⌋ + 5)
  have hS : ∀ k, x ∈ translatedCube n 5 k → k ∈ S := by
    intro k hk
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := hk i
    change |x i - (k i : ℝ)| ≤ 5 at hi
    have hl := Int.floor_le (x i)
    have hu := Int.lt_floor_add_one (x i)
    apply Finset.mem_Icc.mpr
    constructor
    · exact_mod_cast (show (⌊x i⌋ : ℝ) - 5 ≤ k i by linarith [abs_le.mp hi])
    · have hh : k i < ⌊x i⌋ + 6 := by
        exact_mod_cast (show (k i : ℝ) < (⌊x i⌋ : ℝ) + 6 by linarith [abs_le.mp hi])
      omega
  have hcard : S.card = 11 ^ n := by
    simp [S, Fintype.card_piFinset, Int.card_Icc, show ∀ z : ℤ, z + 5 + 1 - (z - 5) = 11 by omega]
  rw [tsum_eq_sum (s := S) (fun k hk => Set.indicator_of_notMem (fun hx => hk (hS k hx)) _)]
  calc
    _ ≤ ∑ k ∈ S, a := Finset.sum_le_sum fun k _ => Set.indicator_le_self _ _ x
    _ = (11 : ℝ≥0∞) ^ n * a := by simp [hcard]

theorem tsum_lintegral_enlargedCube_le {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hu : Measurable u) :
    (∑' k : Fin n → ℤ, ∫⁻ x in translatedCube n 5 k, u x) ≤
      (11 : ℝ≥0∞) ^ n * ∫⁻ x, u x := by
  simp_rw [← lintegral_indicator (measurableSet_translatedCube n 5 _)]
  rw [← lintegral_tsum fun k => (hu.indicator (measurableSet_translatedCube n 5 k)).aemeasurable,
    ← lintegral_const_mul' _ _ (by finiteness)]
  apply lintegral_mono
  intro x
  exact enlarged_cube_multiplicity x (u x)

noncomputable def cubeSpacetimeMeasure (n : ℕ) (k : Fin n → ℤ) :
    Measure (ℝ × EuclideanSpace ℝ (Fin n)) :=
  (volume.restrict (Set.Icc (1 : ℝ) 2)).prod (volume.restrict (translatedCube n (1 / 2) k))


theorem eLpNorm_rpow_eq_lintegral {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {f : α → ℂ} {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤)
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ p.toReal = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop, ← ENNReal.rpow_mul]
  simp [ENNReal.toReal_ne_zero.mpr ⟨hp0, hptop⟩]


end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Assembly
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

theorem measurable_frequencyHalfWave_spacetime {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hm : Measurable f) (hf : Integrable f) :
    Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) := by
  have he : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      (fun q => (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹ *
        ∫ Y, semiclassicalWaveKernel volume φ h q.1 (q.2 - Y) * f Y) := by
    funext q
    exact (frequencyHalfWave_eq_integral_kernel hφ hs hh q.1 hf q.2).2
  rw [he]
  apply measurable_const.mul
  apply StronglyMeasurable.measurable
  apply StronglyMeasurable.integral_prod_right' (f := fun q :
    (ℝ × EuclideanSpace ℝ (Fin n)) × EuclideanSpace ℝ (Fin n) =>
      semiclassicalWaveKernel volume φ h q.1.1 (q.1.2 - q.2) * f q.2)
  apply Measurable.stronglyMeasurable
  exact ((continuous_semiclassicalWaveKernel_spacetime hφ hs h).measurable.comp
    ((measurable_fst.comp measurable_fst).prodMk
      ((measurable_snd.comp measurable_fst).sub measurable_snd))).mul
    (hm.comp measurable_snd)

theorem frequencyHalfWave_translate {n : ℕ}
    {φ f : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : Continuous φ)
    (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h) (hf : Integrable f)
    (c X : EuclideanSpace ℝ (Fin n)) (T : ℝ) :
    OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (fun Y => f (c + Y)) X =
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f (c + X) := by
  have hshift : Integrable (fun Y => f (c + Y)) :=
    (measurePreserving_add_left volume c).integrable_comp_of_integrable hf
  rw [(frequencyHalfWave_eq_integral_kernel hφ hs hh T hshift X).2,
    (frequencyHalfWave_eq_integral_kernel hφ hs hh T hf (c + X)).2]
  congr 1
  have hi := (measurePreserving_add_left volume c).integral_comp
    (Homeomorph.addLeft c).measurableEmbedding
    (fun Y => semiclassicalWaveKernel volume φ h T (c + X - Y) * f Y)
  simpa only [add_sub_add_left_eq_sub] using hi

theorem lintegral_translatedCube {n : ℕ} (u : EuclideanSpace ℝ (Fin n) → ℝ≥0∞)
    (r : ℝ) (k : Fin n → ℤ) :
    (∫⁻ X in coordinateCube n r, u (integerVector k + X)) =
      ∫⁻ X in translatedCube n r k, u X := by
  have hi := (measurePreserving_add_left volume (integerVector k)).setLIntegral_comp_preimage_emb
    (Homeomorph.addLeft (integerVector k)).measurableEmbedding u (translatedCube n r k)
  have he : (fun X => integerVector k + X) ⁻¹' translatedCube n r k = coordinateCube n r := by
    ext X
    simp [translatedCube, add_sub_cancel_left]
  rw [he] at hi
  exact hi

theorem eLpNorm_spacetime_translate {n : ℕ}
    {u : ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hu : Measurable u)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2))
      p (localSpacetimeMeasure volume) = eLpNorm u p (cubeSpacetimeMeasure n k) := by
  have hm : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) => u (q.1, integerVector k + q.2)) :=
    hu.comp (by fun_prop)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    localSpacetimeMeasure, cubeSpacetimeMeasure,
    lintegral_prod _ (hm.enorm.pow_const _).aemeasurable,
    lintegral_prod _ (hu.enorm.pow_const _).aemeasurable]
  congr 1
  apply lintegral_congr
  intro T
  exact lintegral_translatedCube (fun X => ‖u (T, X)‖ₑ ^ p.toReal) _ k

noncomputable def localizedData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (translatedCube n 5 k).indicator f

noncomputable def centeredData {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) := (coordinateCube n 5).indicator (fun X => f (integerVector k + X))

theorem centeredData_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (k : Fin n → ℤ) (X : EuclideanSpace ℝ (Fin n)) :
    centeredData f k X = localizedData f k (integerVector k + X) := by
  classical
  by_cases hx : X ∈ coordinateCube n 5
  · have hy : integerVector k + X ∈ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_mem hx, Set.indicator_of_mem hy]
  · have hy : integerVector k + X ∉ translatedCube n 5 k := by simpa [translatedCube] using hx
    simp only [centeredData, localizedData, Set.indicator_of_notMem hx, Set.indicator_of_notMem hy]

theorem eLpNorm_centeredData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (k : Fin n → ℤ) :
    eLpNorm (centeredData f k) p volume = eLpNorm f p (volume.restrict (translatedCube n 5 k)) := by
  rw [centeredData, eLpNorm_indicator_eq_eLpNorm_restrict (measurableSet_coordinateCube _ _)]
  have hm : Measurable (fun X => f (integerVector k + X)) := hf.comp (by fun_prop)
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  congr 1
  exact lintegral_translatedCube (fun x => ‖f x‖ₑ ^ p.toReal) 5 k

noncomputable def nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : Fin n → ℤ :=
  fun i => ⌊X i + 1 / 2⌋

theorem measurable_nearestCube {n : ℕ} : Measurable (@nearestCube n) := by
  apply measurable_pi_iff.mpr
  intro i
  unfold nearestCube
  fun_prop

theorem mem_nearestCube {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    X ∈ translatedCube n (1 / 2) (nearestCube X) := by
  intro i
  change |X i - (⌊X i + 1 / 2⌋ : ℝ)| ≤ 1 / 2
  exact abs_le.mpr ⟨by linarith [Int.floor_le (X i + 1 / 2)],
    by linarith [Int.lt_floor_add_one (X i + 1 / 2)]⟩

noncomputable def cubeAssembly {n : ℕ}
    (v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ)
    (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ := v (nearestCube q.2) q

theorem measurable_cubeAssembly {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) : Measurable (cubeAssembly v) := by
  classical
  have he : cubeAssembly v = fun q => ∑' k : Fin n → ℤ,
      {q : ℝ × EuclideanSpace ℝ (Fin n) | nearestCube q.2 = k}.indicator (v k) q := by
    funext q
    rw [tsum_eq_single (nearestCube q.2)]
    · simp [cubeAssembly]
    · intro k hk
      exact Set.indicator_of_notMem (by exact Ne.symm hk) _
  rw [he]
  apply Measurable.tsum
  intro k
  exact (hv k).indicator (measurableSet_eq_fun (measurable_nearestCube.comp measurable_snd) measurable_const)

theorem lintegral_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ}
    (hv : ∀ k, Measurable (v k)) (s : ℝ) :
    (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ s ∂cubeSpacetimeMeasure n k := by
  let W := fun k : Fin n → ℤ => fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
    {q | q.2 ∈ translatedCube n (1 / 2) k}.indicator (fun q => ‖v k q‖ₑ ^ s) q
  have hW (k) : Measurable (W k) :=
    ((hv k).enorm.pow_const _).indicator ((measurableSet_translatedCube _ _ _).preimage measurable_snd)
  have hp (q : ℝ × EuclideanSpace ℝ (Fin n)) : ‖cubeAssembly v q‖ₑ ^ s ≤ ∑' k, W k q := by
    calc
      _ = W (nearestCube q.2) q := by
        exact (Set.indicator_of_mem (show q ∈ {z : ℝ × EuclideanSpace ℝ (Fin n) |
          z.2 ∈ translatedCube n (1 / 2) (nearestCube q.2)} from mem_nearestCube q.2)
          (fun z => ‖v (nearestCube q.2) z‖ₑ ^ s)).symm
      _ ≤ _ := ENNReal.le_tsum (f := fun k => W k q) _
  apply (lintegral_mono hp).trans
  rw [lintegral_tsum fun k => (hW k).aemeasurable]
  apply le_of_eq
  congr 1
  funext k
  rw [lintegral_prod _ (hW k).aemeasurable]
  change _ = ∫⁻ q, ‖v k q‖ₑ ^ s ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod
    (volume.restrict (translatedCube n (1 / 2) k))
  rw [lintegral_prod _ ((hv k).enorm.pow_const _).aemeasurable]
  apply lintegral_congr
  intro T
  have he : (fun X => W k (T, X)) = (translatedCube n (1 / 2) k).indicator (fun X => ‖v k (T, X)‖ₑ ^ s) := by
    funext X
    rfl
  rw [he, lintegral_indicator (measurableSet_translatedCube _ _ _)]

theorem eLpNorm_cubeAssembly_le {n : ℕ}
    {v : (Fin n → ℤ) → ℝ × EuclideanSpace ℝ (Fin n) → ℂ} (hv : ∀ k, Measurable (v k))
    {f : EuclideanSpace ℝ (Fin n) → ℂ} (hf : Measurable f)
    {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hlocal : ∀ k : Fin n → ℤ, eLpNorm (v k) p (cubeSpacetimeMeasure n k) ≤
      A * eLpNorm f p (volume.restrict (translatedCube n 5 k))) :
    eLpNorm (cubeAssembly v) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  have hp : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
  have hi : (∫⁻ q, ‖cubeAssembly v q‖ₑ ^ p.toReal ∂(volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
      A ^ p.toReal * ((11 : ℝ≥0∞) ^ n * ∫⁻ x, ‖f x‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∑' k : Fin n → ℤ, ∫⁻ q, ‖v k q‖ₑ ^ p.toReal ∂cubeSpacetimeMeasure n k :=
        lintegral_cubeAssembly_le hv _
      _ ≤ ∑' k : Fin n → ℤ,
          A ^ p.toReal * ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := by
        apply ENNReal.tsum_le_tsum
        intro k
        have he := ENNReal.rpow_le_rpow (hlocal k) hp.le
        rw [eLpNorm_rpow_eq_lintegral hp0 hptop (hv k).aestronglyMeasurable,
          ENNReal.mul_rpow_of_nonneg _ _ hp.le,
          eLpNorm_rpow_eq_lintegral hp0 hptop hf.aestronglyMeasurable] at he
        exact he
      _ = A ^ p.toReal * ∑' k : Fin n → ℤ,
          ∫⁻ x in translatedCube n 5 k, ‖f x‖ₑ ^ p.toReal := ENNReal.tsum_mul_left
      _ ≤ _ := mul_le_mul_right (tsum_lintegral_enlargedCube_le (hf.enorm.pow_const _)) _
  have hroot := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    mul_one_div_cancel hp.ne', ENNReal.rpow_one] at hroot
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  simpa only [mul_assoc] using hroot

theorem measurable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Measurable f) (k : Fin n → ℤ) : Measurable (localizedData f k) :=
  hf.indicator (measurableSet_translatedCube _ _ _)

theorem integrable_localizedData {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hf : MemLp f p volume) (k : Fin n → ℤ) :
    Integrable (localizedData f k) := by
  have hL : MemLp (localizedData f k) p volume :=
    hf.indicator (measurableSet_translatedCube n 5 k)
  have hvol : volume (translatedCube n 5 k) < ⊤ := by
    have he : volume (translatedCube n 5 k) = volume (coordinateCube n 5) := by
      exact (measurePreserving_sub_right volume (integerVector k)).measure_preimage
        (measurableSet_coordinateCube _ _).nullMeasurableSet
    rw [he, volume_coordinateCube]
    finiteness
  exact integrable_of_memLp_of_ae_support (measurableSet_translatedCube n 5 k) hvol hp hL
    (Filter.Eventually.of_forall fun X hX => Set.support_indicator_subset hX)

noncomputable def nearWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) : ℝ × EuclideanSpace ℝ (Fin n) → ℂ :=
  cubeAssembly fun k q => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2

/-- The near-input part of the actual Euclidean half-wave satisfies the
global periodic-to-Euclidean estimate after bounded-overlap summation. -/
theorem nearWave_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → MemLp f p volume →
      eLpNorm (nearWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B + ENNReal.ofReal (C * h ^ N)) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := local_bound_of_periodic_bound hφ hs hzero N
  refine ⟨C, hC, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hf
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hmeas (k : Fin n → ℤ) : Measurable (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 (localizedData f k) q.2) :=
    measurable_frequencyHalfWave_spacetime hφ.continuous hs hh
      (measurable_localizedData hm k) (integrable_localizedData hp hf k)
  apply eLpNorm_cubeAssembly_le hmeas hm hp0 hptop
  intro k
  have hmc : Measurable (centeredData f k) :=
    (hm.comp (by fun_prop)).indicator (measurableSet_coordinateCube n 5)
  have hpc : MemLp (centeredData f k) p volume := by
    refine ⟨hmc.aestronglyMeasurable, ?_⟩
    rw [eLpNorm_centeredData hm hp0 hptop]
    exact (hf.mono_measure Measure.restrict_le_self).eLpNorm_lt_top
  have hc := hb p hp hptop h hh hh₁ B hper (centeredData f k) hmc hpc
    (Set.support_indicator_subset)
  rw [eLpNorm_centeredData hm hp0 hptop] at hc
  rw [← eLpNorm_spacetime_translate (hmeas k) hp0 hptop k]
  convert hc using 1
  congr 1
  funext q
  have he : centeredData f k = fun X => localizedData f k (integerVector k + X) :=
    funext (centeredData_eq f k)
  rw [he]
  exact (frequencyHalfWave_translate hφ.continuous hs hh (integrable_localizedData hp hf k)
    (integerVector k) q.2 q.1).symm

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Far
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable def spatialTailWeight {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (1 + ‖X‖) ^ (-(n + 1 : ℝ))

theorem spatialTailWeight_nonneg {n : ℕ} (X : EuclideanSpace ℝ (Fin n)) :
    0 ≤ spatialTailWeight X := by unfold spatialTailWeight; positivity

theorem integrable_spatialTailWeight (n : ℕ) :
    Integrable (@spatialTailWeight n) := by
  apply integrable_one_add_norm
  simp only [finrank_euclideanSpace, Fintype.card_fin]
  linarith

theorem far_input_separation {n : ℕ} {k : Fin n → ℤ}
    {X Y : EuclideanSpace ℝ (Fin n)} (hX : X ∈ translatedCube n (1 / 2) k)
    (hY : Y ∉ translatedCube n 5 k) : 3 ≤ ‖X - Y‖ := by
  have hn : ¬ ∀ i, |Y i - (k i : ℝ)| ≤ 5 := hY
  push Not at hn
  obtain ⟨i, hi⟩ := hn
  have hx := hX i
  change |X i - (k i : ℝ)| ≤ 1 / 2 at hx
  have hd : |Y i - (k i : ℝ)| ≤ |X i - Y i| + |X i - (k i : ℝ)| := by
    have he : Y i - (k i : ℝ) = -(X i - Y i) + (X i - (k i : ℝ)) := by ring
    rw [he]
    simpa only [abs_neg] using abs_add_le (-(X i - Y i)) (X i - (k i : ℝ))
  have hcoord : |X i - Y i| ≤ ‖X - Y‖ := by
    simpa only [PiLp.sub_apply, Real.norm_eq_abs] using PiLp.norm_apply_le (X - Y) i
  linarith

noncomputable def farWave {n : ℕ} (φ : EuclideanSpace ℝ (Fin n) → ℂ) (h : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (q : ℝ × EuclideanSpace ℝ (Fin n)) : ℂ :=
  OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2 - nearWave φ h f q

theorem measurable_nearWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (nearWave φ h f) := by
  apply measurable_cubeAssembly
  intro k
  exact measurable_frequencyHalfWave_spacetime hφ hs hh (measurable_localizedData hm k)
    (hf.indicator (measurableSet_translatedCube _ _ _))

theorem measurable_farWave {n : ℕ} {φ f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hφ : Continuous φ) (hs : HasCompactSupport φ) {h : ℝ} (hh : 0 < h)
    (hm : Measurable f) (hf : Integrable f) : Measurable (farWave φ h f) :=
  (measurable_frequencyHalfWave_spacetime hφ hs hh hm hf).sub
    (measurable_nearWave hφ hs hh hm hf)

theorem farWave_pointwise_majorant {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Integrable f →
      ∀ h T : ℝ, 0 < h → h ≤ 1 → 0 ≤ T → T ≤ 2 → ∀ X,
      ‖farWave φ h f (T, X)‖ₑ ≤ ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Z, ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ := by
  obtain ⟨C, hC, hb⟩ := waveTail_uniform_majorant (μ := volume) hφ hzero hs N
  let P : ℂ := (((2 * Real.pi : ℝ) : ℂ) ^ n)⁻¹
  refine ⟨‖P‖ * C, mul_nonneg (norm_nonneg P) hC, ?_⟩
  intro f hf h T hh hh₁ hT₀ hT₁ X
  let k := nearestCube X
  have hfk : Integrable (localizedData f k) := hf.indicator (measurableSet_translatedCube _ _ _)
  have hK := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).1
  have hKk := (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).1
  have he : farWave φ h f (T, X) = P * ∫ Y,
      semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y) := by
    change OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T f X - OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h T (localizedData f k) X = _
    rw [(frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hf X).2,
      (frequencyHalfWave_eq_integral_kernel hφ.continuous hs hh T hfk X).2]
    simp_rw [mul_sub]
    rw [integral_sub hK hKk]
    ring
  have hpoint (Y : EuclideanSpace ℝ (Fin n)) :
      ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ ≤
        ENNReal.ofReal (C * h ^ N) * (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
    by_cases hY : Y ∈ translatedCube n 5 k
    · simp [localizedData, Set.indicator_of_mem hY]
    · have hsep := far_input_separation (mem_nearestCube X) hY
      have hnorm := hb T h hT₀ hT₁ hh hh₁ (X - Y)
      rw [waveTail, Set.indicator_of_mem
        (show X - Y ∈ {Z : EuclideanSpace ℝ (Fin n) | 3 ≤ ‖Z‖} from hsep)] at hnorm
      simp only [finrank_euclideanSpace, Fintype.card_fin] at hnorm
      have hn := ENNReal.ofReal_le_ofReal hnorm
      rw [ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N)), ofReal_norm] at hn
      simp only [localizedData, Set.indicator_of_notMem hY, sub_zero, enorm_mul]
      exact (mul_le_mul' hn (le_refl ‖f Y‖ₑ)).trans_eq (mul_assoc _ _ _)
  rw [he, enorm_mul]
  calc
    _ ≤ ‖P‖ₑ * ∫⁻ Y,
        ‖semiclassicalWaveKernel volume φ h T (X - Y) * (f Y - localizedData f k Y)‖ₑ := by
      gcongr
      exact enorm_integral_le_lintegral_enorm _
    _ ≤ ‖P‖ₑ * (ENNReal.ofReal (C * h ^ N) *
        ∫⁻ Y, ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := by
      gcongr
      calc
        _ ≤ ∫⁻ Y, ENNReal.ofReal (C * h ^ N) *
            (ENNReal.ofReal (spatialTailWeight (X - Y)) * ‖f Y‖ₑ) := lintegral_mono hpoint
        _ = _ := lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = _ := by
      have hi := lintegral_sub_left_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
        (fun Z => ENNReal.ofReal (spatialTailWeight Z) * ‖f (X - Z)‖ₑ) X
      simp only [sub_sub_cancel] at hi
      rw [hi, ← mul_assoc, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg P)]
      congr 2
      ring

theorem eLpNorm_le_of_enorm_convolution_bound {n : ℕ}
    {g f : EuclideanSpace ℝ (Fin n) → ℂ} (hg : Measurable g) (hf : Measurable f)
    {w : EuclideanSpace ℝ (Fin n) → ℝ≥0∞} (hw : Measurable w)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hptop : p ≠ ⊤) (A : ℝ≥0∞)
    (hb : ∀ X, ‖g X‖ₑ ≤ A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) :
    eLpNorm g p volume ≤ A * (∫⁻ Z, w Z) * eLpNorm f p volume := by
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hpr : 1 ≤ p.toReal := by
    simpa only [ENNReal.toReal_one] using (ENNReal.toReal_le_toReal ENNReal.one_ne_top hptop).mpr hp
  have hpos : 0 < p.toReal := lt_of_lt_of_le zero_lt_one hpr
  have hi : (∫⁻ X, ‖g X‖ₑ ^ p.toReal) ≤
      A ^ p.toReal * ((∫⁻ Z, w Z) ^ p.toReal * ∫⁻ X, ‖f X‖ₑ ^ p.toReal) := by
    calc
      _ ≤ ∫⁻ X, (A * ∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal :=
        lintegral_mono fun X => ENNReal.rpow_le_rpow (hb X) hpos.le
      _ = A ^ p.toReal * ∫⁻ X, (∫⁻ Z, w Z * ‖f (X - Z)‖ₑ) ^ p.toReal := by
        simp_rw [ENNReal.mul_rpow_of_nonneg _ _ hpos.le]
        apply lintegral_const_mul''
        fun_prop
      _ ≤ _ := mul_le_mul_right (lintegral_convolution_rpow_le hw hf.enorm hpr) _
  have hr := ENNReal.rpow_le_rpow hi (show 0 ≤ 1 / p.toReal by positivity)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, mul_one_div_cancel hpos.ne', ENNReal.rpow_one, ENNReal.rpow_one] at hr
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop,
    eLpNorm_eq_lintegral_rpow_enorm_toReal hp0 hptop]
  simpa only [mul_assoc] using hr

/-- The actual cube-dependent far-input remainder is negligible in global
space-time `Lᵖ`, not merely its fixed-kernel proxy. -/
theorem farWave_spacetime_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f →
      ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ → ∀ h : ℝ, 0 < h → h ≤ 1 →
      eLpNorm (farWave φ h f) p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        ENNReal.ofReal (C * h ^ N) * eLpNorm f p volume := by
  obtain ⟨C, hC, hb⟩ := farWave_pointwise_majorant hφ hs hzero N
  let D : ℝ := ∫ Z : EuclideanSpace ℝ (Fin n), spatialTailWeight Z
  have hD : 0 ≤ D := integral_nonneg spatialTailWeight_nonneg
  have hweight : Measurable (fun Z : EuclideanSpace ℝ (Fin n) => ENNReal.ofReal (spatialTailWeight Z)) := by
    unfold spatialTailWeight
    fun_prop
  have hmass : (∫⁻ Z : EuclideanSpace ℝ (Fin n), ENNReal.ofReal (spatialTailWeight Z)) =
      ENNReal.ofReal D := (ofReal_integral_eq_lintegral_ofReal (integrable_spatialTailWeight n)
        (Filter.Eventually.of_forall spatialTailWeight_nonneg)).symm
  refine ⟨C * D, mul_nonneg hC hD, ?_⟩
  intro f hm hf p hp hptop h hh hh₁
  have hp0 : p ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hp)
  have hg := measurable_farWave hφ.continuous hs hh hm hf
  apply eLpNorm_prod_le_of_slice_bound (by norm_num [Real.volume_Icc]) hg.aestronglyMeasurable hp0 hptop
  filter_upwards [ae_restrict_mem measurableSet_Icc] with T hT
  have he := eLpNorm_le_of_enorm_convolution_bound
    (hg.comp (measurable_const.prodMk measurable_id)) hm hweight hp hptop
    (ENNReal.ofReal (C * h ^ N)) (hb f hf h T hh hh₁ (by linarith [hT.1]) hT.2)
  rw [hmass, ← ENNReal.ofReal_mul (mul_nonneg hC (pow_nonneg hh.le N))] at he
  have heq : C * h ^ N * D = C * D * h ^ N := by ring
  simpa only [heq, Function.comp_def, id_eq] using he

end OAI.Analysis.Fourier.WavePackets
end

-- OAI.Analysis.Fourier.WavePackets.Euclidean
section
namespace OAI.Analysis.Fourier.WavePackets

open _root_.MeasureTheory
open scoped ENNReal ContDiff

noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩
local instance : Measure.IsAddHaarMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (Measure.IsAddHaarMeasure AddCircle.haarAddCircle)
local instance : IsProbabilityMeasure (volume : Measure UnitAddCircle) :=
  inferInstanceAs (IsProbabilityMeasure AddCircle.haarAddCircle)

/-- Full Euclidean transfer for the actual half-wave. The hypothesis is
precisely a periodic operator estimate; all Fourier normalization,
periodization, off-cone estimates and cube summation are proved here.
The main coefficient is `11^(n/p) B`, with an arbitrarily small power error. -/
theorem euclidean_bound_of_periodic_bound {n : ℕ}
    {φ : EuclideanSpace ℝ (Fin n) → ℂ} (hφ : ContDiff ℝ ∞ φ)
    (hs : HasCompactSupport φ) (hzero : (0 : EuclideanSpace ℝ (Fin n)) ∉ tsupport φ) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (p : ℝ≥0∞), 1 ≤ p → p ≠ ⊤ →
      ∀ h : ℝ, 0 < h → h ≤ 1 → ∀ B : ℝ≥0∞,
      (∀ g : UnitAddTorus (Fin n) → ℂ, Measurable g → MemLp g p volume →
        eLpNorm (fun q : ℝ × UnitAddTorus (Fin n) => periodicHalfWave φ h q.1 g q.2)
          p (periodicSpacetimeMeasure n) ≤ B * eLpNorm g p volume) →
      ∀ f : EuclideanSpace ℝ (Fin n) → ℂ, Measurable f → Integrable f → MemLp f p volume →
      eLpNorm (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2)
        p ((volume.restrict (Set.Icc (1 : ℝ) 2)).prod volume) ≤
        (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal (C * h ^ N)) * eLpNorm f p volume := by
  obtain ⟨C₁, hC₁, hnear⟩ := nearWave_bound_of_periodic_bound hφ hs hzero N
  obtain ⟨C₂, hC₂, hfar⟩ := farWave_spacetime_bound hφ hs hzero N
  refine ⟨C₁ * 11 ^ n + C₂, add_nonneg (mul_nonneg hC₁ (by positivity)) hC₂, ?_⟩
  intro p hp hptop h hh hh₁ B hper f hm hfi hf
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have herr : ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
      ENNReal.ofReal (C₂ * h ^ N) ≤ ENNReal.ofReal ((C₁ * 11 ^ n + C₂) * h ^ N) := by
    calc
      _ ≤ ENNReal.ofReal (C₁ * h ^ N) * (11 : ℝ≥0∞) ^ n + ENNReal.ofReal (C₂ * h ^ N) := by gcongr
      _ = _ := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul (mul_nonneg hC₁ (pow_nonneg hh.le N)),
          ← ENNReal.ofReal_add (mul_nonneg (mul_nonneg hC₁ (pow_nonneg hh.le N)) (by positivity))
            (mul_nonneg hC₂ (pow_nonneg hh.le N))]
        congr 1
        ring
  have heq : (fun q : ℝ × EuclideanSpace ℝ (Fin n) => OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) =
      nearWave φ h f + farWave φ h f := by
    funext q
    simp [farWave]
  rw [heq]
  apply (eLpNorm_add_le (measurable_nearWave hφ.continuous hs hh hm hfi).aestronglyMeasurable
    (measurable_farWave hφ.continuous hs hh hm hfi).aestronglyMeasurable hp).trans
  apply (add_le_add (hnear p hp hptop h hh hh₁ B hper f hm hf)
    (hfar f hm hfi p hp hptop h hh hh₁)).trans
  calc
    _ = (B * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
        (ENNReal.ofReal (C₁ * h ^ N) * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) +
          ENNReal.ofReal (C₂ * h ^ N))) * eLpNorm f p volume := by ring
    _ ≤ _ := mul_le_mul' (add_le_add le_rfl herr) le_rfl

end OAI.Analysis.Fourier.WavePackets
end

/-! ## Fixed-scale torus-to-Euclidean transfer (target step)
Adapted from openai/math@3344da59991ed94f9ba711217b29c1d760badfa6 (Apache-2.0):
`WavePackets/Euclidean.lean` (`euclidean_bound_of_periodic_bound`, `N = 0`) and the
product-swap/measurability argument of `WavePackets/Logarithmic.lean`. -/
section TransferStep
open MeasureTheory OMA.S_wpc_local_smoothing_conjecture
open scoped ContDiff ENNReal
noncomputable local instance : MeasureSpace UnitAddCircle := ⟨AddCircle.haarAddCircle⟩

theorem OMA.solution :
    OMA.R_wpc_local_smoothing_conjecture_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n hn φ hφ hs hzero p freq periodicW torusBound euclideanW
  obtain ⟨C, hC, hb⟩ :=
    OAI.Analysis.Fourier.WavePackets.euclidean_bound_of_periodic_bound hφ hs hzero 0
  refine ⟨11 ^ n, C, by positivity, hC, ?_⟩
  intro h hh hh₁ A hA hper f
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hpr : 1 ≤ 2 * (n : ℝ) / (n - 1) := by
    apply (le_div_iff₀ (by linarith)).mpr
    linarith
  have hp : (1 : ℝ≥0∞) ≤ p := by
    simpa [p] using ENNReal.ofReal_le_ofReal hpr
  have hptop : p ≠ ⊤ := ENNReal.ofReal_ne_top
  have he := hb p hp hptop h hh hh₁ (ENNReal.ofReal A) hper f f.continuous.measurable
    f.integrable (f.memLp p volume)
  simp only [pow_zero, mul_one] at he
  have ha : ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) ≤ (11 : ℝ≥0∞) ^ n := by
    calc
      _ ≤ ((11 : ℝ≥0∞) ^ n) ^ (1 : ℝ) := by
        apply ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ (by norm_num))
        linarith [OAI.Analysis.Fourier.WavePackets.one_sub_inv_toReal_nonneg hp]
      _ = _ := ENNReal.rpow_one _
  have hcoef : ENNReal.ofReal A * ((11 : ℝ≥0∞) ^ n) ^ (1 / p.toReal) + ENNReal.ofReal C ≤
      ENNReal.ofReal (11 ^ n * A + C) := by
    calc
      _ ≤ ENNReal.ofReal A * (11 : ℝ≥0∞) ^ n + ENNReal.ofReal C := by gcongr
      _ = _ := by
        rw [show (11 : ℝ≥0∞) ^ n = ENNReal.ofReal ((11 : ℝ) ^ n) by
          rw [ENNReal.ofReal_pow (by norm_num)]; norm_num]
        rw [← ENNReal.ofReal_mul hA, ← ENNReal.ofReal_add (by positivity) hC, mul_comm A]
  have hm := OAI.Analysis.Fourier.WavePackets.measurable_frequencyHalfWave_spacetime
    hφ.continuous hs hh f.continuous.measurable f.integrable
  have hswap := eLpNorm_comp_measurePreserving (p := p) hm.aestronglyMeasurable
    (Measure.measurePreserving_swap (μ := (volume : Measure (EuclideanSpace ℝ (Fin n))))
      (ν := volume.restrict (Set.Icc (1 : ℝ) 2)))
  have key : euclideanW h f = (fun q : ℝ × EuclideanSpace ℝ (Fin n) =>
      OAI.Analysis.Fourier.LocalSmoothing.frequencyHalfWave φ h q.1 f q.2) ∘ Prod.swap := rfl
  have hnorm : eLpNorm (euclideanW h f) p (observationMeasure n) ≤
      ENNReal.ofReal (11 ^ n * A + C) * eLpNorm f p volume := by
    rw [key, observationMeasure, hswap]
    exact he.trans (mul_le_mul' hcoef le_rfl)
  refine ⟨⟨?_, hnorm.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (f.memLp p volume).eLpNorm_lt_top)⟩, hnorm⟩
  rw [key]
  exact (hm.comp measurable_swap).aestronglyMeasurable

end TransferStep
