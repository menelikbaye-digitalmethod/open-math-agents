import OMAStatements.S_mo_360607

open Set Filter MeasureTheory
open scoped Topology NNReal ENNReal

namespace LipAux

open OMA.S_mo_360607

lemma measurable_grad {d : ℕ} (f : E d → ℝ) : Measurable (gradient f) := by
  have hc : Continuous (InnerProductSpace.toDual ℝ (E d)).symm :=
    (InnerProductSpace.toDual ℝ (E d)).symm.continuous
  exact hc.measurable.comp (measurable_fderiv ℝ f)

lemma grad_bound {d : ℕ} {f : E d → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) (x : E d) :
    ‖gradient f x‖ ≤ K := by
  rw [gradient, LinearIsometryEquiv.norm_map]
  exact norm_fderiv_le_of_lipschitz ℝ h

lemma grad_memLp {d : ℕ} (f : LipZero d) : MemLp (gradient f.val) ∞ volume := by
  obtain ⟨K, hK⟩ := f.property.2
  exact memLp_top_of_bound (measurable_grad f.val).aestronglyMeasurable K
    (.of_forall (grad_bound hK))

lemma norm_le_of_ae {d : ℕ} (f : LipZero d)
    (h : ∀ᵐ x ∂(volume : Measure (E d)), ‖gradient f.val x‖ ≤ 1) :
    gradNorm f ≤ 1 := by
  rw [gradNorm, ← toReal_eLpNorm (grad_memLp f).aestronglyMeasurable, eLpNorm_exponent_top]
  simpa using ENNReal.toReal_mono ENNReal.ofReal_lt_top.ne (eLpNormEssSup_le_of_ae_bound h)

lemma integrable_pairing {d : ℕ} {f : E d → ℝ} {K : ℝ≥0} (hf : LipschitzWith K f)
    {u : E d → E d} (hu : Integrable u volume) :
    Integrable (fun x => inner ℝ (gradient f x) (u x)) volume := by
  refine (hu.norm.const_mul (K : ℝ)).mono' ?_ (.of_forall fun x => ?_)
  · exact (measurable_grad f).aemeasurable.inner hu.aemeasurable |>.aestronglyMeasurable
  · exact (norm_inner_le_norm (𝕜 := ℝ) _ _).trans
      (mul_le_mul_of_nonneg_right (grad_bound hf x) (norm_nonneg _))

lemma finite_region {d : ℕ} (f : LipZero d) (hf : ¬ gradNorm f ≤ 1) :
    ∃ s : Set (E d), MeasurableSet s ∧ volume s ≠ 0 ∧ volume s ≠ ∞ ∧
      ∀ x ∈ s, 1 < ‖gradient f.val x‖ := by
  let V : Set (E d) := {x | 1 < ‖gradient f.val x‖}
  have hV : MeasurableSet V := measurableSet_lt measurable_const (measurable_grad f.val).norm
  have hpos : volume V ≠ 0 := by
    intro h
    apply hf
    apply norm_le_of_ae
    rw [ae_iff]
    simpa only [not_le] using h
  let S (n : ℕ) : Set (E d) := V ∩ spanningSets (volume : Measure (E d)) n
  have hunion : V = ⋃ n, S n := by
    simp only [S, ← inter_iUnion, iUnion_spanningSets, inter_univ]
  have hex : ∃ n, volume (S n) ≠ 0 := by
    by_contra! hn
    exact hpos (hunion ▸ measure_iUnion_null hn)
  obtain ⟨n, hn⟩ := hex
  refine ⟨S n, hV.inter (measurableSet_spanningSets _ _), hn, ?_,
    fun x hx => hx.1⟩
  exact ne_of_lt ((measure_mono inter_subset_right).trans_lt (measure_spanningSets_lt_top _ _))

lemma separates {d : ℕ} (f : LipZero d) (hf : ¬ gradNorm f ≤ 1) :
    ∃ (u : E d → E d) (ε : ℝ), Integrable u volume ∧ 0 < ε ∧
      ∀ g ∈ unitBall d, g ∉ testSet f u ε := by
  classical
  obtain ⟨s, hs, hspos, hsfin, hslarge⟩ := finite_region f hf
  obtain ⟨K, hK⟩ := f.property.2
  let u : E d → E d := s.indicator (gradient f.val)
  have hu : Integrable u volume := by
    apply IntegrableOn.integrable_indicator _ hs
    exact IntegrableOn.of_bound (lt_top_iff_ne_top.mpr hsfin)
      (measurable_grad f.val).aestronglyMeasurable K (.of_forall (grad_bound hK))
  let v (x : E d) : ℝ := inner ℝ (gradient f.val x) (u x) - ‖u x‖
  have hv : Integrable v volume := (integrable_pairing hK hu).sub hu.norm
  have hwithin (x : E d) (hx : x ∈ s) : 0 < v x := by
    have hlarge := hslarge x hx
    dsimp [v, u]
    rw [indicator_of_mem hx, real_inner_self_eq_norm_sq]
    have hprod := mul_pos (zero_lt_one.trans hlarge) (sub_pos.mpr hlarge)
    nlinarith only [hprod]
  have houtside (x : E d) (hx : x ∉ s) : v x = 0 := by
    simp [v, u, indicator_of_notMem hx]
  let ε := ∫ x, v x
  have hnonneg : 0 ≤ v := by
    intro x
    by_cases hx : x ∈ s
    · exact (hwithin x hx).le
    · rw [Pi.zero_apply, houtside x hx]
  have hε : 0 < ε := (integral_pos_iff_support_of_nonneg hnonneg hv).mpr
    ((pos_iff_ne_zero.mpr hspos).trans_le (measure_mono fun x hx => (hwithin x hx).ne'))
  refine ⟨u, ε, hu, hε, ?_⟩
  intro g hg hgu
  change gradNorm g ≤ 1 at hg
  change |∫ x, inner ℝ (gradient (f.val - g.val) x) (u x)| < ε at hgu
  obtain ⟨L, hL⟩ := g.property.2
  have hgnorm : ∀ᵐ x ∂(volume : Measure (E d)), ‖gradient g.val x‖ ≤ 1 :=
    (ae_le_lpNorm_exponent_top (grad_memLp g)).mono fun _ hx => hx.trans hg
  have hle : ∀ᵐ x ∂(volume : Measure (E d)),
      v x ≤ inner ℝ (gradient (f.val - g.val) x) (u x) := by
    filter_upwards [hK.ae_differentiableAt (μ := volume), hL.ae_differentiableAt (μ := volume), hgnorm] with x hfx hgx hg₁
    have hgrad : gradient (f.val - g.val) x = gradient f.val x - gradient g.val x := by
      simp only [gradient, fderiv_sub hfx hgx, map_sub]
    rw [hgrad, inner_sub_left]
    have hinner : inner ℝ (gradient g.val x) (u x) ≤ ‖u x‖ := calc
      _ ≤ ‖inner ℝ (gradient g.val x) (u x)‖ := le_abs_self _
      _ ≤ ‖gradient g.val x‖ * ‖u x‖ := norm_inner_le_norm _ _
      _ ≤ ‖u x‖ := by simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hg₁ (norm_nonneg (u x))
    exact sub_le_sub_left hinner _
  have hi := integral_mono_ae hv (integrable_pairing (hK.sub hL) hu) hle
  exact (not_lt_of_ge (hi.trans (le_abs_self _))) hgu

end LipAux

open OMA.S_mo_360607 LipAux

theorem OMA.solution : type_of% @OMA.S_mo_360607.main := by
  intro d
  refine ⟨1, ?_⟩
  rintro _ ⟨f, hf, rfl⟩
  by_contra h
  obtain ⟨u, ε, hu, hε, hsep⟩ := separates f h
  let : TopologicalSpace (LipZero d) := weakTopology d
  have ho : IsOpen (testSet f u ε) := TopologicalSpace.isOpen_generateFrom_of_mem ⟨f, u, ε, hu, hε, rfl⟩
  have hmem : f ∈ testSet f u ε := by
    simpa [testSet, gradient] using hε
  obtain ⟨g, hgu, hg⟩ := mem_closure_iff_nhds.mp hf _ (ho.mem_nhds hmem)
  exact hsep g hg hgu
