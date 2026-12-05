import OMAStatements.S_mo_386650

/-! Lipschitz continuity of cosine controls the histogram error uniformly on each bounded window. Dominated convergence makes that error vanish. Compactness retains the separation of approximate roots along a subsequence. -/

section
open MeasureTheory Filter Set Polynomial
open scoped Topology
noncomputable section
namespace OMA.S_mo_386650





lemma measurable_bin (K : ℕ) : Measurable (bin K) := by
  let lift (k : ℕ) : Fin ((K+1)^2+1) := ⟨min k ((K+1)^2), Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hm : Measurable (fun u : ℝ => ⌊((K:ℝ)+1)*|u|⌋₊) := by fun_prop
  exact (measurable_of_countable lift).comp hm

lemma measurable_snap (K : ℕ) : Measurable (snap K) := by
  unfold snap
  fun_prop (disch := exact measurable_bin _)

lemma tendsto_snap (u : ℝ) : Tendsto (fun K => snap K u) atTop (𝓝 |u|) := by
  have hl : ∀ᶠ K : ℕ in atTop, |u| ≤ (K:ℝ)+1 := by
    obtain ⟨N,hN⟩ := exists_nat_gt |u|
    filter_upwards [eventually_ge_atTop N] with K hK
    have : (N:ℝ) ≤ K := by exact_mod_cast hK
    linarith
  have near : ∀ᶠ K : ℕ in atTop, abs (snap K u - |u|) ≤ 1/((K:ℝ)+1) := by
    filter_upwards [hl] with K hK
    have h : 0 < (K:ℝ)+1 := by positivity
    have hfloor : ⌊((K:ℝ)+1)*|u|⌋₊ ≤ (K+1)^2 := by
      apply Nat.floor_le_of_le
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hK h.le]
    simp only [snap,bin,min_eq_left hfloor]
    have h1 := Nat.floor_le (show 0 ≤ ((K:ℝ)+1)*|u| by positivity)
    have h2 := Nat.lt_floor_add_one (((K:ℝ)+1)*|u|)
    rw [abs_le]
    constructor
    · field_simp
      nlinarith
    · field_simp
      nlinarith
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [near,(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with K h1 h2
  exact h1.trans_lt h2

variable {α : Type*} [MeasurableSpace α]
def signal (μ : Measure α) (f h : α → ℝ) (t : ℝ) :=
  ∫ x, f x * Real.cos (t * |h x|) ∂μ







theorem integral_snap (μ : Measure α) {f h : α → ℝ} (hf : Integrable f μ) (hh : Measurable h)
    (K : ℕ) (t : ℝ) :
    (histogram μ f h K).eval (Real.cos (t/((K:ℝ)+1))) =
      ∫ x, f x * Real.cos (t * snap K (h x)) ∂μ := by
  classical
  let w (j : Fin ((K+1)^2+1)) := Real.cos ((j.val:ℝ)*(t/((K:ℝ)+1)))
  let S (j : Fin ((K+1)^2+1)) := {x | bin K (h x) = j}
  have hs (j) : MeasurableSet (S j) := (measurable_bin K |>.comp hh) (measurableSet_singleton j)
  have hv (j) : Integrable (fun x => (S j).indicator f x * w j) μ := (hf.indicator (hs j)).mul_const _
  unfold histogram
  simp only [eval_finsetSum,eval_mul,eval_C,Polynomial.Chebyshev.T_real_cos,Int.cast_natCast]
  change ∑ j, mass μ f h K j * w j = _
  have hm (j) : mass μ f h K j = ∫ x, (S j).indicator f x ∂μ := (integral_indicator (hs j)).symm
  simp_rw [hm,←integral_mul_const]
  rw [←integral_finsetSum _ (fun j _ => hv j)]
  apply integral_congr_ae
  filter_upwards with x
  rw [Finset.sum_eq_single (bin K (h x))]
  · rw [Set.indicator_of_mem (show x ∈ S (bin K (h x)) from rfl)]
    congr 1
    unfold w snap
    congr 1
    ring
  · intro j _ hj
    simp [S,Set.indicator_of_notMem,hj.symm]
  · simp

end OMA.S_mo_386650
end

section
noncomputable section
open MeasureTheory Set
namespace OMA.S_mo_386650

private theorem cos_mul_abs (t x : ℝ) : Real.cos (t * |x|) = Real.cos (t*x) := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, mul_neg, Real.cos_neg]


theorem fourier_cos {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x) (t : ℝ) :
    (∫ x : ℝ, Complex.exp (((-(t*x) : ℝ) : ℂ) * Complex.I) * (f x : ℂ)) =
    ((∫ x : ℝ, f x * Real.cos (t*|x|) : ℝ) : ℂ) := by
  let phase (x : ℝ) := Complex.exp (((-(t*x) : ℝ) : ℂ) * Complex.I)
  have hi : Integrable (fun x => phase x * (f x : ℂ)) := by
    refine hf.ofReal.bdd_mul (c := 1) ?_ ?_
    · exact (show Continuous phase by unfold phase; fun_prop).aestronglyMeasurable
    · filter_upwards with x
      exact (Complex.norm_exp_ofReal_mul_I _).le
  have ho : (∫ x : ℝ, Real.sin (-(t*x)) * f x) = 0 := by
    let s := fun x : ℝ => Real.sin (-(t*x)) * f x
    have h : ∀ x, s (-x) = -s x := by
      intro x
      simp only [s, he x, mul_neg, neg_neg, Real.sin_neg, neg_mul]
    have eq := integral_neg_eq_self (μ := volume) s
    change (∫ x : ℝ, s (-x)) = ∫ x : ℝ, s x at eq
    simp only [h, integral_neg] at eq
    change (∫ x : ℝ, s x) = 0
    linarith
  change (∫ x : ℝ, phase x * (f x : ℂ)) = _
  apply Complex.ext
  · change RCLike.re (∫ x : ℝ, phase x * (f x : ℂ)) = _
    rw [← integral_re hi, Complex.ofReal_re]
    apply integral_congr_ae
    filter_upwards with x
    change (phase x * (f x : ℂ)).re = _
    simp only [phase, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.exp_ofReal_mul_I_re, Real.cos_neg, cos_mul_abs]
    exact mul_comm _ _
  · change RCLike.im (∫ x : ℝ, phase x * (f x : ℂ)) = _
    rw [← integral_im hi, Complex.ofReal_im, ← ho]
    apply integral_congr_ae
    filter_upwards with x
    change (phase x * (f x : ℂ)).im = _
    simp only [phase, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
      Complex.exp_ofReal_mul_I_im]


theorem mathlib_fourier_cos {f : ℝ → ℝ} (hf : Integrable f) (he : ∀ x, f (-x) = f x)
    (ω : ℝ) :
    FourierTransform.fourier (fun x => (f x : ℂ)) ω =
      ((∫ x : ℝ, f x * Real.cos ((2 * Real.pi * ω) * |x|) : ℝ) : ℂ) := by
  rw [Real.fourier_real_eq_integral_exp_smul, ← fourier_cos hf he]
  apply integral_congr_ae
  filter_upwards with x
  simp only [smul_eq_mul]
  rw [show -2 * Real.pi * x * ω = -(2 * Real.pi * ω * x) by ring]













theorem radialWeight_integrable {f : ℝ → ℝ}
    (hf : IntegrableOn (fun r => r*f r) (Ioi 0)) :
    Integrable (radialWeight f) (radialDomain.prod angleDomain) :=
  (hf.comp_fst angleDomain).div_const _


theorem hankel_as_cosine {f : ℝ → ℝ} (hf : IntegrableOn (fun r => r*f r) (Ioi 0)) (t : ℝ) :
    (∫ r in Ioi (0:ℝ), r*f r*besselZero (t*r)) =
      ∫ z : ℝ × ℝ, radialWeight f z * Real.cos (t * radialProjection z)
        ∂(radialDomain.prod angleDomain) := by
  have hi : Integrable (fun z : ℝ × ℝ => radialWeight f z * Real.cos (t*radialProjection z))
      (radialDomain.prod angleDomain) := by
    refine (radialWeight_integrable hf).mul_bdd (c := 1) ?_ ?_
    · exact (show Continuous (fun z : ℝ × ℝ => Real.cos (t * radialProjection z)) by
          unfold radialProjection; fun_prop).aestronglyMeasurable
    · filter_upwards with z
      exact Real.abs_cos_le_one _
  rw [integral_prod _ hi]
  apply integral_congr_ae
  filter_upwards with r
  simp only [radialWeight, radialProjection, besselZero, ← mul_assoc,
    intervalIntegral.integral_of_le (show 0 ≤ 2*Real.pi by positivity)]
  rw [integral_const_mul]
  unfold angleDomain
  ring

theorem measurable_radialProjection : Measurable radialProjection :=
  (show Continuous radialProjection by unfold radialProjection; fun_prop).measurable

theorem hankel_as_cosine_abs {f : ℝ → ℝ} (hf : IntegrableOn (fun r => r*f r) (Ioi 0)) (t : ℝ) :
    (∫ r in Ioi (0:ℝ), r*f r*besselZero (t*r)) =
      ∫ z : ℝ × ℝ, radialWeight f z * Real.cos (t * |radialProjection z|)
        ∂(radialDomain.prod angleDomain) := by
  simpa only [cos_mul_abs] using hankel_as_cosine hf t

end OMA.S_mo_386650
end

section
noncomputable section
open Filter Set Topology
namespace OMA.S_mo_386650




theorem count_criterion {n : ℕ} (D : Set ℝ) (hD : IsClosed D) (F : ℝ → ℝ)
    (P : ℕ → ℝ → ℝ) (E : ℝ → ℕ → ℝ) (hc : Continuous F)
    (he : ∀ B, Tendsto (E B) atTop (𝓝 0))
    (hb : ∀ B t, |t| ≤ |B| → ∀ K, |F t - P K t| ≤ E B K) :
    (∃ x : Fin n → ℝ, Function.Injective x ∧ ∀ i, x i ∈ D ∧ F (x i) = 0) ↔
      polynomialTest n D P E := by
  classical
  constructor
  · rintro ⟨x, hxi, hx⟩
    obtain ⟨B, hB⟩ := exists_nat_ge (∑ i, |x i|)
    have bound (i : Fin n) : |x i| ≤ (B : ℝ) :=
      (Finset.single_le_sum (fun j _ => abs_nonneg (x j)) (Finset.mem_univ i)).trans hB
    have hs : ∀ᶠ δ : ℝ in 𝓝 0, ∀ i j, i ≠ j → δ ≤ |x i - x j| := by
      refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases hij : i = j
      · exact .of_forall fun _ h => (h hij).elim
      · have hp : 0 < |x i-x j| := abs_pos.mpr (sub_ne_zero.mpr (hxi.ne hij))
        filter_upwards [gt_mem_nhds hp] with δ hδ _
        exact hδ.le
    have hs' := hs.filter_mono (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    have hp : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hsep⟩ := (hp.and hs').exists
    refine ⟨B, δ, hδ, fun K => ⟨x, fun i => ⟨(hx i).1, bound i, ?_⟩, hsep⟩⟩
    simpa only [(hx i).2, zero_sub, abs_neg] using
      hb (B:ℝ) (x i) (by simpa using bound i) K
  · rintro ⟨B, δ, hδ, hy⟩
    choose y hy1 hy2 using hy
    let z (k : ℕ) (i : Fin n) : Set.Icc (-(B:ℝ)) B :=
      ⟨y k i, abs_le.mp (hy1 k i).2.1⟩
    obtain ⟨w, φ, hφ, hw⟩ := CompactSpace.tendsto_subseq z
    let x (i : Fin n) : ℝ := w i
    have ht (i : Fin n) : Tendsto (fun k => y (φ k) i) atTop (𝓝 (x i)) :=
      continuous_subtype_val.continuousAt.tendsto.comp ((continuous_apply i).continuousAt.tendsto.comp hw)
    refine ⟨x, ?_, ?_⟩
    · intro i j hij
      by_contra hne
      have hpos : δ ≤ |x i-x j| :=
        le_of_tendsto_of_tendsto' tendsto_const_nhds ((ht i).sub (ht j)).abs fun k => hy2 (φ k) i j hne
      rw [hij, sub_self, abs_zero] at hpos
      exact (not_le_of_gt hδ) hpos
    · intro i
      refine ⟨hD.mem_of_tendsto (ht i) (.of_forall fun k => (hy1 (φ k) i).1), ?_⟩
      have htE := (he (B:ℝ)).comp hφ.tendsto_atTop
      have hlim := (hc.continuousAt.tendsto.comp (ht i)).abs
      have hbound (k : ℕ) : |F (y (φ k) i)| ≤ E (B:ℝ) (φ k) + E (B:ℝ) (φ k) := by
        let v := y (φ k) i
        have ha := hb (B:ℝ) v (by simpa [v] using (hy1 (φ k) i).2.1) (φ k)
        have hb' := (hy1 (φ k) i).2.2
        calc
          |F v| = |F v - P (φ k) v + P (φ k) v| := by ring_nf
          _ ≤ |F v-P (φ k) v| + |P (φ k) v| := abs_add_le _ _
          _ ≤ _ := add_le_add ha hb'
      have hend : |F (x i)| ≤ 0 + 0 := le_of_tendsto_of_tendsto' hlim (htE.add htE) hbound
      exact abs_nonpos_iff.mp (by simpa using hend)

end OMA.S_mo_386650
end

section
open MeasureTheory Filter Set Polynomial
open scoped Topology
noncomputable section
namespace OMA.S_mo_386650
variable {α : Type*} [MeasurableSpace α] {μ : Measure α} {f h : α → ℝ}

private lemma int_cos (hf : Integrable f μ) {g : α → ℝ} (hg : Measurable g) :
    Integrable (fun x => f x * Real.cos (g x)) μ := by
  apply hf.abs.mono' (hf.aestronglyMeasurable.mul (Real.continuous_cos.measurable.comp hg).aestronglyMeasurable)
  filter_upwards with x
  simpa [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (g x)) (abs_nonneg (f x))

theorem continuous_signal (hf : Integrable f μ) (hh : Measurable h) :
    Continuous (signal μ f h) := by
  apply continuous_of_dominated (bound := fun x => |f x|)
  · intro t
    exact (int_cos hf (measurable_const.mul hh.abs)).aestronglyMeasurable
  · intro t
    filter_upwards with x
    simpa [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (t*|h x|)) (abs_nonneg (f x))
  · exact hf.abs
  · filter_upwards with x
    fun_prop

private lemma cap_bound (u z : ℝ) : |min 2 (|u| * |z|)| ≤ 2 := by
  rw [abs_of_nonneg (le_min (by norm_num) (by positivity))]
  exact min_le_left _ _

private lemma int_err (hf : Integrable f μ) (hh : Measurable h) (B : ℝ) (K : ℕ) :
    Integrable (fun x => |f x| * min 2 (|B| * abs (snap K (h x)-|h x|))) μ := by
  have hcap : Measurable (fun x => min 2 (|B| * abs (snap K (h x)-|h x|))) := by
    exact measurable_const.min (measurable_const.mul (((measurable_snap K).comp hh).sub hh.abs).abs)
  apply (hf.abs.mul_const 2).mono' (hf.abs.aestronglyMeasurable.mul hcap.aestronglyMeasurable)
  filter_upwards with x
  simpa [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left (cap_bound B (snap K (h x)-|h x|)) (abs_nonneg (f x))

theorem tendsto_error (hf : Integrable f μ) (hh : Measurable h) (B : ℝ) :
    Tendsto (error μ f h B) atTop (𝓝 0) := by
  unfold error
  rw [←integral_zero (α := α) (G := ℝ) (μ := μ)]
  apply tendsto_integral_of_dominated_convergence (fun x => |f x| * 2)
  · exact fun K => (int_err hf hh B K).aestronglyMeasurable
  · exact hf.abs.mul_const 2
  · intro K
    filter_upwards with x
    simpa [Real.norm_eq_abs,abs_mul] using mul_le_mul_of_nonneg_left (cap_bound B (snap K (h x)-|h x|)) (abs_nonneg (f x))
  · filter_upwards with x
    have ht := (tendsto_snap (h x)).sub_const |h x|
    have ht' := (tendsto_const_nhds (x := |B|)).mul ht.abs
    simpa using (tendsto_const_nhds (x := |f x|)).mul ((tendsto_const_nhds (x := (2:ℝ))).min ht')

theorem bound (hf : Integrable f μ) (hh : Measurable h) (B t : ℝ) (ht : |t| ≤ |B|) (K : ℕ) :
    |signal μ f h t - (histogram μ f h K).eval (Real.cos (t/((K:ℝ)+1)))| ≤ error μ f h B K := by
  have hi := int_cos hf (g := fun x => t * |h x|) (measurable_const.mul hh.abs)
  have hj := int_cos hf (g := fun x => t * snap K (h x)) (measurable_const.mul ((measurable_snap K).comp hh))
  rw [integral_snap μ hf hh,signal,←integral_sub hi hj]
  apply le_trans (abs_integral_le_integral_abs)
  apply integral_mono_ae (hi.sub hj).abs (int_err hf hh B K)
  filter_upwards with x
  simp only [Pi.sub_apply]
  rw [←mul_sub,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  apply le_min
  · have := abs_sub (Real.cos (t * |h x|)) (Real.cos (t*snap K (h x)))
    linarith [Real.abs_cos_le_one (t*|h x|),Real.abs_cos_le_one (t*snap K (h x))]
  · apply (Real.abs_cos_sub_cos_le _ _).trans
    rw [←mul_sub,abs_mul,abs_sub_comm |h x|]
    exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

end OMA.S_mo_386650
end

section
open MeasureTheory Filter Set Polynomial
open scoped Topology
noncomputable section
namespace OMA.S_mo_386650







theorem fourier_hankel : fourierPart ∧ hankelPart := by
  constructor
  · intro f hf hEven n D hD
    simp_rw [fourier_cos hf hEven,Complex.ofReal_eq_zero]
    exact count_criterion D hD _ _ _ (continuous_signal hf measurable_id)
      (tendsto_error hf measurable_id) (bound hf measurable_id)
  · intro f hf n D hD
    simp_rw [hankel_as_cosine_abs hf]
    exact count_criterion D hD _ _ _ (continuous_signal (radialWeight_integrable hf) measurable_radialProjection)
      (tendsto_error (radialWeight_integrable hf) measurable_radialProjection)
      (bound (radialWeight_integrable hf) measurable_radialProjection)
end OMA.S_mo_386650
end

theorem OMA.solution : type_of% @OMA.S_mo_386650.main := OMA.S_mo_386650.fourier_hankel
