import OMAStatements.S_mo_311336
import Mathlib

namespace OMA.P_mo_311336

open MeasureTheory Set Filter Topology
open scoped ENNReal
open OMA.S_mo_311336

instance : IsProbabilityMeasure μ := ⟨by simp [μ]⟩

variable (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- indicator of a measurable set as an element of the space -/
noncomputable def ind (s : Set ℝ) (hs : MeasurableSet s) : X p :=
  indicatorConstLp p hs (measure_ne_top μ s) (1 : ℝ)

/-- support of the chosen representative -/
def N (f : X p) : Set ℝ := {x | f x ≠ 0}

lemma measN (f : X p) : MeasurableSet (N p f) := by
  have h : N p f = (f ⁻¹' {0})ᶜ := by ext x; simp [N]
  rw [h]
  exact ((Lp.stronglyMeasurable f).measurable (measurableSet_singleton 0)).compl

lemma p_ne_zero : p ≠ 0 := (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne'

lemma pr_pos (hp : p ≠ ⊤) : 0 < p.toReal := ENNReal.toReal_pos (p_ne_zero p) hp

lemma norm_ind (hp : p ≠ ⊤) (s : Set ℝ) (hs : MeasurableSet s) :
    ‖ind p s hs‖ = μ.real s ^ (1 / p.toReal) := by
  rw [ind, norm_indicatorConstLp (p_ne_zero p) hp]; simp

lemma ind_coe (s : Set ℝ) (hs : MeasurableSet s) :
    ⇑(ind p s hs) =ᵐ[μ] s.indicator fun _ => (1 : ℝ) := indicatorConstLp_coeFn

lemma ind_nonneg (s : Set ℝ) (hs : MeasurableSet s) : 0 ≤ ind p s hs := by
  refine (Lp.coeFn_nonneg _).1 ?_
  filter_upwards [ind_coe p s hs] with x h
  rw [h]
  exact indicator_nonneg (fun _ _ => zero_le_one) x

lemma smul_nn (c : ℝ) (hc : 0 ≤ c) (u : X p) (hu : 0 ≤ u) : 0 ≤ c • u := by
  refine (Lp.coeFn_nonneg _).1 ?_
  filter_upwards [Lp.coeFn_smul c u, (Lp.coeFn_nonneg u).2 hu] with x h1 h2
  rw [h1]
  exact mul_nonneg hc h2

lemma normA (u : X p) (hu : 0 ≤ u) (hn : ‖u‖ ≠ 0) : (‖u‖)⁻¹ • u ∈ A p := by
  refine ⟨?_, smul_nn p _ (inv_nonneg.2 (norm_nonneg _)) u hu⟩
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]

lemma one_mem (hp : p ≠ ⊤) : ind p univ MeasurableSet.univ ∈ A p := by
  refine ⟨?_, ind_nonneg p _ _⟩
  rw [norm_ind p hp]; simp

/-- the continuous gauge -/
noncomputable def Φ (m : ℕ) (f : X p) : ℝ := ‖((m : ℝ) • |f|) ⊓ ind p univ MeasurableSet.univ‖

lemma Φ_cont (m : ℕ) : Continuous (Φ p m) := by
  unfold Φ
  have h : Continuous (fun f : X p => f ⊔ -f) := continuous_id.sup continuous_neg
  have h' : Continuous (fun f : X p => |f|) := h
  exact ((h'.const_smul (m : ℝ)).inf continuous_const).norm

lemma Φ_coe (m : ℕ) (f : X p) :
    ∀ᵐ x ∂μ, (((m : ℝ) • |f|) ⊓ ind p univ MeasurableSet.univ : X p) x = min ((m : ℝ) * |f x|) 1 := by
  filter_upwards [Lp.coeFn_inf ((m : ℝ) • |f|) (ind p univ MeasurableSet.univ),
    Lp.coeFn_smul (m : ℝ) |f|, Lp.coeFn_abs f, ind_coe p univ MeasurableSet.univ] with x h1 h2 h3 h4
  rw [h1, Pi.inf_apply, h2, Pi.smul_apply, h3, h4]
  simp

lemma K1 (m : ℕ) (f : X p) : Φ p m f ≤ ‖ind p (N p f) (measN p f)‖ := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Φ_coe p m f, ind_coe p _ (measN p f)] with x h1 h2
  rw [h1, h2]
  by_cases hx : f x = 0
  · simp [hx]
  · have hm : x ∈ N p f := hx
    rw [indicator_of_mem hm, Real.norm_eq_abs, Real.norm_eq_abs, abs_one, abs_of_nonneg]
    · exact min_le_right _ _
    · exact le_min (mul_nonneg (Nat.cast_nonneg m) (abs_nonneg _)) zero_le_one

/-- level sets -/
def Sm (m : ℕ) (f : X p) : Set ℝ := {x | 1 ≤ (m : ℝ) * |f x|}

lemma measSm (m : ℕ) (f : X p) : MeasurableSet (Sm p m f) := by
  have hf := (Lp.stronglyMeasurable f).measurable
  exact measurableSet_le measurable_const (measurable_const.mul hf.abs)

lemma K2 (m : ℕ) (f : X p) : ‖ind p (Sm p m f) (measSm p m f)‖ ≤ Φ p m f := by
  refine Lp.norm_le_norm_of_ae_le ?_
  filter_upwards [Φ_coe p m f, ind_coe p _ (measSm p m f)] with x h1 h2
  rw [h1, h2]
  by_cases hx : x ∈ Sm p m f
  · have hx' : 1 ≤ (m : ℝ) * |f x| := hx
    rw [indicator_of_mem hx, min_eq_right hx']
  · rw [indicator_of_notMem hx]
    simp

lemma iUnion_Sm (f : X p) : (⋃ m, Sm p m f) = N p f := by
  ext x
  simp only [mem_iUnion, Sm, N, mem_ofPred_eq]
  constructor
  · rintro ⟨m, hm⟩ h0
    rw [h0] at hm
    simp at hm
    linarith
  · intro hx
    have hpos : 0 < |f x| := abs_pos.2 hx
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / |f x|)
    refine ⟨m, ?_⟩
    rw [div_lt_iff₀ hpos] at hm
    exact hm.le

lemma mono_Sm (f : X p) : Monotone (fun m => Sm p m f) := by
  intro a b hab x hx
  have hx' : 1 ≤ (a : ℝ) * |f x| := hx
  have : (a : ℝ) ≤ b := Nat.cast_le.2 hab
  exact hx'.trans (mul_le_mul_of_nonneg_right this (abs_nonneg _))

lemma LB1 (f : X p) (hf : f ∈ B p) : μ (N p f) < 1 := by
  obtain ⟨-, g, hgA, hfg⟩ := hf
  have ae : ∀ᵐ x ∂μ, min (f x) (g x) = 0 := by
    filter_upwards [Lp.coeFn_inf f g, Lp.coeFn_zero ℝ p μ] with x h1 h2
    rw [hfg, h2] at h1
    exact h1.symm
  have hg0 : μ (N p g) ≠ 0 := by
    intro h0
    have : g = 0 := by
      rw [Lp.eq_zero_iff_ae_eq_zero]
      filter_upwards [measure_eq_zero_iff_ae_notMem.1 h0] with x hx
      by_contra h
      exact hx h
    have h1 := hgA.1
    rw [this, norm_zero] at h1
    exact zero_ne_one h1
  have hsub : μ (N p g) ≤ μ (N p f)ᶜ := by
    refine measure_mono_ae ?_
    filter_upwards [ae] with x hx hg hfx
    have hg' : g x ≠ 0 := hg
    have hf' : f x ≠ 0 := hfx
    rcases min_choice (f x) (g x) with h | h <;> rw [h] at hx <;> contradiction
  rw [prob_compl_eq_one_sub (measN p f)] at hsub
  by_contra hlt
  have : 1 - μ (N p f) = 0 := tsub_eq_zero_of_le (not_lt.1 hlt)
  rw [this] at hsub
  exact hg0 (le_antisymm hsub zero_le)

lemma LB2 (hp : p ≠ ⊤) (f : X p) (hf : f ∈ A p) (h : μ (N p f) < 1) : f ∈ B p := by
  have hZm : MeasurableSet (N p f)ᶜ := (measN p f).compl
  have hZ : μ (N p f)ᶜ ≠ 0 := by
    rw [prob_compl_eq_one_sub (measN p f)]
    exact (tsub_pos_of_lt h).ne'
  have hn : ‖ind p _ hZm‖ ≠ 0 := by
    rw [norm_ind p hp]
    exact (Real.rpow_pos_of_pos (ENNReal.toReal_pos hZ (measure_ne_top _ _)) _).ne'
  refine ⟨hf, _, normA p _ (ind_nonneg p _ hZm) hn, ?_⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_inf f ((‖ind p _ hZm‖)⁻¹ • ind p _ hZm),
    Lp.coeFn_smul (‖ind p _ hZm‖)⁻¹ (ind p _ hZm), ind_coe p _ hZm, Lp.coeFn_zero ℝ p μ,
    (Lp.coeFn_nonneg f).2 hf.2] with x h1 h2 h3 h4 h5
  rw [h1, h4, Pi.inf_apply, h2, Pi.smul_apply, h3]
  have h5' : 0 ≤ f x := h5
  by_cases hx : f x = 0
  · have hm : x ∈ (N p f)ᶜ := fun hh => hh hx
    rw [indicator_of_mem hm, hx]
    simp
  · have hm : x ∉ (N p f)ᶜ := fun hh => hh hx
    rw [indicator_of_notMem hm]
    simp [h5']

lemma real_lt_one (s : Set ℝ) (h : μ s < 1) : μ.real s < 1 := by
  have := (ENNReal.toReal_lt_toReal (measure_ne_top μ s) ENNReal.one_ne_top).2 h
  simpa [Measure.real] using this

lemma C_eq (hp : p ≠ ⊤) : A p \ B p =
    A p ∩ ⋂ n : ℕ, ⋃ m : ℕ, {f | 1 - 1 / ((n : ℝ) + 1) < Φ p m f} := by
  have hpr := pr_pos p hp
  ext f
  simp only [Set.mem_sdiff, mem_inter_iff, mem_iInter, mem_iUnion, mem_ofPred_eq]
  constructor
  · rintro ⟨hfA, hfB⟩
    refine ⟨hfA, fun n => ?_⟩
    by_contra hcon
    push Not at hcon
    apply hfB
    apply LB2 p hp f hfA
    set c : ℝ := 1 - 1 / ((n : ℝ) + 1) with hc
    have hc0 : 0 ≤ c := by
      rw [hc, sub_nonneg, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hc1 : c < 1 := by
      rw [hc]
      have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    have hb : ∀ m, μ (Sm p m f) ≤ ENNReal.ofReal (c ^ p.toReal) := by
      intro m
      have h1 := (K2 p m f).trans (hcon m)
      rw [norm_ind p hp] at h1
      have h2 : (μ.real (Sm p m f) ^ (1 / p.toReal)) ^ p.toReal ≤ c ^ p.toReal :=
        Real.rpow_le_rpow (by positivity) h1 hpr.le
      rw [← Real.rpow_mul measureReal_nonneg, one_div, inv_mul_cancel₀ hpr.ne', Real.rpow_one] at h2
      exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h2
    rw [← iUnion_Sm p f, (mono_Sm p f).measure_iUnion]
    refine lt_of_le_of_lt (iSup_le hb) ?_
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (Real.rpow_lt_one hc0 hc1 hpr)
  · rintro ⟨hfA, hall⟩
    refine ⟨hfA, fun hfB => ?_⟩
    have hlt := real_lt_one _ (LB1 p f hfB)
    have hr : ‖ind p (N p f) (measN p f)‖ < 1 := by
      rw [norm_ind p hp]
      exact Real.rpow_lt_one measureReal_nonneg hlt (by positivity)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hr)
    obtain ⟨m, hm⟩ := hall n
    have := K1 p m f
    linarith

lemma A_closed : IsClosed (A p) := by
  have h : A p = {f : X p | ‖f‖ = 1} ∩ Ici 0 := rfl
  rw [h]
  exact (isClosed_eq continuous_norm continuous_const).inter isClosed_Ici

lemma C_Gδ (hp : p ≠ ⊤) : IsGδ (A p \ B p) := by
  rw [C_eq p hp]
  refine (A_closed p).isGδ.inter (IsGδ.iInter fun n => IsOpen.isGδ ?_)
  exact isOpen_iUnion fun m => isOpen_lt continuous_const (Φ_cont p m)

lemma normz (f : X p) (hf : ‖f‖ = 1) (ε : ℝ) (hε : 0 < ε) :
    ∃ η > 0, ∀ u : X p, ‖u - f‖ < η → ‖u‖ ≠ 0 ∧ dist ((‖u‖)⁻¹ • u) f < ε := by
  have hc : ContinuousAt (fun u : X p => (‖u‖)⁻¹ • u) f :=
    (continuous_norm.continuousAt.inv₀ (by rw [hf]; exact one_ne_zero)).smul continuousAt_id
  rcases Metric.continuousAt_iff.1 hc ε hε with ⟨η, hη, h⟩
  refine ⟨min η 1, lt_min hη one_pos, fun u hu => ⟨?_, ?_⟩⟩
  · have h1 := norm_sub_norm_le f u
    rw [norm_sub_rev] at h1
    have h2 := lt_of_lt_of_le hu (min_le_right _ _)
    have : 0 < ‖u‖ := by linarith
    exact this.ne'
  · have := h (x := u) (by rw [dist_eq_norm]; exact lt_of_lt_of_le hu (min_le_left _ _))
    simpa [hf] using this

lemma dC (hp : p ≠ ⊤) (f : X p) (hf : f ∈ A p) (ε : ℝ) (hε : 0 < ε) :
    ∃ h ∈ A p \ B p, dist h f < ε := by
  obtain ⟨η, hη, H⟩ := normz p f hf.1 ε hε
  have ht : (0 : ℝ) < η / 2 := half_pos hη
  set o := ind p univ MeasurableSet.univ with ho
  set u : X p := f + (η / 2) • o with hu
  have hun : ‖u - f‖ < η := by
    rw [hu, add_sub_cancel_left, norm_smul, (one_mem p hp).1, Real.norm_eq_abs, abs_of_pos ht]
    linarith
  obtain ⟨h1, h2⟩ := H u hun
  have hu0 : 0 ≤ u := add_nonneg hf.2 (smul_nn p _ ht.le _ (ind_nonneg p _ _))
  refine ⟨_, ⟨normA p u hu0 h1, fun hB => ?_⟩, h2⟩
  have hlt := LB1 p _ hB
  have hz : μ (N p ((‖u‖)⁻¹ • u))ᶜ = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [Lp.coeFn_smul (‖u‖)⁻¹ u, Lp.coeFn_add f ((η / 2) • o),
      Lp.coeFn_smul (η / 2) o, ind_coe p univ MeasurableSet.univ,
      (Lp.coeFn_nonneg f).2 hf.2] with x e1 e2 e3 e4 e5
    intro hx
    apply hx
    show ((‖u‖)⁻¹ • u) x ≠ 0
    have e5' : 0 ≤ f x := e5
    rw [e1, Pi.smul_apply, hu, e2, Pi.add_apply, e3, Pi.smul_apply, e4]
    have hupos : 0 < ‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h1)
    simp only [indicator_univ, smul_eq_mul, mul_one]
    positivity
  rw [prob_compl_eq_one_sub (measN p _)] at hz
  have := tsub_eq_zero_iff_le.1 hz
  exact absurd hlt (not_lt.2 this)

lemma dB (hp : p ≠ ⊤) (f : X p) (hf : f ∈ A p) (ε : ℝ) (hε : 0 < ε) :
    ∃ h ∈ B p, dist h f < ε := by
  obtain ⟨η, hη, H⟩ := normz p f hf.1 ε hε
  obtain ⟨δ, hδ, Hδ⟩ := (Lp.memLp f).eLpNorm_indicator_le (Fact.out : 1 ≤ p) hp (half_pos hη)
  set s : Set ℝ := Icc 0 (min δ 1) with hs
  have hsm : MeasurableSet s := measurableSet_Icc
  have hμs : μ s = ENNReal.ofReal (min δ 1) := by
    have : s ∩ Icc 0 1 = s := inter_eq_left.2 (Icc_subset_Icc_right (min_le_right _ _))
    rw [μ, Measure.restrict_apply hsm, this, hs, Real.volume_Icc, sub_zero]
  have hmin : 0 < min δ 1 := lt_min hδ one_pos
  have hmem : MemLp (sᶜ.indicator f) p μ := (Lp.memLp f).indicator hsm.compl
  set u : X p := hmem.toLp _ with hu
  have hcoe : ⇑u =ᵐ[μ] sᶜ.indicator f := hmem.coeFn_toLp
  have hun : ‖u - f‖ < η := by
    have hae : ⇑(u - f) =ᵐ[μ] -(s.indicator f) := by
      filter_upwards [Lp.coeFn_sub u f, hcoe] with x e1 e2
      rw [e1, Pi.sub_apply, e2, Pi.neg_apply]
      by_cases hx : x ∈ s
      · rw [indicator_of_mem hx, indicator_of_notMem (fun hh : x ∈ sᶜ => hh hx)]; ring
      · rw [indicator_of_notMem hx, indicator_of_mem (show x ∈ sᶜ from hx)]; ring
    have hle := Hδ s hsm (by rw [hμs]; exact ENNReal.ofReal_le_ofReal (min_le_left _ _))
    rw [Lp.norm_def, eLpNorm_congr_ae hae, eLpNorm_neg]
    have := ENNReal.toReal_le_of_le_ofReal (half_pos hη).le hle
    linarith
  obtain ⟨h1, h2⟩ := H u hun
  have hu0 : 0 ≤ u := by
    refine (Lp.coeFn_nonneg _).1 ?_
    filter_upwards [hcoe, (Lp.coeFn_nonneg f).2 hf.2] with x e1 e2
    rw [e1]
    exact indicator_nonneg (fun y _ => e2) x |>.trans_eq rfl
  have hA := normA p u hu0 h1
  refine ⟨_, LB2 p hp _ hA ?_, h2⟩
  have hsub : μ (N p ((‖u‖)⁻¹ • u)) ≤ μ sᶜ := by
    refine measure_mono_ae ?_
    filter_upwards [Lp.coeFn_smul (‖u‖)⁻¹ u, hcoe] with x e1 e2 hx hxs
    have hx' : ((‖u‖)⁻¹ • u) x ≠ 0 := hx
    apply hx'
    rw [e1, Pi.smul_apply, e2, indicator_of_notMem (fun hh : x ∈ sᶜ => hh hxs)]
    simp
  refine lt_of_le_of_lt hsub ?_
  rw [prob_compl_eq_one_sub hsm, hμs]
  exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_pos.2 hmin).ne'

lemma B_not_Gδ (hp : p ≠ ⊤) : ¬ IsGδ (B p) := by
  intro hG
  have hA := A_closed p
  have : CompleteSpace (A p) := hA.completeSpace_coe
  have : Nonempty (A p) := ⟨⟨_, one_mem p hp⟩⟩
  have d1 : Dense ((fun x : A p => (x : X p)) ⁻¹' B p) := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨h, hB, hd⟩ := dB p hp x.1 x.2 r hr
    exact ⟨⟨h, hB.1⟩, hd, hB⟩
  have d2 : Dense ((fun x : A p => (x : X p)) ⁻¹' (A p \ B p)) := by
    rw [Metric.dense_iff]
    intro x r hr
    obtain ⟨h, hC, hd⟩ := dC p hp x.1 x.2 r hr
    exact ⟨⟨h, hC.1⟩, hd, hC⟩
  have hd := Dense.inter_of_Gδ (hG.preimage continuous_subtype_val)
    ((C_Gδ p hp).preimage continuous_subtype_val) d1 d2
  obtain ⟨x, hx1, hx2⟩ := hd.nonempty
  exact hx2.2 hx1

lemma final : ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ⊤ →
    IsGδ ((B p)ᶜ) ∧ ¬ IsGδ (B p) ∧
    IsGδ (A p \ B p) ∧ ¬ IsGδ ((A p \ B p)ᶜ) := by
  intro p _ hp
  have hC := C_Gδ p hp
  have hBn := B_not_Gδ p hp
  refine ⟨?_, hBn, hC, fun hG => hBn ?_⟩
  · have : (B p)ᶜ = (A p)ᶜ ∪ (A p \ B p) := by
      ext f
      simp only [mem_compl_iff, mem_union, Set.mem_sdiff]
      constructor
      · intro h
        by_cases hfA : f ∈ A p
        · exact Or.inr ⟨hfA, h⟩
        · exact Or.inl hfA
      · rintro (h | h)
        · exact fun hB => h hB.1
        · exact h.2
    rw [this]
    exact (A_closed p).isOpen_compl.isGδ.union hC
  · have : B p = A p ∩ (A p \ B p)ᶜ := by
      ext f
      simp only [mem_inter_iff, mem_compl_iff, Set.mem_sdiff, not_and, not_not]
      exact ⟨fun h => ⟨h.1, fun _ => h⟩, fun h => h.2 h.1⟩
    rw [this]
    exact (A_closed p).isGδ.inter hG

end OMA.P_mo_311336

theorem OMA.solution : type_of% @OMA.S_mo_311336.main := OMA.P_mo_311336.final
