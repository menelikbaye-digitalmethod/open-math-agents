import OMAStatements.S_mo_151883

open MeasureTheory ProbabilityTheory Filter Topology TopologicalSpace
open scoped ENNReal NNReal InnerProductSpace

namespace OMA.P_mo_151883

open OMA.S_mo_151883

/-! ## Part A: a continuous linear injection with dense range into a Hilbert space -/

lemma exists_sep (B : Type) [NormedAddCommGroup B] [NormedSpace ℝ B] [SeparableSpace B] :
    ∃ f : ℕ → StrongDual ℝ B, (∀ n, ‖f n‖ ≤ 1) ∧ ∀ x, (∀ n, f n x = 0) → x = 0 := by
  choose f hf1 hf2 using fun n => exists_dual_vector'' ℝ (denseSeq B n)
  refine ⟨f, hf1, fun x hx => ?_⟩
  by_contra hne
  have hpos : 0 < ‖x‖ / 2 := by
    have := norm_pos_iff.2 hne
    linarith
  obtain ⟨n, hn⟩ := (denseRange_denseSeq B).exists_dist_lt x hpos
  have h1 : ‖denseSeq B n‖ = f n (denseSeq B n - x) := by
    rw [map_sub, hx n, sub_zero, hf2]
    rfl
  have h2 : f n (denseSeq B n - x) ≤ ‖denseSeq B n - x‖ := by
    have := (f n).le_of_opNorm_le (hf1 n) (denseSeq B n - x)
    rw [one_mul] at this
    exact le_trans (le_abs_self _) this
  have h3 : ‖x‖ ≤ ‖denseSeq B n‖ + ‖x - denseSeq B n‖ := by
    simpa using norm_add_le (denseSeq B n) (x - denseSeq B n)
  rw [dist_eq_norm] at hn
  rw [norm_sub_rev] at h2
  linarith

/-- weights `2^{-n}` -/
noncomputable def wt (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ n

lemma wt_pos (n : ℕ) : 0 < wt n := by unfold wt; positivity

lemma wt_sq (n : ℕ) : (wt n) ^ 2 = (1 / 4 : ℝ) ^ n := by
  unfold wt
  rw [← pow_mul, mul_comm, pow_mul]
  norm_num

lemma wt_sq_summable : Summable fun n : ℕ => (wt n) ^ 2 := by
  simp_rw [wt_sq]
  exact summable_geometric_of_lt_one (by norm_num) (by norm_num)

lemma wt_sq_tsum : ∑' n : ℕ, (wt n) ^ 2 = 4 / 3 := by
  simp_rw [wt_sq]
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

section Embed

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B]

lemma coord_le (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) (x : B) (n : ℕ) :
    ‖wt n * f n x‖ ≤ wt n * ‖x‖ := by
  rw [norm_mul, Real.norm_of_nonneg (wt_pos n).le]
  apply mul_le_mul_of_nonneg_left _ (wt_pos n).le
  calc ‖f n x‖ ≤ ‖f n‖ * ‖x‖ := (f n).le_opNorm x
    _ ≤ 1 * ‖x‖ := mul_le_mul_of_nonneg_right (hf n) (norm_nonneg x)
    _ = ‖x‖ := one_mul _

lemma coord_sq_le (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) (x : B) (n : ℕ) :
    ‖wt n * f n x‖ ^ 2 ≤ (wt n) ^ 2 * ‖x‖ ^ 2 := by
  calc ‖wt n * f n x‖ ^ 2 ≤ (wt n * ‖x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (coord_le f hf x n) 2
    _ = (wt n) ^ 2 * ‖x‖ ^ 2 := by ring

lemma memlp (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) (x : B) :
    Memℓp (fun n => wt n * f n x) 2 := by
  apply memℓp_gen
  have hs : Summable fun n : ℕ => (wt n) ^ 2 * ‖x‖ ^ 2 := wt_sq_summable.mul_right _
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hs
  simpa [Real.rpow_two] using coord_sq_le f hf x n

noncomputable def iota0 (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) :
    B →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => wt n * f n x, memlp f hf x⟩
      map_add' := fun x y => by
        ext n
        show wt n * f n (x + y) = wt n * f n x + wt n * f n y
        rw [map_add, mul_add]
      map_smul' := fun c x => by ext n; simp [mul_left_comm, Pi.smul_apply] }
    2 (fun x => by
      apply lp.norm_le_of_tsum_le (by norm_num) (by positivity)
      have hsum := (memlp f hf x).summable (by norm_num)
      simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hsum ⊢
      calc ∑' i, ‖wt i * f i x‖ ^ 2 ≤ ∑' i, (wt i) ^ 2 * ‖x‖ ^ 2 :=
            Summable.tsum_le_tsum (fun i => coord_sq_le f hf x i) hsum
              (wt_sq_summable.mul_right _)
        _ = 4 / 3 * ‖x‖ ^ 2 := by rw [tsum_mul_right, wt_sq_tsum]
        _ ≤ (2 * ‖x‖) ^ 2 := by nlinarith [sq_nonneg ‖x‖])

lemma iota0_apply (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) (x : B) (n : ℕ) :
    (iota0 f hf x) n = wt n * f n x := rfl

lemma iota0_inj (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hsep : ∀ x, (∀ n, f n x = 0) → x = 0) : Function.Injective (iota0 f hf) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  refine hsep x fun n => ?_
  have h1 : (iota0 f hf x) n = 0 := by rw [hx]; rfl
  rw [iota0_apply] at h1
  exact (mul_eq_zero.1 h1).resolve_left (wt_pos n).ne'

/-- the closure of the range of `iota0`, a closed subspace of `ℓ²` -/
noncomputable def KK (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) :
    Submodule ℝ (lp (fun _ : ℕ => ℝ) 2) :=
  (LinearMap.range (iota0 f hf).toLinearMap).topologicalClosure

instance (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) : CompleteSpace (KK f hf) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

noncomputable def iota (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) : B →L[ℝ] KK f hf :=
  (iota0 f hf).codRestrict (KK f hf)
    (fun x => Submodule.le_topologicalClosure _ ⟨x, rfl⟩)

lemma iota_apply (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) (x : B) :
    ((iota f hf x : KK f hf) : lp (fun _ : ℕ => ℝ) 2) = iota0 f hf x := rfl

lemma iota_inj (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1)
    (hsep : ∀ x, (∀ n, f n x = 0) → x = 0) : Function.Injective (iota f hf) := by
  intro x y hxy
  apply iota0_inj f hf hsep
  rw [← iota_apply, ← iota_apply, hxy]

lemma denseRange_iota (f : ℕ → StrongDual ℝ B) (hf : ∀ n, ‖f n‖ ≤ 1) :
    DenseRange (iota f hf) := by
  rw [Metric.denseRange_iff]
  intro k r hr
  have hk : (k : lp (fun _ : ℕ => ℝ) 2) ∈ closure (Set.range (iota0 f hf)) := k.2
  obtain ⟨b, ⟨y, rfl⟩, hb⟩ := Metric.mem_closure_iff.1 hk r hr
  exact ⟨y, by simpa [Subtype.dist_eq, iota_apply] using hb⟩

end Embed

/-! ## Part B: the Cameron-Martin space under an injective continuous linear map -/

section Riesz

variable {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [MeasurableSpace G] [BorelSpace G]

/-- the map from the dual to `L²(W)` -/
noncomputable def Lmap (W : Measure G) [IsGaussian W] : StrongDual ℝ G →ₗ[ℝ] Lp ℝ 2 W where
  toFun g := (IsGaussian.memLp_dual W g 2 (by simp)).toLp g
  map_add' g g' := MemLp.toLp_add (IsGaussian.memLp_dual W g 2 (by simp))
    (IsGaussian.memLp_dual W g' 2 (by simp))
  map_smul' c g := MemLp.toLp_const_smul c (IsGaussian.memLp_dual W g 2 (by simp))

lemma Lmap_norm (W : Measure G) [IsGaussian W] (g : StrongDual ℝ G) :
    ‖Lmap W g‖ = (eLpNorm (fun x => g x) 2 W).toReal :=
  Lp.norm_toLp _ (IsGaussian.memLp_dual W g 2 (by simp))

lemma Lmap_coe (W : Measure G) [IsGaussian W] (g : StrongDual ℝ G) :
    (Lmap W g : G → ℝ) =ᵐ[W] fun x => g x :=
  MemLp.coeFn_toLp (IsGaussian.memLp_dual W g 2 (by simp))

lemma riesz (W : Measure G) [IsGaussian W] (y : G) (hy : cmNorm W y < ⊤) :
    ∃ φ : Lp ℝ 2 W, ‖φ‖ ≤ (cmNorm W y).toReal ∧
      ∀ g : StrongDual ℝ G, ∫ z, φ z * g z ∂W = g y := by
  set C := (cmNorm W y).toReal with hC
  have hC0 : 0 ≤ C := ENNReal.toReal_nonneg
  have key1 : ∀ g : StrongDual ℝ G, ‖Lmap W g‖ ≤ 1 → g y ≤ C := by
    intro g hg
    have h1 : eLpNorm (fun x => g x) 2 W ≤ 1 := by
      have hfin : eLpNorm (fun x => g x) 2 W ≠ ⊤ :=
        (IsGaussian.memLp_dual W g 2 (by simp)).eLpNorm_ne_top
      rw [Lmap_norm] at hg
      rw [← ENNReal.ofReal_toReal hfin]
      exact ENNReal.ofReal_le_one.2 hg
    have h2 : ENNReal.ofReal (g y) ≤ cmNorm W y := by
      unfold cmNorm
      exact le_iSup₂_of_le (f := fun (f : StrongDual ℝ G)
        (_ : eLpNorm (fun x => f x) 2 W ≤ 1) => ENNReal.ofReal (f y)) g h1 le_rfl
    exact (ENNReal.ofReal_le_iff_le_toReal hy.ne).1 h2
  have key2 : ∀ g : StrongDual ℝ G, g y ≤ C * ‖Lmap W g‖ := by
    intro g
    rcases (norm_nonneg (Lmap W g)).eq_or_lt with h0 | hpos
    · rw [← h0, mul_zero]
      by_contra hlt
      have hlt := not_le.1 hlt
      have := key1 (((C + 1) / g y) • g)
        (by rw [map_smul, norm_smul, ← h0, mul_zero]; exact zero_le_one)
      have e : (((C + 1) / g y) • g) y = C + 1 := by
        show (C + 1) / g y * g y = C + 1
        field_simp
      linarith
    · have := key1 ((‖Lmap W g‖)⁻¹ • g)
        (by rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hpos.ne'])
      have e : ((‖Lmap W g‖)⁻¹ • g) y = (‖Lmap W g‖)⁻¹ * g y := rfl
      rw [e] at this
      calc g y = ‖Lmap W g‖ * ((‖Lmap W g‖)⁻¹ * g y) := by field_simp
        _ ≤ ‖Lmap W g‖ * C := mul_le_mul_of_nonneg_left this hpos.le
        _ = C * ‖Lmap W g‖ := mul_comm _ _
  have key3 : ∀ g : StrongDual ℝ G, |g y| ≤ C * ‖Lmap W g‖ := by
    intro g
    rw [abs_le]
    refine ⟨?_, key2 g⟩
    have := key2 (-g)
    rw [map_neg, norm_neg] at this
    have e : (-g) y = - g y := rfl
    linarith
  let ℓ : StrongDual ℝ G →ₗ[ℝ] ℝ :=
    { toFun := fun g => g y, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hker : LinearMap.ker (Lmap W) ≤ LinearMap.ker ℓ := by
    intro g hg
    rw [LinearMap.mem_ker] at hg ⊢
    have := key3 g
    rw [hg, norm_zero, mul_zero] at this
    exact abs_nonpos_iff.1 this
  let T₀ : LinearMap.range (Lmap W) →ₗ[ℝ] ℝ :=
    ((LinearMap.ker (Lmap W)).liftQ ℓ hker).comp (Lmap W).quotKerEquivRange.symm.toLinearMap
  have hT₀ : ∀ g (hg : Lmap W g ∈ LinearMap.range (Lmap W)), T₀ ⟨Lmap W g, hg⟩ = g y := by
    intro g hg
    show (LinearMap.ker (Lmap W)).liftQ ℓ hker
      ((Lmap W).quotKerEquivRange.symm ⟨Lmap W g, hg⟩) = g y
    rw [LinearMap.quotKerEquivRange_symm_apply_image]
    rfl
  have hbd : ∀ v, ‖T₀ v‖ ≤ C * ‖v‖ := by
    intro v
    obtain ⟨g, hg⟩ := v.2
    have e : v = ⟨Lmap W g, LinearMap.mem_range_self _ g⟩ := Subtype.ext hg.symm
    rw [e, hT₀]
    exact key3 g
  obtain ⟨Φ, hΦ, hΦn⟩ :=
    exists_extension_norm_eq (LinearMap.range (Lmap W)) (T₀.mkContinuous C hbd)
  refine ⟨(InnerProductSpace.toDual ℝ (Lp ℝ 2 W)).symm Φ, ?_, fun g => ?_⟩
  · rw [LinearIsometryEquiv.norm_map, hΦn]
    exact LinearMap.mkContinuous_norm_le _ hC0 _
  · have h1 : ⟪(InnerProductSpace.toDual ℝ (Lp ℝ 2 W)).symm Φ, Lmap W g⟫_ℝ = g y := by
      rw [InnerProductSpace.toDual_symm_apply]
      have := hΦ ⟨Lmap W g, LinearMap.mem_range_self _ g⟩
      rw [this]
      exact hT₀ g _
    rw [← h1, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [Lmap_coe W g] with z hz
    rw [hz]
    simp [mul_comm]

end Riesz

section Core

variable {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
  [SecondCountableTopology B] [MeasurableSpace B] [BorelSpace B]
  {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
  [MeasurableSpace G] [BorelSpace G]

lemma cm_easy (Q : Measure B) (ι : B →L[ℝ] G) (h : B) :
    cmNorm (Q.map ι) (ι h) ≤ cmNorm Q h := by
  unfold cmNorm
  refine iSup₂_le fun g hg => ?_
  have e : eLpNorm (fun x => g x) 2 (Q.map ι) = eLpNorm (fun x => (g.comp ι) x) 2 Q :=
    eLpNorm_map_measure g.continuous.aestronglyMeasurable ι.continuous.aemeasurable
  exact le_iSup₂_of_le (f := fun (f : StrongDual ℝ B)
    (_ : eLpNorm (fun x => f x) 2 Q ≤ 1) => ENNReal.ofReal (f h)) (g.comp ι) (e ▸ hg) le_rfl

lemma cm_hard (Q : Measure B) [IsGaussian Q] (ι : B →L[ℝ] G) (y : G)
    (hy : cmNorm (Q.map ι) y < ⊤) :
    ∃ h : B, ι h = y ∧ cmNorm Q h ≤ cmNorm (Q.map ι) y := by
  obtain ⟨φ, hφn, hφint⟩ := riesz (Q.map ι) y hy
  have hιm : AEMeasurable ι Q := ι.continuous.aemeasurable
  have hφL : MemLp (fun z => φ z) 2 (Q.map ι) := Lp.memLp φ
  have hψ : MemLp (fun x => φ (ι x)) 2 Q := hφL.comp_of_map hιm
  have hF : Integrable (fun x : B => φ (ι x) • x) Q := by
    have := (IsGaussian.memLp_two_id (μ := Q)).smul hψ (r := 1)
    exact memLp_one_iff_integrable.1 this
  have hfh : ∀ f : StrongDual ℝ B, f (∫ x, φ (ι x) • x ∂Q) = ∫ x, φ (ι x) * f x ∂Q := by
    intro f
    rw [← f.integral_comp_comm hF]
    simp only [map_smul, smul_eq_mul]
  refine ⟨∫ x, φ (ι x) • x ∂Q, ?_, ?_⟩
  · have : ι (∫ x, φ (ι x) • x ∂Q) - y = 0 := by
      refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ) (fun g => ?_)
      rw [map_sub, sub_eq_zero, ← hφint g]
      have := hfh (g.comp ι)
      rw [ContinuousLinearMap.comp_apply] at this
      rw [this]
      exact (integral_map hιm
        (hφL.aestronglyMeasurable.mul g.continuous.aestronglyMeasurable)).symm
    exact sub_eq_zero.1 this
  · unfold cmNorm
    refine iSup₂_le fun f hf => ?_
    have hy' : (⨆ (f : StrongDual ℝ G) (_ : eLpNorm (fun x => f x) 2 (Q.map ι) ≤ 1),
        ENNReal.ofReal (f y)) = cmNorm (Q.map ι) y := rfl
    rw [hy', ← ENNReal.ofReal_toReal hy.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hfL : MemLp (fun x => f x) 2 Q := IsGaussian.memLp_dual Q f 2 (by simp)
    have e1 : f (∫ x, φ (ι x) • x ∂Q) = ⟪hfL.toLp _, hψ.toLp _⟫_ℝ := by
      rw [hfh f, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hfL.coeFn_toLp, hψ.coeFn_toLp] with x h1 h2
      rw [h1, h2]
      simp
    have n1 : ‖hfL.toLp _‖ ≤ 1 := by
      rw [Lp.norm_toLp]
      exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hf)
    have n2 : ‖hψ.toLp _‖ ≤ (cmNorm (Q.map ι) y).toReal := by
      rw [Lp.norm_toLp]
      have e : eLpNorm (fun x => φ (ι x)) 2 Q = eLpNorm (fun z => φ z) 2 (Q.map ι) :=
        (eLpNorm_map_measure hφL.aestronglyMeasurable hιm).symm
      rw [e]
      exact hφn
    calc f (∫ x, φ (ι x) • x ∂Q) = ⟪hfL.toLp _, hψ.toLp _⟫_ℝ := e1
      _ ≤ ‖hfL.toLp _‖ * ‖hψ.toLp _‖ := real_inner_le_norm _ _
      _ ≤ 1 * (cmNorm (Q.map ι) y).toReal :=
          mul_le_mul n1 n2 (norm_nonneg _) zero_le_one
      _ = (cmNorm (Q.map ι) y).toReal := one_mul _

lemma core (Q : Measure B) [IsGaussian Q] (ι : B →L[ℝ] G) (hinj : Function.Injective ι) :
    (Q.map ι).comap ι = Q ∧ cmSpace (Q.map ι) = ι '' cmSpace Q ∧
      ∀ h ∈ cmSpace Q, cmNorm (Q.map ι) (ι h) = cmNorm Q h := by
  have hge : ∀ h : B, cmNorm (Q.map ι) (ι h) < ⊤ → cmNorm Q h ≤ cmNorm (Q.map ι) (ι h) := by
    intro h hh
    obtain ⟨h', e, hle⟩ := cm_hard Q ι (ι h) hh
    rwa [hinj e] at hle
  refine ⟨?_, ?_, ?_⟩
  · exact (ι.continuous.measurableEmbedding hinj).comap_map Q
  · ext y
    constructor
    · intro hy
      obtain ⟨h, e, hle⟩ := cm_hard Q ι y hy
      exact ⟨h, lt_of_le_of_lt hle hy, e⟩
    · rintro ⟨h, hh, rfl⟩
      exact lt_of_le_of_lt (cm_easy Q ι h) hh
  · intro h hh
    exact le_antisymm (cm_easy Q ι h) (hge h (lt_of_le_of_lt (cm_easy Q ι h) hh))

end Core

end OMA.P_mo_151883

theorem OMA.solution : type_of% @OMA.S_mo_151883.main := by
  intro B _ _ _ _ _ _ Q _ _
  obtain ⟨f, hf, hsep⟩ := OMA.P_mo_151883.exists_sep B
  have : SecondCountableTopology B := UniformSpace.secondCountable_of_separable B
  let mK : MeasurableSpace (OMA.P_mo_151883.KK f hf) := borel _
  have : BorelSpace (OMA.P_mo_151883.KK f hf) := ⟨rfl⟩
  obtain ⟨h1, h2, h3⟩ := OMA.P_mo_151883.core Q (OMA.P_mo_151883.iota f hf)
    (OMA.P_mo_151883.iota_inj f hf hsep)
  exact ⟨OMA.P_mo_151883.KK f hf, inferInstance, inferInstance, inferInstance, mK, inferInstance,
    OMA.P_mo_151883.iota f hf, Q.map (OMA.P_mo_151883.iota f hf), inferInstance,
    OMA.P_mo_151883.iota_inj f hf hsep, OMA.P_mo_151883.denseRange_iota f hf, h1, h2, h3⟩
