import OMAStatements.S_mo_181859

open OMA.S_mo_181859
open ContinuousLinearMap InnerProductSpace
open scoped Matrix InnerProductSpace

namespace OMA.P_mo_181859

open UniformSpace.Completion

/-- An RKHS with kernel `K` is isometric to the completion of the kernel sections. -/
private lemma identifyRKHS {X G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G]
    [CompleteSpace G] [RKHS ℝ G X ℝ] {K : Matrix X X (ℝ →L[ℝ] ℝ)}
    [Fact K.PosSemidef] (kernel_eq : RKHS.kernel G = K) :
    ∃ e : RKHS.OfKernel K ≃ₗᵢ[ℝ] G, ∀ (q : RKHS.OfKernel K) (x : X), e q x = q x := by
  classical
  let D := RKHS.H₀ K
  let Q := RKHS.OfKernel K
  let sections : X × ℝ → G := fun p => RKHS.kerFun G p.1 p.2
  let combine : D →ₗ[ℝ] G := Finsupp.linearCombination ℝ sections
  have inner_eq (a b : D) : ⟪combine a, combine b⟫_ℝ = ⟪a, b⟫_ℝ := by
    change ⟪a.sum (fun p z => z • sections p), b.sum (fun p w => w • sections p)⟫_ℝ =
      a.sum fun y z => b.sum fun x w => star z * w * ⟪K x.1 y.1 y.2, x.2⟫_ℝ
    simp only [Finsupp.sum_inner, Finsupp.inner_sum,
      real_inner_smul_left, real_inner_smul_right, sections, ← RKHS.kernel_inner, kernel_eq,
      star_trivial, mul_assoc]
    rw [Finsupp.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro x _
    ring
  let toCompletion : D →ₗᵢ[ℝ] Q := toComplₗᵢ
  have dense : DenseRange toCompletion := denseRange_coe
  let lift := (combine.isometryOfInner inner_eq).toContinuousLinearMap
  let extended := lift.extend toCompletion.toContinuousLinearMap
  have extended_apply (d : D) : extended (toCompletion d) = combine d :=
    lift.extend_eq dense toCompletion.isometry.isUniformInducing d
  let embedding : Q →ₗᵢ[ℝ] G :=
    { toLinearMap := extended.toLinearMap
      norm_map' := fun q => dense.induction_on q
        (isClosed_eq extended.continuous.norm continuous_norm) (fun d => by
          change ‖extended (toCompletion d)‖ = ‖toCompletion d‖
          rw [extended_apply]
          exact ((combine.isometryOfInner inner_eq).norm_map d).trans (toCompletion.norm_map d).symm) }
  have canonical_section (x : X) (v : ℝ) :
      RKHS.kerFun Q x v = toCompletion (Finsupp.single (x, v) 1) := by
    simp only [RKHS.kerFun, RKHS.coeCLM, ContinuousLinearMap.proj_pi,
      adjoint_adjoint]
    rfl
  have maps_section (x : X) (v : ℝ) :
      embedding (RKHS.kerFun Q x v) = RKHS.kerFun G x v := by
    rw [canonical_section]
    change extended (toCompletion (Finsupp.single (x, v) 1)) = _
    rw [extended_apply]
    change Finsupp.linearCombination ℝ sections (Finsupp.single (x, v) 1) = _
    rw [Finsupp.linearCombination_single, one_smul]
  have onto : Function.Surjective embedding := by
    apply LinearMap.range_eq_top.mp
    have span_le : Submodule.span ℝ {RKHS.kerFun G x v | (x) (v)} ≤
        embedding.toLinearMap.range := by
      apply Submodule.span_le.mpr
      rintro g ⟨x, v, rfl⟩
      exact ⟨RKHS.kerFun Q x v, maps_section x v⟩
    have closure_le := Submodule.topologicalClosure_minimal _ span_le
      embedding.isometry.isClosedEmbedding.isClosed_range
    rwa [RKHS.kerFun_dense, top_le_iff] at closure_le
  refine ⟨LinearIsometryEquiv.ofSurjective embedding onto, fun q x => ?_⟩
  change embedding q x = q x
  calc
    embedding q x = ⟪embedding q, RKHS.kerFun G x (1 : ℝ)⟫_ℝ := by
      simp
    _ = ⟪q, RKHS.kerFun Q x (1 : ℝ)⟫_ℝ := by rw [← maps_section, embedding.inner_map_map]
    _ = q x := (RKHS.inner_kerFun (H := Q) x 1 q).trans (by simp)

end OMA.P_mo_181859

theorem OMA.solution : type_of% @OMA.S_mo_181859.main := by
  classical
  intro X H _ _ _ _ prior k hk T sample variance hvariance
  let sectionAt (x : X) := RKHS.kerFun H x (1 : ℝ)
  have section_eval (x y : X) : sectionAt y x = k x y :=
    (RKHS.kerFun_apply H y 1 x).trans (hk x y)
  have section_inner (f : H) (y : X) : ⟪f, sectionAt y⟫_ℝ = f y := by
    simp [sectionAt]
  have kernel_symm (x y : X) : k x y = k y x := by
    rw [← section_eval x y, ← section_eval y x, ← section_inner, ← section_inner]
    exact real_inner_comm _ _

  let gram : Matrix (Fin T) (Fin T) ℝ := Matrix.of (fun i j => k (sample i) (sample j))
  have gram_pos : gram.PosSemidef := by
    have gram_eq : gram = Matrix.gram ℝ (sectionAt ∘ sample) := by
      ext i j
      change k (sample i) (sample j) = ⟪sectionAt (sample i), sectionAt (sample j)⟫_ℝ
      rw [section_inner, section_eval, kernel_symm]
    rw [gram_eq]
    exact Matrix.posSemidef_gram ℝ _
  have noisy_pos : (noisyGram k sample variance).PosDef :=
    Matrix.PosDef.posSemidef_add gram_pos (Matrix.PosDef.one.smul hvariance)
  have det_unit := (Matrix.isUnit_iff_isUnit_det _).mp noisy_pos.isUnit
  let coeff (y : X) := (noisyGram k sample variance)⁻¹ *ᵥ (fun i => k (sample i) y)
  have coeff_eq (y : X) (i : Fin T) :
      (gram *ᵥ coeff y) i + variance * coeff y i = k (sample i) y := by
    have h : noisyGram k sample variance *ᵥ coeff y = (fun i => k (sample i) y) := by
      simp only [coeff, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ det_unit,
        Matrix.one_mulVec]
    change (gram + variance • 1) *ᵥ coeff y = _ at h
    simpa only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul] using congrFun h i

  let synth (c : Fin T → ℝ) : H := ∑ i, c i • sectionAt (sample i)
  have synth_eval (c : Fin T → ℝ) (x : X) :
      synth c x = ∑ i, c i * k x (sample i) := by
    change (RKHS.coeCLM ℝ (∑ i, c i • sectionAt (sample i))) x = _
    simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      RKHS.coeCLM_apply, section_eval]
  -- The finite-rank correction is the one in MathOverflow answer 454350.
  let corrected (y : X) := sectionAt y - synth (coeff y)
  have corrected_eval (x y : X) :
      corrected y x = k x y - ∑ i, coeff y i * k x (sample i) := by
    simp only [corrected, RKHS.coe_sub, Pi.sub_apply, section_eval, synth_eval]
  have corrected_sample (y : X) (i : Fin T) :
      corrected y (sample i) = variance * coeff y i := by
    have h := coeff_eq y i
    rw [corrected_eval, ← h]
    simp only [Matrix.mulVec, dotProduct, gram, Matrix.of_apply]
    rw [Finset.sum_congr rfl (fun j _ => mul_comm (coeff y j) (k (sample i) (sample j)))]
    ring

  let E := EuclideanSpace ℝ (Fin T)
  let first := WithLp.fstL 2 ℝ H E
  let second := WithLp.sndL 2 ℝ H E
  let scale := Real.sqrt variance⁻¹
  have scale_sq : scale * scale = variance⁻¹ := by
    simpa [scale, pow_two] using Real.sq_sqrt (inv_nonneg.mpr hvariance.le)
  let observe : H →L[ℝ] E := (EuclideanSpace.equiv (Fin T) ℝ).symm.toContinuousLinearMap ∘L
    (scale • ContinuousLinearMap.pi (fun i => ContinuousLinearMap.proj (sample i) ∘L
      RKHS.coeCLM ℝ))
  have observe_apply (f : H) (i : Fin T) : observe f i = scale * f (sample i) := rfl
  -- This closed graph carries the prior inner product plus the observation penalty.
  let constraint := second - observe ∘L first
  let P := constraint.ker
  let forget : P →L[ℝ] H := first ∘L Submodule.subtypeL P
  let pack (f : H) : P := ⟨WithLp.toLp 2 (f, observe f), by
    change observe f - observe f = 0
    exact sub_self _⟩
  have forget_pack (f : H) : forget (pack f) = f := rfl
  have graph_eq (g : P) : second g.val = observe (forget g) :=
    sub_eq_zero.mp g.property
  have pack_forget (g : P) : pack (forget g) = g := by
    apply Subtype.ext
    change WithLp.toLp 2 (forget g, observe (forget g)) = g.val
    rw [← graph_eq]
    rfl
  letI : CompleteSpace P := ContinuousLinearMap.completeSpace_ker constraint
  letI : RKHS ℝ P X ℝ :=
    { coeCLM := RKHS.coeCLM ℝ ∘L forget
      coeCLM_injective := fun a b h => by
        have hab := RKHS.coeCLM_injective (H := H) h
        change forget a = forget b at hab
        rw [← pack_forget a, ← pack_forget b, hab] }
  have graph_eval (g : P) (x : X) : g x = forget g x := rfl
  have graph_inner (g h : P) :
      ⟪g, h⟫_ℝ = ⟪forget g, forget h⟫_ℝ +
        variance⁻¹ * ∑ i, g (sample i) * h (sample i) := by
    change ⟪g.val, h.val⟫_ℝ = _
    rw [WithLp.prod_inner_apply]
    change ⟪forget g, forget h⟫_ℝ + ⟪second g.val, second h.val⟫_ℝ = _
    rw [graph_eq g, graph_eq h, PiLp.inner_apply, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [RCLike.inner_apply', observe_apply, observe_apply, graph_eval, graph_eval,
      ← scale_sq]
    simp only [RCLike.conj_to_real]
    ring

  have reproduces (g : P) (y : X) : ⟪g, pack (corrected y)⟫_ℝ = g y := by
    rw [graph_inner, forget_pack]
    simp only [graph_eval, forget_pack, corrected_sample]
    have hsum : variance⁻¹ * (∑ i, forget g (sample i) * (variance * coeff y i)) =
        ∑ i, coeff y i * forget g (sample i) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      field_simp [ne_of_gt hvariance]
      <;> ring
    rw [hsum]
    simp [corrected, synth, inner_sub_right, inner_sum, real_inner_smul_right, section_inner]

  have graph_section (y : X) : RKHS.kerFun P y (1 : ℝ) = pack (corrected y) := by
    apply ext_inner_left ℝ
    intro g
    rw [reproduces, RKHS.inner_kerFun]
    simp
  have graph_kernel : RKHS.kernel P = kernelOperators (posteriorKernel k sample variance) := by
    apply Matrix.ext
    intro x y
    have hone : RKHS.kernel P x y 1 = posteriorKernel k sample variance x y := by
      rw [← RKHS.kerFun_apply, graph_section, graph_eval, forget_pack, corrected_eval,
        posteriorKernel]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      change coeff y i * k x (sample i) = k (sample i) x * coeff y i
      rw [kernel_symm x (sample i), mul_comm]
    apply ContinuousLinearMap.ext
    intro r
    have h (L : ℝ →L[ℝ] ℝ) : L r = r * L 1 := by
      simpa using L.map_smul r (1 : ℝ)
    rw [h, h, hone]
    simp [kernelOperators]
  let K := kernelOperators (posteriorKernel k sample variance)
  have positive : K.PosSemidef := by
    change (kernelOperators (posteriorKernel k sample variance)).PosSemidef
    rw [← graph_kernel]
    exact RKHS.posSemidef_kernel P
  refine ⟨positive, ?_⟩
  letI : Fact K.PosSemidef := ⟨positive⟩
  let Q := RKHS.OfKernel K
  obtain ⟨equiv, equiv_eval⟩ := OMA.P_mo_181859.identifyRKHS graph_kernel
  have same_eval (g : Q) (x : X) : forget (equiv g) x = g x := equiv_eval g x
  change Set.range (fun f : H => (f : X → ℝ)) =
    Set.range (fun g : Q => (g : X → ℝ)) ∧
    ∀ (f : H) (g : Q), (f : X → ℝ) = (g : X → ℝ) →
      ‖g‖ ^ 2 = ‖f‖ ^ 2 + variance⁻¹ * ∑ i, f (sample i) ^ 2
  constructor
  · apply Set.Subset.antisymm
    · rintro _ ⟨f, rfl⟩
      refine ⟨equiv.symm (pack f), funext fun x => ?_⟩
      change (equiv.symm (pack f)) x = f x
      rw [← same_eval, equiv.apply_symm_apply, forget_pack]
    · rintro _ ⟨g, rfl⟩
      exact ⟨forget (equiv g), funext (same_eval g)⟩
  · intro f g hfg
    have heq : forget (equiv g) = f :=
      RKHS.ext fun x => (same_eval g x).trans (congrFun hfg x).symm
    calc
      ‖g‖ ^ 2 = ‖equiv g‖ ^ 2 := by rw [equiv.norm_map]
      _ = ‖f‖ ^ 2 + variance⁻¹ * ∑ i, f (sample i) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq (equiv g), graph_inner, heq,
          real_inner_self_eq_norm_sq]
        simp only [graph_eval, heq, pow_two]
