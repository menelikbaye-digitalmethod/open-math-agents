import OMAStatements.S_mo_350565

open MeasureTheory Set
open scoped Pointwise
open OMA.S_mo_350565

namespace Sol350565

/-- The first two coordinates of a point of `ℝ³`, as a point of `ℝ²`. -/
noncomputable def e12 : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 3)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 3)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The cone map `Φ(u, s) = s ψ(u)`, written on `ℝ³` with `u = (w₀, w₁)` and `s = w₂`. -/
noncomputable def Phi (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (w 2) • ψ (e12 w)

/-- Its derivative. -/
noncomputable def Phi' (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (w 2) • ((fderiv ℝ ψ (e12 w)).comp e12) +
    (EuclideanSpace.proj (2 : Fin 3)).smulRight (ψ (e12 w))

/-- The parameter domain of the cone: `u ∈ A`, `0 < s < 1 / |ψ(u)|`. -/
def coneDom (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (A : Set (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {w | e12 w ∈ A ∧ 0 < w 2 ∧ w 2 * ‖ψ (e12 w)‖ < 1}

/-- The triple product `⟨∂₁ψ × ∂₂ψ, ψ⟩`. -/
noncomputable def triple (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  inner ℝ (normalVec ψ u) (ψ u)

theorem e12_apply (w : EuclideanSpace ℝ (Fin 3)) :
    e12 w = !₂[w 0, w 1] := by
  ext i
  fin_cases i <;> simp [e12, PiLp.single_apply]

/-- S1: `B ∈ 𝓑(M)` gives a Borel parameter set. -/
theorem meas_param {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContinuousOn ψ U) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : MeasurableSet ((Subtype.val : ψ '' U → EuclideanSpace ℝ (Fin 3)) ⁻¹' B)) :
    MeasurableSet (U ∩ ψ ⁻¹' B) := by
  let g : U → ψ '' U := fun x => ⟨ψ x, mem_image_of_mem ψ x.property⟩
  have hg : Continuous g :=
    hψ.domRestrict.subtype_mk (fun x => mem_image_of_mem ψ x.property)
  have hm := hU.measurableSet.subtype_image (hB.preimage hg.measurable)
  have he : (Subtype.val : U → EuclideanSpace ℝ (Fin 2)) ''
      (g ⁻¹' ((Subtype.val : ψ '' U → EuclideanSpace ℝ (Fin 3)) ⁻¹' B)) =
      U ∩ ψ ⁻¹' B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y.property, hy⟩
    · intro hx
      exact ⟨⟨x, hx.1⟩, hx.2, rfl⟩
  exact he ▸ hm

/-- S2: Lusin–Souslin: `π(B)` is Borel. -/
theorem meas_projImage {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    (hψ : ContinuousOn ψ U) (hinj : InjOn ψ U) {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hBM : B ⊆ ψ '' U) (hA : MeasurableSet (U ∩ ψ ⁻¹' B))
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ B) (hπ : InjOn proj B) :
    MeasurableSet (proj '' B) := by
  have heq : (proj ∘ ψ) '' (U ∩ ψ ⁻¹' B) = proj '' B := by
    ext y
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨ψ u, hu.2, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨u, hu, rfl⟩ := hBM hx
      exact ⟨u, ⟨hu, hx⟩, rfl⟩
  rw [← heq]
  refine hA.image_of_continuousOn_injOn ?_ ?_
  · intro u hu
    have hc : ContinuousWithinAt ψ (U ∩ ψ ⁻¹' B) u :=
      (hψ.mono inter_subset_left) u hu
    have hn : ‖ψ u‖ ≠ 0 := norm_ne_zero_iff.mpr (fun h => h0 (h ▸ hu.2))
    change ContinuousWithinAt (fun v => ‖ψ v‖⁻¹ • ψ v) (U ∩ ψ ⁻¹' B) u
    exact (hc.norm.inv₀ hn).smul hc
  · intro a ha b hb hab
    exact hinj ha.1 hb.1 (hπ ha.2 hb.2 hab)

/-- S3: the sphere measure of a measurable subset of the sphere is `3 ·` the volume of its cone. -/
theorem toSphere_eq_cone {X : Set (EuclideanSpace ℝ (Fin 3))} (hX : MeasurableSet X)
    (hXs : X ⊆ Metric.sphere 0 1) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' X) =
      3 * volume (Ioo (0 : ℝ) 1 • X) := by
  rw [Measure.toSphere_apply' volume (measurable_subtype_coe hX)]
  simp only [Subtype.image_preimage_coe, inter_eq_right.mpr hXs,
    finrank_euclideanSpace_fin]
  norm_num

/-- S4: the cone over `π(B)` is the image of the cone domain. -/
theorem cone_eq_image {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} {B : Set (EuclideanSpace ℝ (Fin 3))}
    (hBM : B ⊆ ψ '' U) (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ B) :
    Ioo (0 : ℝ) 1 • (proj '' B) = Phi ψ '' coneDom ψ (U ∩ ψ ⁻¹' B) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨t, ht, z, hz, rfl⟩ := Set.mem_smul.mp hx
    obtain ⟨y, hy, rfl⟩ := hz
    obtain ⟨u, hu, rfl⟩ := hBM hy
    have hn : 0 < ‖ψ u‖ := norm_pos_iff.mpr (fun h => h0 (h ▸ hy))
    let w : EuclideanSpace ℝ (Fin 3) := !₂[u 0, u 1, t / ‖ψ u‖]
    have hw : e12 w = u := by
      rw [e12_apply]
      ext i
      fin_cases i <;> simp [w]
    have hw2 : w 2 = t / ‖ψ u‖ := by simp [w]
    refine ⟨w, ?_, ?_⟩
    · change e12 w ∈ U ∩ ψ ⁻¹' B ∧ 0 < w 2 ∧ w 2 * ‖ψ (e12 w)‖ < 1
      rw [hw, hw2]
      exact ⟨⟨hu, hy⟩, div_pos ht.1 hn, by simpa [ne_of_gt hn] using ht.2⟩
    · simp [Phi, hw, hw2, proj, div_eq_mul_inv, smul_smul]
  · rintro x ⟨w, hw, rfl⟩
    have hn : 0 < ‖ψ (e12 w)‖ :=
      norm_pos_iff.mpr (fun h => h0 (h ▸ hw.1.2))
    refine Set.mem_smul.mpr ⟨w 2 * ‖ψ (e12 w)‖, ⟨mul_pos hw.2.1 hn, hw.2.2⟩,
      proj (ψ (e12 w)), ⟨ψ (e12 w), hw.1.2, rfl⟩, ?_⟩
    simp [proj, Phi, smul_smul, mul_assoc, ne_of_gt hn]

/-- S5: the cone map is one-to-one on the cone domain. -/
theorem injOn_Phi {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hinj : InjOn ψ U)
    {B : Set (EuclideanSpace ℝ (Fin 3))}
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ B) (hπ : InjOn proj B) :
    InjOn (Phi ψ) (coneDom ψ (U ∩ ψ ⁻¹' B)) := by
  intro w hw v hv h
  have hscale (s : ℝ) (hs : 0 < s) (x : EuclideanSpace ℝ (Fin 3)) :
      proj (s • x) = proj x := by
    simp [proj, norm_smul, Real.norm_eq_abs, abs_of_pos hs, smul_smul,
      mul_inv_rev, mul_assoc, ne_of_gt hs]
  have hp : ψ (e12 w) = ψ (e12 v) := by
    apply hπ hw.1.2 hv.1.2
    have he := congrArg proj h
    change proj ((w 2) • ψ (e12 w)) = proj ((v 2) • ψ (e12 v)) at he
    simpa only [hscale (w 2) hw.2.1, hscale (v 2) hv.2.1] using he
  have hu : e12 w = e12 v := hinj hw.1.1 hv.1.1 hp
  have hn : ψ (e12 v) ≠ 0 := fun hz => h0 (hz ▸ hv.1.2)
  have hs : w 2 = v 2 := by
    change (w 2) • ψ (e12 w) = (v 2) • ψ (e12 v) at h
    rw [hp] at h
    exact (smul_left_injective ℝ hn) h
  have hfirst := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hu
  have hsecond := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 1) hu
  rw [e12_apply, e12_apply] at hfirst hsecond
  ext i
  fin_cases i
  · simpa using hfirst
  · simpa using hsecond
  · exact hs

/-- S6: the derivative of the cone map. -/
theorem hasFDerivAt_Phi {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {w : EuclideanSpace ℝ (Fin 3)} (hw : e12 w ∈ U) :
    HasFDerivAt (Phi ψ) (Phi' ψ w) w := by
  have hd : DifferentiableAt ℝ ψ (e12 w) :=
    (hψ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hw)
  exact (EuclideanSpace.proj (2 : Fin 3)).hasFDerivAt.smul
    (hd.hasFDerivAt.comp w e12.hasFDerivAt)

/-- S7: its Jacobian determinant. -/
theorem det_Phi' (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (w : EuclideanSpace ℝ (Fin 3)) :
    (Phi' ψ w).det = (w 2) ^ 2 * triple ψ (e12 w) := by
  classical
  have h0 : e12 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    simp [e12]
  have h1 : e12 (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)) =
      EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    simp [e12]
  have h2 : e12 (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) = 0 := by
    simp [e12]
  change LinearMap.det (Phi' ψ w).toLinearMap = _
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
    Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    OrthonormalBasis.coe_toBasis, Phi', h0, h1, h2, 
    triple, normalVec, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply]
  ring!

/-- S8: the cone domain is measurable. -/
theorem meas_coneDom {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContinuousOn ψ U) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    (hAU : A ⊆ U) :
    MeasurableSet (coneDom ψ A) := by
  classical
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    U.piecewise ψ (fun _ => 0)
  have hg : Measurable g :=
    hψ.measurable_piecewise continuous_const.continuousOn hU.measurableSet
  have he : Measurable e12 := e12.continuous.measurable
  have hs : Measurable (fun w : EuclideanSpace ℝ (Fin 3) => w 2) :=
    (EuclideanSpace.proj (2 : Fin 3)).continuous.measurable
  have hset : coneDom ψ A =
      {w : EuclideanSpace ℝ (Fin 3) |
        e12 w ∈ A ∧ 0 < w 2 ∧ w 2 * ‖g (e12 w)‖ < 1} := by
    ext w
    by_cases hw : e12 w ∈ A
    · simp [coneDom, hw, g, hAU hw]
    · simp [coneDom, hw]
  rw [hset]
  exact (hA.preimage he).inter
    ((measurableSet_lt measurable_const hs).inter
      (measurableSet_lt (hs.mul (hg.comp he).norm) measurable_const))

namespace CodexW82357

noncomputable def split : EuclideanSpace ℝ (Fin 3) ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))))

theorem split_apply (w : EuclideanSpace ℝ (Fin 3)) :
    split w = (w 2, e12 w) := by
  apply Prod.ext
  · rfl
  · rw [e12_apply]
    ext i
    fin_cases i <;> rfl

theorem split_volume : MeasurePreserving split := by
  exact ((MeasurePreserving.id (volume : Measure ℝ)).prod
    (PiLp.volume_preserving_toLp (Fin 2))).comp
      ((volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) (Fin.last 2)).comp
        (PiLp.volume_preserving_ofLp (Fin 3)))

theorem normal_meas (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) :
    Measurable (normalVec ψ) := by
  have hd (i : Fin 2) : Measurable
      (fun u => fderiv ℝ ψ u (EuclideanSpace.single i 1)) :=
    measurable_fderiv_apply_const ℝ ψ _
  have hc (i : Fin 2) (j : Fin 3) : Measurable
      (fun u => (fderiv ℝ ψ u (EuclideanSpace.single i 1)) j) :=
    (PiLp.continuous_apply 2 _ j).measurable.comp (hd i)
  change Measurable (fun u => WithLp.toLp 2
    ![(fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 2 -
      (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 2 *
        (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 1,
      (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 2 *
        (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 0 -
      (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 2,
      (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 0 *
        (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 1 -
      (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 1 *
        (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 0])
  apply (WithLp.measurable_toLp 2 _).comp
  apply measurable_pi_iff.mpr
  intro i
  fin_cases i <;> dsimp <;> fun_prop

theorem radial (k r : ℝ) (hk : 0 ≤ k) (hr : 0 < r) :
    ∫⁻ s in {s : ℝ | 0 < s ∧ s * r < 1}, ENNReal.ofReal (s ^ 2 * k) =
      ENNReal.ofReal (k / (3 * r ^ 3)) := by
  have he : {s : ℝ | 0 < s ∧ s * r < 1} = Ioo 0 r⁻¹ := by
    ext s
    simp only [mem_ofPred_eq, mem_Ioo, ← one_div, lt_div_iff₀ hr]
  rw [he, Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((intervalIntegral.intervalIntegrable_pow 2).mul_const k).1
    (Filter.Eventually.of_forall (fun s => mul_nonneg (sq_nonneg s) hk))]
  rw [← intervalIntegral.integral_of_le (inv_nonneg.mpr hr.le),
    intervalIntegral.integral_mul_const, integral_pow]
  congr 1
  simp only [Nat.reduceAdd, Nat.cast_ofNat, zero_pow (by decide : 3 ≠ 0), sub_zero,
    inv_pow, div_eq_mul_inv, mul_inv_rev]
  ring

end CodexW82357

/-- S9: integrating out the radial variable. -/
theorem lintegral_coneDom {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    (hAU : A ⊆ U) (hA0 : ∀ u ∈ A, ψ u ≠ 0) :
    ∫⁻ w in coneDom ψ A, ENNReal.ofReal ((w 2) ^ 2 * |triple ψ (e12 w)|) =
      ∫⁻ u in A, ENNReal.ofReal (|triple ψ u| / (3 * ‖ψ u‖ ^ 3)) := by
  classical
  let P : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    A.piecewise ψ (fun _ => 0)
  have hP : Measurable P :=
    (hψ.continuousOn.mono hAU).measurable_piecewise continuousOn_const hA
  let K : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun u => |inner ℝ (normalVec ψ u) (P u)|
  have hK : Measurable K := ((CodexW82357.normal_meas ψ).inner hP).abs
  let D : Set (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    {p | p.2 ∈ A ∧ 0 < p.1 ∧ p.1 * ‖P p.2‖ < 1}
  let F : ℝ × EuclideanSpace ℝ (Fin 2) → ENNReal :=
    fun p => ENNReal.ofReal (p.1 ^ 2 * K p.2)
  have hD : MeasurableSet D :=
    (hA.preimage measurable_snd).inter
      ((measurableSet_lt measurable_const measurable_fst).inter
        (measurableSet_lt (measurable_fst.mul (hP.comp measurable_snd).norm)
          measurable_const))
  have hF : Measurable F :=
    ((measurable_fst.pow_const 2).mul (hK.comp measurable_snd)).ennreal_ofReal
  have hpre : CodexW82357.split ⁻¹' D = coneDom ψ A := by
    ext w
    simp only [mem_preimage, CodexW82357.split_apply, D, coneDom, mem_ofPred_eq]
    by_cases hu : e12 w ∈ A <;> simp [hu, P]
  calc
    (∫⁻ w in coneDom ψ A, ENNReal.ofReal ((w 2) ^ 2 * |triple ψ (e12 w)|)) =
        ∫⁻ w in CodexW82357.split ⁻¹' D, F (CodexW82357.split w) := by
      rw [hpre]
      apply setLIntegral_congr_fun (meas_coneDom hU hψ.continuousOn hA hAU)
      intro w hw
      simp [F, K, P, CodexW82357.split_apply, hw.1, triple]
    _ = ∫⁻ p in D, F p := CodexW82357.split_volume.setLIntegral_comp_preimage_emb
      CodexW82357.split.measurableEmbedding F D
    _ = ∫⁻ p, D.indicator F p := (lintegral_indicator hD F).symm
    _ = ∫⁻ u, ∫⁻ s, D.indicator F (s, u) :=
      lintegral_prod_symm' _ (hF.indicator hD)
    _ = ∫⁻ u, A.indicator
        (fun u => ENNReal.ofReal (|triple ψ u| / (3 * ‖ψ u‖ ^ 3))) u := by
      apply lintegral_congr
      intro u
      by_cases hu : u ∈ A
      · rw [Set.indicator_of_mem hu]
        have hi : (fun s => D.indicator F (s, u)) =
            {s : ℝ | 0 < s ∧ s * ‖ψ u‖ < 1}.indicator
              (fun s => ENNReal.ofReal (s ^ 2 * |triple ψ u|)) := by
          funext s
          simp [D, F, K, P, hu, triple, Set.indicator]
        rw [hi, lintegral_indicator (by measurability)]
        exact CodexW82357.radial _ _ (abs_nonneg _) (norm_pos_iff.mpr (hA0 u hu))
      · rw [Set.indicator_of_notMem hu]
        simp [D, hu, Set.indicator]
    _ = ∫⁻ u in A, ENNReal.ofReal (|triple ψ u| / (3 * ‖ψ u‖ ^ 3)) :=
      lintegral_indicator hA _

/-- S10: the source's density times `√g` is `|⟨N, ψ⟩| / |ψ|³`. -/
theorem density_mul_sqrt_gram (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) (hu : ψ u ≠ 0) :
    density ψ u * Real.sqrt (gram ψ u) = |triple ψ u| / ‖ψ u‖ ^ 3 := by
  have hg : gram ψ u = ‖normalVec ψ u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [gram, Matrix.det_fin_two, Matrix.of_apply, normalVec,
      PiLp.inner_apply, Fin.sum_univ_three, Real.inner_apply]
    simp
    <;> ring
  rw [hg, Real.sqrt_sq (norm_nonneg _)]
  by_cases hN : normalVec ψ u = 0
  · simp [density, unitNormal, triple, hN]
  · have hn : ‖normalVec ψ u‖ ≠ 0 := norm_ne_zero_iff.mpr hN
    have hx : ‖ψ u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
    simp only [density, unitNormal, proj, triple, inner_smul_left,
      inner_smul_right, conj_trivial, abs_mul, abs_inv,
      abs_of_nonneg (norm_nonneg _)]
    field_simp

/-- Part 1 of `main`. -/
theorem part1 (U : Set (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (hc : IsGlobalChart U ψ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) (hBM : B ⊆ ψ '' U) (hA : MeasurableSet (U ∩ ψ ⁻¹' B))
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ B) (hπ : InjOn proj B) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' (proj '' B)) =
      ∫⁻ u in U ∩ ψ ⁻¹' B, ENNReal.ofReal (density ψ u * Real.sqrt (gram ψ u)) := by
  obtain ⟨hU, hψ, -, hemb⟩ := hc
  have hinj : InjOn ψ U := fun x hx y hy hxy =>
    congrArg Subtype.val (hemb.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hcont : ContinuousOn ψ U := hψ.continuousOn
  have hAU : U ∩ ψ ⁻¹' B ⊆ U := inter_subset_left
  have hA0 : ∀ u ∈ U ∩ ψ ⁻¹' B, ψ u ≠ 0 := fun u hu h => h0 (h ▸ hu.2)
  have hmeas : MeasurableSet (proj '' B) := meas_projImage hcont hinj hBM hA h0 hπ
  have hsub : proj '' B ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨y, hy, rfl⟩
    have hy0 : y ≠ 0 := fun h => h0 (h ▸ hy)
    have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy0
    simp only [Metric.mem_sphere, dist_zero_right, proj, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn
  rw [toSphere_eq_cone hmeas hsub, cone_eq_image hBM h0]
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume (meas_coneDom hU hcont hA hAU)
      (fun w hw => (hasFDerivAt_Phi hU hψ (hAU hw.1)).hasFDerivWithinAt) (injOn_Phi hinj h0 hπ)]
  have habs : ∀ w : EuclideanSpace ℝ (Fin 3),
      |(Phi' ψ w).det| = (w 2) ^ 2 * |triple ψ (e12 w)| := by
    intro w
    rw [det_Phi', abs_mul, abs_of_nonneg (sq_nonneg _)]
  simp_rw [habs]
  rw [lintegral_coneDom hU hψ hA hAU hA0, ← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  refine setLIntegral_congr_fun hA (fun u hu => ?_)
  have h3 : (3 : ENNReal) = ENNReal.ofReal 3 := by norm_num
  rw [h3, ← ENNReal.ofReal_mul (by norm_num), density_mul_sqrt_gram ψ u (hA0 u hu)]
  congr 1
  have hp : 0 < ‖ψ u‖ ^ 3 := pow_pos (norm_pos_iff.mpr (hA0 u hu)) 3
  field_simp


/-- The radial projection of the chart, `G(u) = π(ψ(u))`. -/
noncomputable def G (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  proj (ψ u)

/-- M0: fibres of `π` on `B` correspond to fibres of `G` on the parameter set. -/
theorem encard_fiber_eq {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hinj : InjOn ψ U)
    {B : Set (EuclideanSpace ℝ (Fin 3))} (hBM : B ⊆ ψ '' U) (ω : EuclideanSpace ℝ (Fin 3)) :
    (B ∩ proj ⁻¹' {ω}).encard = ((U ∩ ψ ⁻¹' B) ∩ G ψ ⁻¹' {ω}).encard := by
  have heq : B ∩ proj ⁻¹' {ω} = ψ '' ((U ∩ ψ ⁻¹' B) ∩ G ψ ⁻¹' {ω}) := by
    ext x
    constructor
    · intro hx
      obtain ⟨u, hu, rfl⟩ := hBM hx.1
      exact ⟨u, ⟨⟨hu, hx.1⟩, hx.2⟩, rfl⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨hu.1.2, hu.2⟩
  rw [heq]
  exact (hinj.mono (fun u hu => hu.1.1)).encard_image

/-- M1: the strict derivative of `G`. -/
theorem hasStrictFDerivAt_G {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ U) (h0 : ψ u ≠ 0) :
    HasStrictFDerivAt (G ψ) ((fderiv ℝ proj (ψ u)).comp (fderiv ℝ ψ u)) u := by
  have hp : ContDiffAt ℝ 1 proj (ψ u) := by
    change ContDiffAt ℝ 1 (fun x : EuclideanSpace ℝ (Fin 3) => ‖x‖⁻¹ • x) (ψ u)
    exact ((contDiffAt_norm ℝ h0).inv (norm_ne_zero_iff.mpr h0)).smul contDiffAt_id
  exact (hp.hasStrictFDerivAt (by norm_num)).comp u
    ((hψ.contDiffAt (hU.mem_nhds hu)).hasStrictFDerivAt (by norm_num))

/-- M2: the derivative of `G` is one-to-one where the triple product does not vanish. -/
theorem DG_injective {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ U) (h0 : ψ u ≠ 0)
    (hT : triple ψ u ≠ 0) :
    Function.Injective ((fderiv ℝ proj (ψ u)).comp (fderiv ℝ ψ u)) := by
  have hd : DifferentiableAt ℝ ψ u :=
    (hψ.differentiableOn (by norm_num)).differentiableAt (hU.mem_nhds hu)
  let D := (fderiv ℝ proj (ψ u)).comp (fderiv ℝ ψ u)
  let r := fun v => ‖ψ v‖
  have hr : DifferentiableAt ℝ r u := hd.norm ℝ h0
  have hg : HasFDerivAt (G ψ) D u :=
    (hasStrictFDerivAt_G hU hψ hu h0).hasFDerivAt
  have he : r • G ψ = ψ := by
    funext v
    by_cases hv : ψ v = 0
    · simp [r, G, proj, hv]
    · simp [r, G, proj, smul_smul, norm_ne_zero_iff.mpr hv]
  have hprod := hr.hasFDerivAt.smul hg
  rw [he] at hprod
  have hder : fderiv ℝ ψ u = r u • D + (fderiv ℝ r u).smulRight (G ψ u) :=
    hprod.fderiv
  let w : EuclideanSpace ℝ (Fin 3) := !₂[u 0, u 1, 1]
  have hw : e12 w = u := by
    rw [e12_apply]
    ext i
    fin_cases i <;> simp [w]
  have hdet : (Phi' ψ w).det ≠ 0 := by
    rw [det_Phi', hw]
    simpa [w] using hT
  have hinj : Function.Injective (Phi' ψ w) := by
    apply LinearMap.ker_eq_bot.mp
    by_contra hn
    exact hdet (LinearMap.det_eq_zero_iff_ker_ne_bot.mpr hn)
  apply (injective_iff_map_eq_zero _).mpr
  intro v hv
  have hvD : D v = 0 := hv
  let c : ℝ := fderiv ℝ r u v * ‖ψ u‖⁻¹
  have hdv : fderiv ℝ ψ u v = c • ψ u := by
    rw [hder]
    simp [hvD, c, G, proj, smul_smul]
  let z : EuclideanSpace ℝ (Fin 3) := !₂[v 0, v 1, -c]
  have hz : e12 z = v := by
    rw [e12_apply]
    ext i
    fin_cases i <;> simp [z]
  have hzker : Phi' ψ w z = 0 := by
    simp [Phi', hw, hz, w, z, hdv]
  have hz0 : z = 0 := hinj (by simpa using hzker)
  have := congrArg e12 hz0
  simpa [hz] using this

/-- M3: a map with an injective strict derivative is one-to-one near the point. -/
theorem injOn_nhds_of_hasStrictFDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    {f' : E →L[ℝ] F} {a : E} (hf : HasStrictFDerivAt f f' a) (hf' : Function.Injective f') :
    ∃ s ∈ nhds a, InjOn f s := by
  obtain ⟨K, hKpos, hK⟩ := f'.toLinearMap.exists_antilipschitzWith
    (LinearMap.ker_eq_bot.mpr hf')
  have hKr : 0 < (K : ℝ) := hKpos
  obtain ⟨s, hs, happrox⟩ := hf.approximates_deriv_on_nhds
    (c := K⁻¹ / 2) (Or.inr (by positivity))
  refine ⟨s, hs, ?_⟩
  intro x hx y hy hxy
  have herr : ‖f' (x - y)‖ ≤ ((K : ℝ)⁻¹ / 2) * ‖x - y‖ := by
    simpa only [hxy, sub_self, zero_sub, norm_neg, NNReal.coe_div,
      NNReal.coe_inv, NNReal.coe_ofNat] using happrox x hx y hy
  have hbound : ‖x - y‖ ≤ (K : ℝ) * ‖f' (x - y)‖ := by
    simpa using hK.le_mul_dist (x - y) 0
  have hhalf : (K : ℝ) * ((K : ℝ)⁻¹ / 2) = 1 / 2 := by
    rw [← mul_div_assoc, mul_inv_cancel₀ (ne_of_gt hKr)]
  have hsmall := mul_le_mul_of_nonneg_left herr hKr.le
  rw [← mul_assoc, hhalf] at hsmall
  have hz : ‖x - y‖ = 0 := by
    nlinarith [norm_nonneg (x - y)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hz)

/-- M4: an open neighbourhood inside `U` on which `G` is one-to-one. -/
theorem exists_open_injOn {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {u : EuclideanSpace ℝ (Fin 2)} (hu : u ∈ U) (h0 : ψ u ≠ 0)
    (hT : triple ψ u ≠ 0) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 2)), IsOpen W ∧ u ∈ W ∧ W ⊆ U ∧ InjOn (G ψ) W := by
  obtain ⟨s, hs, hinj⟩ := injOn_nhds_of_hasStrictFDerivAt
    (hasStrictFDerivAt_G hU hψ hu h0) (DG_injective hU hψ hu h0 hT)
  refine ⟨interior s ∩ U, isOpen_interior.inter hU,
    ⟨mem_interior_iff_mem_nhds.mpr hs, hu⟩, inter_subset_right, ?_⟩
  exact hinj.mono (fun x hx => interior_subset hx.1)

/-- M5: a countable measurable partition of the regular part into pieces where `G` is one-to-one. -/
theorem exists_partition {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    (hAU : A ⊆ U) (hreg : ∀ u ∈ A, ψ u ≠ 0 ∧ triple ψ u ≠ 0) :
    ∃ P : ℕ → Set (EuclideanSpace ℝ (Fin 2)), (∀ k, MeasurableSet (P k)) ∧
      Pairwise (Function.onFun Disjoint P) ∧ (⋃ k, P k) = A ∧ ∀ k, InjOn (G ψ) (P k) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ => ∅, fun _ => MeasurableSet.empty, ?_, by simp, ?_⟩
    · intro i j hij
      simp
    · intro k
      exact Set.injOn_empty _
  choose W hWo hWu hWU hWi using fun u : A =>
    exists_open_injOn hU hψ (hAU u.property)
      (hreg u u.property).1 (hreg u u.property).2
  obtain ⟨T, hTc, hcover⟩ :=
    TopologicalSpace.isOpen_iUnion_countable W hWo
  have hT : T.Nonempty := by
    obtain ⟨a, ha⟩ := hne
    have hmem : a ∈ ⋃ u : A, W u :=
      mem_iUnion.mpr ⟨⟨a, ha⟩, hWu ⟨a, ha⟩⟩
    rw [← hcover] at hmem
    obtain ⟨u, hu⟩ := mem_iUnion.mp hmem
    obtain ⟨ht, _⟩ := mem_iUnion.mp hu
    exact ⟨u, ht⟩
  obtain ⟨f, hf⟩ := hTc.exists_eq_range hT
  have hcov : A ⊆ ⋃ k, W (f k) := by
    intro a ha
    have hmem : a ∈ ⋃ u : A, W u :=
      mem_iUnion.mpr ⟨⟨a, ha⟩, hWu ⟨a, ha⟩⟩
    rw [← hcover, hf] at hmem
    obtain ⟨u, hu⟩ := mem_iUnion.mp hmem
    obtain ⟨hur, hau⟩ := mem_iUnion.mp hu
    obtain ⟨k, rfl⟩ := hur
    exact mem_iUnion.mpr ⟨k, hau⟩
  let V : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k => A ∩ W (f k)
  refine ⟨disjointed V, ?_, disjoint_disjointed V, ?_, ?_⟩
  · exact MeasurableSet.disjointed (fun k => hA.inter (hWo (f k)).measurableSet)
  · rw [iUnion_disjointed]
    change (⋃ k, A ∩ W (f k)) = A
    rw [← inter_iUnion, inter_eq_left.mpr hcov]
  · intro k
    exact (hWi (f k)).mono ((disjointed_subset V k).trans inter_subset_right)

/-- M6: counting preimages piece by piece. -/
theorem tsum_indicator_eq_encard {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)}
    {P : ℕ → Set (EuclideanSpace ℝ (Fin 2))} (hdisj : Pairwise (Function.onFun Disjoint P))
    (hinj : ∀ k, InjOn f (P k)) (ω : EuclideanSpace ℝ (Fin 3)) :
    ∑' k, Set.indicator (f '' P k) (fun _ => (1 : ENNReal)) ω =
      (((⋃ k, P k) ∩ f ⁻¹' {ω}).encard : ENNReal) := by
  classical
  let Q : ℕ → Set (EuclideanSpace ℝ (Fin 2)) := fun k => P k ∩ f ⁻¹' {ω}
  have hsub (k : ℕ) : (Q k).Subsingleton := by
    intro x hx y hy
    exact hinj k hx.1 hy.1
      ((mem_singleton_iff.mp hx.2).trans (mem_singleton_iff.mp hy.2).symm)
  have hm (k : ℕ) : MeasurableSet (Q k) := (hsub k).finite.measurableSet
  have hd : Pairwise (Function.onFun Disjoint Q) := by
    intro i j hij
    exact (hdisj hij).mono inter_subset_left inter_subset_left
  have he : (⋃ k, P k) ∩ f ⁻¹' {ω} = ⋃ k, Q k := by
    ext x
    simp only [Q, mem_inter_iff, mem_iUnion]
    constructor
    · rintro ⟨⟨k, hk⟩, hx⟩
      exact ⟨k, hk, hx⟩
    · rintro ⟨k, hk, hx⟩
      exact ⟨⟨k, hk⟩, hx⟩
  rw [he, ← Measure.count_apply (MeasurableSet.iUnion hm), measure_iUnion hd hm]
  apply tsum_congr
  intro k
  rw [Measure.count_apply (hm k)]
  by_cases hk : ω ∈ f '' P k
  · obtain ⟨x, hx, hfx⟩ := hk
    have hQ : Q k = {x} := by
      apply Set.ext
      intro y
      constructor
      · intro hy
        exact mem_singleton_iff.mpr (hsub k hy ⟨hx, hfx⟩)
      · intro hy
        rw [mem_singleton_iff.mp hy]
        exact ⟨hx, hfx⟩
    have hmem : ω ∈ f '' P k := ⟨x, hx, hfx⟩
    simp [hQ, Set.indicator_of_mem hmem]
  · have hQ : Q k = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hk ⟨x, hx.1, mem_singleton_iff.mp hx.2⟩
    simp [Set.indicator_of_notMem hk, hQ]

/-- M7: the critical part of a Borel parameter set is Borel. -/
theorem meas_critical {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) {A : Set (EuclideanSpace ℝ (Fin 2))} (hA : MeasurableSet A)
    (hAU : A ⊆ U) :
    MeasurableSet {u | u ∈ A ∧ triple ψ u = 0} := by
  classical
  let g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3) :=
    U.piecewise ψ (fun _ => 0)
  have hg : Measurable g :=
    hψ.continuousOn.measurable_piecewise continuousOn_const hU.measurableSet
  have ht : Measurable (fun u => inner ℝ (normalVec ψ u) (g u)) :=
    (CodexW82357.normal_meas ψ).inner hg
  have he : {u | u ∈ A ∧ triple ψ u = 0} =
      A ∩ {u | inner ℝ (normalVec ψ u) (g u) = 0} := by
    ext u
    by_cases hu : u ∈ A
    · simp [hu, triple, g, hAU hu]
    · simp [hu]
  rw [he]
  exact hA.inter (measurableSet_eq_fun ht measurable_const)

/-- M8: the critical set is covered by countably many compact critical sets. -/
theorem critical_cover {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) :
    ∃ K : ℕ → Set (EuclideanSpace ℝ (Fin 2)), (∀ n, IsCompact (K n)) ∧ (∀ n, K n ⊆ U) ∧
      (∀ n, ∀ u ∈ K n, ψ u ≠ 0 ∧ triple ψ u = 0) ∧
      {u | u ∈ U ∧ ψ u ≠ 0 ∧ triple ψ u = 0} ⊆ ⋃ n, K n := by
  have hd (i : Fin 2) : ContinuousOn
      (fun u => fderiv ℝ ψ u (EuclideanSpace.single i 1)) U :=
    (hψ.continuousOn_fderiv_of_isOpen hU le_rfl).clm_apply continuousOn_const
  have hc (i : Fin 2) (j : Fin 3) : ContinuousOn
      (fun u => (fderiv ℝ ψ u (EuclideanSpace.single i 1)) j) U :=
    (PiLp.continuous_apply 2 _ j).comp_continuousOn (hd i)
  have hn : ContinuousOn (normalVec ψ) U := by
    change ContinuousOn (fun u => WithLp.toLp 2
      ![(fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 1 *
          (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 2 -
        (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 2 *
          (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 1,
        (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 2 *
          (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 0 -
        (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 0 *
          (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 2,
        (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 0 *
          (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 1 -
        (fderiv ℝ ψ u (EuclideanSpace.single 0 1)) 1 *
          (fderiv ℝ ψ u (EuclideanSpace.single 1 1)) 0]) U
    apply (PiLp.continuous_toLp 2 _).comp_continuousOn
    apply continuousOn_pi.mpr
    intro i
    fin_cases i <;> dsimp <;> fun_prop
  have ht : ContinuousOn (triple ψ) U := hn.inner hψ.continuousOn
  let V := U ∩ ψ ⁻¹' ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 3)))
  have hv : IsOpen V :=
    hψ.continuousOn.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl
  obtain ⟨F, hFc, -, hF, -⟩ := hv.exists_iUnion_isClosed
  have hvsc : IsSigmaCompact V := by
    rw [← hF]
    exact isSigmaCompact_iUnion F (fun n =>
      isSigmaCompact_univ.of_isClosed_subset (hFc n) (subset_univ _))
  obtain ⟨C, hCc, hC⟩ := hvsc
  have hCV (n : ℕ) : C n ⊆ V := by
    rw [← hC]
    exact subset_iUnion C n
  refine ⟨fun n => C n ∩ (triple ψ) ⁻¹' {0}, ?_, ?_, ?_, ?_⟩
  · intro n
    exact (hCc n).of_isClosed_subset
      ((ht.mono (fun u hu => (hCV n hu).1)).preimage_isClosed_of_isClosed
        (hCc n).isClosed isClosed_singleton) inter_subset_left
  · intro n u hu
    exact (hCV n hu.1).1
  · intro n u hu
    exact ⟨(hCV n hu.1).2, hu.2⟩
  · intro u hu
    have huv : u ∈ V := ⟨hu.1, hu.2.1⟩
    rw [← hC] at huv
    obtain ⟨n, hn⟩ := mem_iUnion.mp huv
    exact mem_iUnion.mpr ⟨n, hn, hu.2.2⟩

/-- M9: a compact critical set has a null spherical image (Sard in the cone picture). -/
theorem toSphere_image_null {U : Set (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)} (hU : IsOpen U)
    (hψ : ContDiffOn ℝ 1 ψ U) (hinj : InjOn ψ U) {K : Set (EuclideanSpace ℝ (Fin 2))}
    (hK : IsCompact K) (hKU : K ⊆ U) (hKc : ∀ u ∈ K, ψ u ≠ 0 ∧ triple ψ u = 0) :
    (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere (Subtype.val ⁻¹' (G ψ '' K)) = 0 := by
  have hc : ContinuousOn (G ψ) K := by
    intro u hu
    have hcu : ContinuousWithinAt ψ K u := (hψ.continuousOn.mono hKU) u hu
    change ContinuousWithinAt (fun v => ‖ψ v‖⁻¹ • ψ v) K u
    exact (hcu.norm.inv₀ (norm_ne_zero_iff.mpr (hKc u hu).1)).smul hcu
  have hm : MeasurableSet (G ψ '' K) := (hK.image_of_continuousOn hc).measurableSet
  have hs : G ψ '' K ⊆ Metric.sphere 0 1 := by
    rintro _ ⟨u, hu, rfl⟩
    have hn : ‖ψ u‖ ≠ 0 := norm_ne_zero_iff.mpr (hKc u hu).1
    simp only [Metric.mem_sphere, dist_zero_right, G, proj, norm_smul,
      norm_inv, norm_norm]
    exact inv_mul_cancel₀ hn
  have hz : (0 : EuclideanSpace ℝ (Fin 3)) ∉ ψ '' K := by
    rintro ⟨u, hu, he⟩
    exact (hKc u hu).1 he
  have hd : K ∩ ψ ⁻¹' (ψ '' K) = K :=
    inter_eq_left.mpr (fun u hu => mem_image_of_mem ψ hu)
  have hi : proj '' (ψ '' K) = G ψ '' K := by
    rw [image_image]
    rfl
  have he := cone_eq_image (U := K) (ψ := ψ) (B := ψ '' K) (Subset.rfl) hz
  rw [hd, hi] at he
  have hn : volume (Phi ψ '' coneDom ψ K) = 0 := by
    apply addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
      (f' := Phi' ψ)
    · intro w hw
      exact (hasFDerivAt_Phi hU hψ (hKU hw.1)).hasFDerivWithinAt
    · intro w hw
      rw [det_Phi', (hKc (e12 w) hw.1).2, mul_zero]
  rw [toSphere_eq_cone hm hs, he, hn, mul_zero]

/-- The identity with multiplicity (conjunct 1 of `main`). -/
theorem multiplicity (U : Set (EuclideanSpace ℝ (Fin 2)))
    (ψ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) (hc : IsGlobalChart U ψ)
    (B : Set (EuclideanSpace ℝ (Fin 3))) (hBM : B ⊆ ψ '' U) (hA : MeasurableSet (U ∩ ψ ⁻¹' B))
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∉ B) :
    ∫⁻ ω, ((B ∩ proj ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))}).encard : ENNReal)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      ∫⁻ u in U ∩ ψ ⁻¹' B, ENNReal.ofReal (density ψ u * Real.sqrt (gram ψ u)) := by
  classical
  let A := U ∩ ψ ⁻¹' B
  let Z := {u | u ∈ A ∧ triple ψ u = 0}
  let R := A \ Z
  let J := fun u => ENNReal.ofReal (density ψ u * Real.sqrt (gram ψ u))
  let σ := (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere
  have hinj : InjOn ψ U := fun x hx y hy hxy =>
    congrArg Subtype.val (hc.2.2.2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  have hAU : A ⊆ U := inter_subset_left
  have hA0 : ∀ u ∈ A, ψ u ≠ 0 := fun u hu h => h0 (h ▸ hu.2)
  have hZ : MeasurableSet Z := meas_critical hc.1 hc.2.1 hA hAU
  have hZA : Z ⊆ A := fun _ hu => hu.1
  have hR : MeasurableSet R := hA.diff hZ
  have hRU : R ⊆ U := fun _ hu => hAU hu.1
  have hreg : ∀ u ∈ R, ψ u ≠ 0 ∧ triple ψ u ≠ 0 := by
    intro u hu
    exact ⟨hA0 u hu.1, fun h => hu.2 ⟨hu.1, h⟩⟩
  have hJZ : ∫⁻ u in Z, J u = 0 := by
    calc
      (∫⁻ u in Z, J u) = ∫⁻ u in Z, (0 : ENNReal) := by
        apply setLIntegral_congr_fun hZ
        intro u hu
        dsimp [J]
        rw [density_mul_sqrt_gram ψ u (hA0 u hu.1), hu.2]
        simp
      _ = 0 := by simp
  have hremove : (∫⁻ u in A, J u) = ∫⁻ u in R, J u := by
    have he : R ∪ Z = A := by
      ext u
      simp only [R, mem_union, mem_diff]
      constructor
      · rintro (h | h)
        · exact h.1
        · exact hZA h
      · intro h
        by_cases hz : u ∈ Z
        · exact Or.inr hz
        · exact Or.inl ⟨h, hz⟩
    have hd : Disjoint R Z := by
      apply Set.disjoint_left.mpr
      exact fun u hu hz => hu.2 hz
    rw [← he, lintegral_union hZ hd, hJZ, add_zero]
  obtain ⟨P, hPm, hPd, hPe, hPi⟩ := exists_partition hc.1 hc.2.1 hR hRU hreg
  have hPR : ∀ k, P k ⊆ R := by
    intro k u hu
    rw [← hPe]
    exact mem_iUnion.mpr ⟨k, hu⟩
  have hPU : ∀ k, P k ⊆ U := fun k _ hu => hRU (hPR k hu)
  have hpiece : ∀ k, MeasurableSet (G ψ '' P k) ∧
      σ (Subtype.val ⁻¹' (G ψ '' P k)) = ∫⁻ u in P k, J u := by
    intro k
    have hsub : ψ '' P k ⊆ ψ '' U := image_mono (hPU k)
    have hpre : U ∩ ψ ⁻¹' (ψ '' P k) = P k := by
      ext u
      constructor
      · rintro ⟨hu, v, hv, he⟩
        have huv : v = u := hinj (hPU k hv) hu he
        exact huv ▸ hv
      · intro hu
        exact ⟨hPU k hu, mem_image_of_mem ψ hu⟩
    have hm : MeasurableSet (U ∩ ψ ⁻¹' (ψ '' P k)) := by
      rw [hpre]
      exact hPm k
    have hz : (0 : EuclideanSpace ℝ (Fin 3)) ∉ ψ '' P k := by
      rintro ⟨u, hu, he⟩
      exact (hreg u (hPR k hu)).1 he
    have hp : InjOn proj (ψ '' P k) := by
      rintro x ⟨u, hu, rfl⟩ y ⟨v, hv, rfl⟩ he
      exact congrArg ψ (hPi k hu hv he)
    have he : proj '' (ψ '' P k) = G ψ '' P k := by
      rw [image_image]
      rfl
    constructor
    · rw [← he]
      exact meas_projImage hc.2.1.continuousOn hinj hsub hm hz hp
    · have h := part1 U ψ hc (ψ '' P k) hsub hm hz hp
      rw [he, hpre] at h
      exact h
  have hnull : σ (Subtype.val ⁻¹' (G ψ '' Z)) = 0 := by
    obtain ⟨K, hKc, hKU, hKr, hcover⟩ := critical_cover hc.1 hc.2.1
    have hkn : ∀ n, σ (Subtype.val ⁻¹' (G ψ '' K n)) = 0 := fun n =>
      toSphere_image_null hc.1 hc.2.1 hinj (hKc n) (hKU n) (hKr n)
    apply measure_mono_null (t := ⋃ n, Subtype.val ⁻¹' (G ψ '' K n))
    · intro ω hω
      obtain ⟨u, hu, he⟩ := hω
      have hcvr := hcover ⟨hAU hu.1, hA0 u hu.1, hu.2⟩
      obtain ⟨n, hn⟩ := mem_iUnion.mp hcvr
      exact mem_iUnion.mpr ⟨n, ⟨u, hn, he⟩⟩
    · exact measure_iUnion_null hkn
  have hfiber : ∀ᵐ (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ∂σ,
      ((B ∩ proj ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))}).encard : ENNReal) =
        ((R ∩ G ψ ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))}).encard : ENNReal) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp hnull] with ω hω
    rw [encard_fiber_eq hinj hBM]
    have he : A ∩ G ψ ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))} =
        R ∩ G ψ ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))} := by
      ext u
      constructor
      · intro hu
        refine ⟨⟨hu.1, ?_⟩, hu.2⟩
        intro hz
        exact hω ⟨u, hz, hu.2⟩
      · intro hu
        exact ⟨hu.1.1, hu.2⟩
    change ((A ∩ G ψ ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))}).encard : ENNReal) = _
    rw [he]
  let F := fun k (ω : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) =>
    (G ψ '' P k).indicator (fun _ => (1 : ENNReal)) (ω : EuclideanSpace ℝ (Fin 3))
  have hFm : ∀ k, Measurable (F k) := by
    intro k
    exact (measurable_const.indicator (hpiece k).1).comp measurable_subtype_coe
  have hFi : ∀ k, (∫⁻ ω, F k ω ∂σ) = ∫⁻ u in P k, J u := by
    intro k
    calc
      (∫⁻ ω, F k ω ∂σ) = σ (Subtype.val ⁻¹' (G ψ '' P k)) := by
        have he : F k = (Subtype.val ⁻¹' (G ψ '' P k)).indicator
            (fun _ => (1 : ENNReal)) := by
          funext ω
          simp [F, Set.indicator]
        rw [he]
        exact lintegral_indicator_one ((hpiece k).1.preimage measurable_subtype_coe)
      _ = _ := (hpiece k).2
  calc
    (∫⁻ ω, ((B ∩ proj ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))}).encard : ENNReal) ∂σ) =
        ∫⁻ ω, ((R ∩ G ψ ⁻¹' {(ω : EuclideanSpace ℝ (Fin 3))}).encard : ENNReal) ∂σ :=
      lintegral_congr_ae hfiber
    _ = ∫⁻ ω, ∑' k, F k ω ∂σ := by
      apply lintegral_congr
      intro ω
      simpa only [F, hPe] using (tsum_indicator_eq_encard hPd hPi
        (ω : EuclideanSpace ℝ (Fin 3))).symm
    _ = ∑' k, ∫⁻ ω, F k ω ∂σ := lintegral_tsum (fun k => (hFm k).aemeasurable)
    _ = ∑' k, ∫⁻ u in P k, J u := tsum_congr hFi
    _ = ∫⁻ u in R, J u := by
      rw [← hPe]
      exact (lintegral_iUnion hPm hPd J).symm
    _ = ∫⁻ u in A, J u := hremove.symm

end Sol350565

theorem OMA.solution : type_of% @OMA.S_mo_350565.main := by
  intro U ψ hc B hBM hB h0
  have hA := Sol350565.meas_param hc.1 hc.2.1.continuousOn hB
  refine ⟨Sol350565.multiplicity U ψ hc B hBM hA h0, fun hπ => ⟨?_, Sol350565.part1 U ψ hc B hBM hA h0 hπ⟩⟩
  have hinj : InjOn ψ U := fun x hx y hy hxy =>
    congrArg Subtype.val (hc.2.2.2.injective (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) hxy)
  exact (Sol350565.meas_projImage hc.2.1.continuousOn hinj hBM hA h0 hπ).preimage
    measurable_subtype_coe
