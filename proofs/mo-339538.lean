import OMAStatements.S_mo_339538

/-! Cowling, Haagerup and Howe stated the assertion in 1988.
Only the Lean formalization is this submission's own. -/
namespace OMA.MO339538
open OMA.S_mo_339538 MeasureTheory MeasureTheory.Measure Set Filter Topology
open scoped ComplexConjugate InnerProductSpace

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

private noncomputable abbrev J := ContinuousMap.toLp (E := ℂ) 2 μ ℂ

private theorem coe_J (f : C(G,ℂ)) : (J μ f : G → ℂ) =ᵐ[μ] f :=
  ContinuousMap.coeFn_toLp μ f

private theorem Jinj : Function.Injective (J μ) := ContinuousMap.toLp_injective μ

private theorem trans_one (w : H μ) : translate μ 1 w = w := by
  apply Lp.ext
  exact (Lp.coeFn_compMeasurePreserving w (measurePreserving_mul_left μ (1 : G)⁻¹)).trans
    (Eventually.of_forall (fun x => by simp))

private theorem trans_mul (a b : G) (w : H μ) :
    translate μ a (translate μ b w) = translate μ (a*b) w := by
  change Lp.compMeasurePreserving _ _ (Lp.compMeasurePreserving _ _ _) = Lp.compMeasurePreserving _ _ _
  rw [← Lp.compMeasurePreserving_comp_apply]
  congr 2
  funext x
  simp [Function.comp_def, mul_assoc]

private theorem trans_cont : Continuous (fun z : G × H μ => translate μ z.1 z.2) := by
  let φ (z : G × H μ) : C(G,G) := ⟨fun x => z.1⁻¹*x, by fun_prop⟩
  have hc : Continuous φ := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : (G × H μ) × G => z.1.1⁻¹ * z.2)
    fun_prop)
  exact continuous_snd.compMeasurePreservingLp hc (fun z => measurePreserving_mul_left μ z.1⁻¹) (by norm_num)

private theorem leftC_cont (f : C(G,ℂ)) : Continuous (fun g : G => leftC g f) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : G × G => f (z.1⁻¹ * z.2))
    fun_prop)

private theorem trans_J (f : C(G,ℂ)) (g : G) : translate μ g (J μ f) = J μ (leftC g f) := by
  apply Lp.ext
  refine (Lp.coeFn_compMeasurePreserving _ _).trans (EventuallyEq.trans ?_ (coe_J μ _).symm)
  exact (measurePreserving_mul_left μ g⁻¹).quasiMeasurePreserving.ae_eq_comp (coe_J μ f)

private theorem trans_mem {v w : H μ} (hw : w ∈ cyclic μ v) (g : G) :
    translate μ g w ∈ cyclic μ v := by
  apply Submodule.span_induction (p := fun w _ => translate μ g w ∈ cyclic μ v) _ _ _ _ hw
  · rintro _ ⟨a,rfl⟩
    rw [trans_mul]
    exact Submodule.subset_span ⟨g*a,rfl⟩
  · simp
  · intro a b _ _ ha hb
    simpa using (cyclic μ v).add_mem ha hb
  · intro r a _ ha
    simpa using (cyclic μ v).smul_mem r ha

private theorem conv_apply (h f : C(G,ℂ)) (x : G) :
    conv μ h f x = ∫ y, h y * f (y⁻¹*x) ∂μ :=
  ContinuousMap.integral_apply ((h.continuous.smul (leftC_cont f)).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)) x

private noncomputable def avg (h : C(G,ℂ)) (w : H μ) : H μ :=
  ∫ g, h g • translate μ g w ∂μ

private theorem avg_integrable (h : C(G,ℂ)) (w : H μ) :
    Integrable (fun g => h g • translate μ g w) μ :=
  (h.continuous.smul ((trans_cont μ).comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private theorem avg_J (h f : C(G,ℂ)) : avg μ h (J μ f) = J μ (conv μ h f) := by
  have hi : Integrable (fun g => h g • leftC g f) μ :=
    (h.continuous.smul (leftC_cont f)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [OMA.S_mo_339538.conv, ← (J μ).integral_comp_comm hi, avg]
  apply integral_congr_ae
  refine Eventually.of_forall fun g => ?_
  change h g • translate μ g (J μ f) = J μ (h g • leftC g f)
  calc h g • translate μ g (J μ f) = h g • J μ (leftC g f) :=
         congrArg (fun z : H μ => h g • z) (trans_J μ f g)
       _ = J μ (h g • leftC g f) := ((J μ).map_smul (h g) (leftC g f)).symm

private theorem continuous_int {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] :
    Continuous (fun f : C(G,F) => ∫ x, f x ∂μ) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  rw [← integral_sub (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  simpa using (norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => f x - g x)
    (Eventually.of_forall (fun x => (f-g).norm_coe_le_norm x)))

private theorem avg_cont (h : C(G,ℂ)) : Continuous (avg μ h) := by
  let F (w : H μ) : C(G,H μ) := ⟨fun g => h g • translate μ g w,
    h.continuous.smul ((trans_cont μ).comp (continuous_id.prodMk continuous_const))⟩
  have hf : Continuous F := ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : H μ × G => h z.2 • translate μ z.2 z.1)
    exact (h.continuous.comp continuous_snd).smul ((trans_cont μ).comp continuous_swap))
  exact (continuous_int μ).comp hf

private noncomputable def test (h : C(G,ℂ)) (x : G) : C(G,ℂ) :=
  ⟨fun y => conj (h (x/y)), by fun_prop⟩

private theorem test_cont (h : C(G,ℂ)) : Continuous (test h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : G × G => conj (h (z.1/z.2)))
    fun_prop)

private noncomputable def smooth (h : C(G,ℂ)) (w : H μ) : C(G,ℂ) :=
  ⟨fun x => inner ℂ (J μ (test h x)) w, ((J μ).continuous.comp (test_cont h)).inner continuous_const⟩

private theorem smooth_cont (h : C(G,ℂ)) : Continuous (smooth μ h) :=
  ContinuousMap.continuous_of_continuous_uncurry _ (by
    change Continuous (fun z : H μ × G => inner ℂ (J μ (test h z.2)) z.1)
    exact (((J μ).continuous.comp (test_cont h)).comp continuous_snd).inner continuous_fst)

private theorem inner_J (f h : C(G,ℂ)) : inner ℂ (J μ f) (J μ h) = ∫ y, conj (f y) * h y ∂μ := by
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coe_J μ f, coe_J μ h] with y hf hh
  rw [hf, hh, RCLike.inner_apply, mul_comm]

private theorem smooth_J (h f : C(G,ℂ)) : smooth μ h (J μ f) = conv μ h f := by
  ext x
  change inner ℂ (J μ (test h x)) (J μ f) = _
  rw [inner_J, conv_apply]
  let : IsMulRightInvariant μ := ⟨fun g => by
    let : IsProbabilityMeasure (μ.map (· * g)) := Measure.isProbabilityMeasure_map (by fun_prop)
    exact isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  let : IsHaarMeasure μ.inv := { }
  let : IsProbabilityMeasure μ.inv := Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  let : IsInvInvariant μ := ⟨isHaarMeasure_eq_of_isProbabilityMeasure _ _⟩
  have hh := integral_div_left_eq_self (fun y : G => h y * f (y⁻¹*x)) μ x
  simpa [test, div_eq_mul_inv, mul_assoc] using hh

private theorem avg_smooth (h : C(G,ℂ)) (w : H μ) : avg μ h w = J μ (smooth μ h w) := by
  have hd : DenseRange (J μ) := ContinuousMap.toLp_denseRange ℂ μ ℂ (p := 2) (by norm_num)
  refine hd.induction_on (p := fun z => avg μ h z = J μ (smooth μ h z)) w
    (isClosed_eq (avg_cont μ h) ((J μ).continuous.comp (smooth_cont μ h))) ?_
  intro f
  rw [smooth_J, avg_J]

variable (v : H μ) [FiniteDimensional ℂ (cyclic μ v)]

private theorem avg_mem (h : C(G,ℂ)) (w : cyclic μ v) : avg μ h w ∈ cyclic μ v := by
  let F (g : G) : cyclic μ v := ⟨h g • translate μ g w, (cyclic μ v).smul_mem _ (trans_mem μ w.2 _)⟩
  have hc : Continuous F :=
    (h.continuous.smul ((trans_cont μ).comp (continuous_id.prodMk continuous_const))).subtype_mk _
  have he := (cyclic μ v).subtypeL.integral_comp_comm (hc.integrable_of_hasCompactSupport (μ := μ)
    (HasCompactSupport.of_compactSpace _))
  change (∫ g, (cyclic μ v).subtypeL (F g) ∂μ) ∈ cyclic μ v
  rw [he]
  exact (∫ g, F g ∂μ).2

private theorem inner_avg (h : C(G,ℂ)) (a b : H μ) :
    inner ℂ a (avg μ h b) = ∫ g, h g * inner ℂ a (translate μ g b) ∂μ := by
  rw [avg, ← integral_inner (avg_integrable μ h b)]
  simp only [inner_smul_right]

private theorem representable (w : cyclic μ v) : ∃ f : C(G,ℂ), J μ f = w := by
  let W := (J μ).toLinearMap.range.comap (cyclic μ v).subtype
  suffices h : W = ⊤ from (show w ∈ W from h.symm ▸ Submodule.mem_top).elim fun f hf => ⟨f,hf⟩
  apply W.orthogonal_eq_bot_iff.mp
  apply bot_unique
  intro b hb
  let c : C(G,ℂ) := ⟨fun g => inner ℂ (b : H μ) (translate μ g b),
    continuous_const.inner ((trans_cont μ).comp (continuous_id.prodMk continuous_const))⟩
  let h : C(G,ℂ) := ⟨fun y => conj (c y), by fun_prop⟩
  let x : cyclic μ v := ⟨avg μ h b, avg_mem μ v h b⟩
  have hx : x ∈ W := ⟨smooth μ h b,(avg_smooth μ h b).symm⟩
  have hz : inner ℂ (b : H μ) (avg μ h b) = 0 := (W.mem_orthogonal' _).mp hb x hx
  rw [inner_avg] at hz
  change (∫ g, conj (c g) * c g ∂μ) = 0 at hz
  simp only [← Complex.normSq_eq_conj_mul_self, integral_complex_ofReal, Complex.ofReal_eq_zero] at hz
  have hcont : Continuous (fun g => Complex.normSq (c g)) := Complex.continuous_normSq.comp c.continuous
  have hae := (integral_eq_zero_iff_of_nonneg (fun y => Complex.normSq_nonneg (c y))
    (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).mp hz
  have he : (fun g => Complex.normSq (c g)) = fun _ => 0 :=
    (hcont.ae_eq_iff_eq (μ := μ) continuous_const).mp hae
  have hb0 : inner ℂ (b : H μ) b = 0 := by
    simpa [c, trans_one] using Complex.normSq_eq_zero.mp (congrFun he 1)
  exact Subtype.ext (inner_self_eq_zero.mp hb0)

private noncomputable def representative (w : cyclic μ v) : C(G,ℂ) :=
  (representable μ v w).choose

private theorem rep_J (w : cyclic μ v) : J μ (representative μ v w) = w :=
  (representable μ v w).choose_spec

private noncomputable def repMap : cyclic μ v →ₗ[ℂ] C(G,ℂ) where
  toFun := representative μ v
  map_add' a b := Jinj μ (by rw [rep_J, map_add, rep_J, rep_J]; rfl)
  map_smul' r a := Jinj μ (by simp only [RingHom.id_apply, rep_J, map_smul]; rfl)

private noncomputable def riesz : cyclic μ v :=
  (InnerProductSpace.toDual ℂ (cyclic μ v)).symm <|
    ((ContinuousMap.evalCLM ℂ (1:G)).toLinearMap.comp (repMap μ v)).toContinuousLinearMap

private theorem rep_one (w : cyclic μ v) :
    inner ℂ (riesz μ v) w = representative μ v w 1 := InnerProductSpace.toDual_symm_apply

private noncomputable def moved (g : G) (w : cyclic μ v) : cyclic μ v :=
  ⟨translate μ g w, trans_mem μ w.2 _⟩

private theorem rep_moved (g : G) (w : cyclic μ v) :
    representative μ v (moved μ v g w) = leftC g (representative μ v w) := by
  apply Jinj μ
  rw [rep_J, ← trans_J, rep_J]
  rfl

private theorem reproduce (w : cyclic μ v) (x : G) :
    inner ℂ (moved μ v x (riesz μ v)) w = representative μ v w x := by
  have he := (translate μ x).inner_map_map ((riesz μ v : cyclic μ v) : H μ) (translate μ x⁻¹ w)
  rw [trans_mul, mul_inv_cancel, trans_one] at he
  change inner ℂ (translate μ x (riesz μ v)) (w : H μ) = _
  rw [he]
  change inner ℂ (riesz μ v) (moved μ v x⁻¹ w) = _
  rw [rep_one, rep_moved]
  simp [leftC]

private noncomputable def kernel := representative μ v (riesz μ v)

private theorem kernel_star (x : G) : kernel μ v x = star (kernel μ v x⁻¹) := by
  have h := (translate μ x).inner_map_map (translate μ x⁻¹ (riesz μ v)) (riesz μ v)
  rw [trans_mul, mul_inv_cancel, trans_one] at h
  rw [kernel, ← reproduce, ← reproduce]
  change inner ℂ (translate μ x (riesz μ v)) (riesz μ v : H μ) =
    star (inner ℂ (translate μ x⁻¹ (riesz μ v)) (riesz μ v : H μ))
  rw [← h]
  exact (inner_conj_symm _ _).symm

private theorem conv_as_inner (f h : C(G,ℂ)) (hs : ∀ y, f y = star (f y⁻¹)) (x : G) :
    conv μ h f x = inner ℂ (translate μ x (J μ f)) (J μ h) := by
  rw [conv_apply, trans_J, inner_J]
  apply integral_congr_ae
  refine Eventually.of_forall fun y => ?_
  change h y * f (y⁻¹*x) = conj (f (x⁻¹*y)) * h y
  rw [hs (y⁻¹*x), mul_inv_rev, inv_inv, mul_comm]
  rfl

private theorem conv_proj (h : C(G,ℂ)) :
    conv μ h (kernel μ v) = representative μ v ((cyclic μ v).orthogonalProjectionOnto (J μ h)) := by
  ext x
  rw [conv_as_inner μ _ _ (kernel_star μ v), ← reproduce]
  change inner ℂ (translate μ x (J μ (representative μ v (riesz μ v)))) (J μ h) = _
  rw [rep_J, Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left]
  rfl

private theorem kernel_property : kernelFor μ (cyclic μ v) (kernel μ v) := by
  refine ⟨?_,kernel_star μ v,?_⟩
  · rw [conv_proj]
    simp [kernel, rep_J]
  · intro w
    constructor
    · intro hw
      let u : cyclic μ v := ⟨w,hw⟩
      refine ⟨representative μ v u,?_⟩
      rw [conv_proj, rep_J, rep_J, Submodule.orthogonalProjectionOnto_mem_subspace_eq_self]
    · rintro ⟨h,rfl⟩
      rw [conv_proj, rep_J]
      exact Subtype.property _

private theorem unique_kernel (q : C(G,ℂ)) (hq : kernelFor μ (cyclic μ v) q) :
    q = kernel μ v := by
  let a : cyclic μ v := ⟨J μ q,(hq.2.2 _).mpr ⟨q,congrArg (J μ) hq.1⟩⟩
  have coeff (y : G) : inner ℂ (J μ q) (translate μ y (J μ q)) = q y⁻¹ := by
    calc _ = conj (inner ℂ (translate μ y (J μ q)) (J μ q)) := (inner_conj_symm _ _).symm
         _ = conj (conv μ q q y) := congrArg conj (conv_as_inner μ q q hq.2.1 y).symm
         _ = q y⁻¹ := by rw [hq.1]; simpa using (hq.2.1 y⁻¹).symm
  have ha : a = riesz μ v := by
    apply ext_inner_right ℂ
    intro w
    obtain ⟨h,hh⟩ := (hq.2.2 _).mp w.2
    have hrep : conv μ h q = representative μ v w := Jinj μ (hh.trans (rep_J μ v w).symm)
    rw [rep_one, ← hrep, conv_apply]
    change inner ℂ (J μ q) (w : H μ) = _
    rw [← hh, ← avg_J, inner_avg]
    simp only [coeff, mul_one]
  apply Jinj μ
  change J μ q = J μ (representative μ v (riesz μ v))
  rw [rep_J]
  exact congrArg Subtype.val ha

private theorem norm_integral (f : C(G,ℂ)) :
    ∫ x, ‖f x‖ ^ 2 ∂μ = ‖J μ f‖ ^ 2 := by
  have he := congrArg Complex.re (inner_J μ f f)
  simp only [← Complex.normSq_eq_conj_mul_self, integral_complex_ofReal, Complex.ofReal_re] at he
  rw [@norm_sq_eq_re_inner ℂ]
  change _ = Complex.re (inner ℂ (J μ f) (J μ f))
  simpa only [Complex.sq_norm] using he.symm

private theorem kernel_norm : (Module.finrank ℂ (cyclic μ v) : ℝ) = ‖J μ (kernel μ v)‖ ^ 2 := by
  classical
  let b := stdOrthonormalBasis ℂ (cyclic μ v)
  let f (i : Fin (Module.finrank ℂ (cyclic μ v))) := representative μ v (b i)
  have point (x : G) : (∑ i, ‖f i x‖ ^ 2) = ‖riesz μ v‖ ^ 2 := by
    simp only [f, ← reproduce, b.sum_sq_norm_inner_left]
    change ‖translate μ x (riesz μ v : H μ)‖ ^ 2 = _
    rw [LinearIsometry.norm_map]
    rfl
  have hi (i) : (∫ x, ‖f i x‖ ^ 2 ∂μ) = 1 := by
    rw [norm_integral]
    change ‖J μ (representative μ v (b i))‖ ^ 2 = 1
    rw [rep_J]
    change ‖b i‖ ^ 2 = 1
    rw [b.norm_eq_one, one_pow]
  calc (Module.finrank ℂ (cyclic μ v) : ℝ) = ∑ i, (∫ x, ‖f i x‖ ^ 2 ∂μ) := by simp [hi]
       _ = ∫ x, ∑ i, ‖f i x‖ ^ 2 ∂μ := (integral_finsetSum _ fun i _ =>
         ((f i).continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).symm
       _ = _ := by simp only [point, integral_const, probReal_univ, one_smul, kernel, rep_J]; rfl

end OMA.MO339538

open OMA.S_mo_339538 OMA.MO339538 MeasureTheory MeasureTheory.Measure in
theorem OMA.solution : type_of% @OMA.S_mo_339538.main := by
  intro G _ _ _ _ _ _ _ μ _ _ v _
  exact ⟨kernel μ v,kernel_property μ v,unique_kernel μ v,kernel_norm μ v⟩
