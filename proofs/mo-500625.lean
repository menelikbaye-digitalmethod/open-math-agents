import OMAStatements.S_mo_500625

open Set MeasureTheory Filter Topology
open scoped ENNReal BigOperators
noncomputable section

namespace OMA.Mo500625

open OMA.S_mo_500625

universe u v
private abbrev B := lp (fun _ : ℕ => ℝ) ⊤
private abbrev L1 (ι : Type) := lp (fun _ : ι => ℝ) 1
private abbrev U := Set.Icc (0 : ℝ) 1
private abbrev μ := (volume : Measure ℝ).restrict U
private abbrev C := ℕ → Bool

private theorem positive (X : Type u) (V : Type v)
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace V] [BorelSpace V] [TopologicalSpace.SeparableSpace V]
    (G : Submodule ℝ (X × V)) (hc : IsClosed (G : Set (X × V)))
    (hg : ∀ y, (0, y) ∈ G → y = 0) :
    MeasurableSet (domain (G : Set (X × V))) := by
  -- The quotient identifies the domain with the preimage of the vertical range.
  let W := (X × V) ⧸ G
  let : MeasurableSpace W := borel W
  let : BorelSpace W := ⟨rfl⟩
  let j : V → W := fun y => Submodule.Quotient.mk (0, y)
  let i : X → W := fun x => Submodule.Quotient.mk (x, 0)
  have hj : Continuous j := G.mkQL.continuous.comp (continuous_const.prodMk continuous_id)
  have hi : Continuous i := G.mkQL.continuous.comp (continuous_id.prodMk continuous_const)
  have hji : Function.Injective j := by
    intro a b hab
    apply sub_eq_zero.mp
    apply hg
    have h := (Submodule.Quotient.eq G).mp hab
    simpa only [Prod.mk_sub_mk, sub_self] using h
  have heq : domain (G : Set (X × V)) = i ⁻¹' range j := by
    change {x : X | ∃ y, (x, y) ∈ G} = _
    ext x
    constructor
    · rintro ⟨y, hy⟩
      refine ⟨-y, (Submodule.Quotient.eq G).mpr ?_⟩
      have hn := G.neg_mem hy
      simpa only [Prod.mk_sub_mk, Prod.neg_mk, zero_sub, sub_zero] using hn
    · rintro ⟨y, hy⟩
      refine ⟨-y, ?_⟩
      have h := (Submodule.Quotient.eq G).mp hy.symm
      simpa only [Prod.mk_sub_mk, sub_zero, zero_sub] using h
  rw [heq]
  exact hi.measurable (measurableSet_range_of_continuous_injective hj hji)

private theorem cantor_card : Cardinal.mk C = Cardinal.continuum := by
  rw [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.mk_bool]
  simpa only [Cardinal.lift_id] using Cardinal.two_power_aleph0

private theorem exists_nonborel_superset (s : Set C) (hs : s.Countable) :
    ∃ t : Set C, s ⊆ t ∧ ¬ MeasurableSet[borel C] t := by
  classical
  let : MeasurableSpace C := borel C
  obtain ⟨b, hb, -, hbase⟩ := TopologicalSpace.exists_countable_basis C
  have hbound : Cardinal.mk {t : Set C | MeasurableSet t} ≤ Cardinal.continuum := by
    change Cardinal.mk {t : Set C | MeasurableSet[borel C] t} ≤ Cardinal.continuum
    rw [hbase.borel_eq_generateFrom]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum
      ((Cardinal.le_aleph0_iff_set_countable.mpr hb).trans Cardinal.aleph0_le_continuum)
  by_contra! hall
  have hc : Cardinal.mk (sᶜ : Set C) = Cardinal.continuum := by
    rw [← cantor_card]
    have : Infinite C := Cardinal.infinite_iff.mpr (cantor_card ▸ Cardinal.aleph0_le_continuum)
    exact Cardinal.mk_compl_of_infinite s
      ((Cardinal.le_aleph0_iff_set_countable.mpr hs).trans_lt
        (cantor_card.symm ▸ Cardinal.aleph0_lt_continuum))
  -- Subsets of the complement give distinct supersets of the countable set.
  let f : Set (sᶜ : Set C) → {t : Set C | MeasurableSet t} :=
    fun u => ⟨s ∪ ((↑) : (sᶜ : Set C) → C) '' u, hall _ subset_union_left⟩
  have hf : Function.Injective f := by
    intro a b hab
    have h : s ∪ ((↑) : (sᶜ : Set C) → C) '' a =
        s ∪ ((↑) : (sᶜ : Set C) → C) '' b := congrArg Subtype.val hab
    have pre (u : Set (sᶜ : Set C)) :
        ((↑) : (sᶜ : Set C) → C) ⁻¹' (s ∪ ((↑) : (sᶜ : Set C) → C) '' u) = u := by
      rw [preimage_union, Subtype.val_injective.preimage_image]
      have h0 : ((↑) : (sᶜ : Set C) → C) ⁻¹' s = ∅ := eq_empty_iff_forall_notMem.mpr
        fun x => x.property
      rw [h0, empty_union]
    rw [← pre a, ← pre b, h]
  have hle := (Cardinal.mk_le_of_injective hf).trans hbound
  rw [Cardinal.mk_set, hc] at hle
  exact (Cardinal.cantor _).not_ge hle

private abbrev Test := Σ n : ℕ, Finset (Fin n → Bool)

private instance : Infinite Test :=
  Infinite.of_injective (fun n => (⟨n, ∅⟩ : Test)) fun _ _ h => congrArg Sigma.fst h

private def tests : ℕ ≃ Test := (Denumerable.ofEncodableOfInfinite Test).eqv.symm

private def initialBits (n : ℕ) (x : C) : Fin n → Bool := fun k => x k

private def signTest (q : Test) (x : C) : ℝ :=
  if initialBits q.1 x ∈ q.2 then 1 else -1

private theorem norm_signTest (q : Test) (x : C) : ‖signTest q x‖ = 1 := by
  unfold signTest
  split <;> norm_num

private theorem continuous_signTest (q : Test) : Continuous (signTest q) := by
  have hp : Continuous (initialBits q.1) := continuous_pi fun k => continuous_apply (k : ℕ)
  exact (continuous_of_discreteTopology :
    Continuous (fun p : Fin q.1 → Bool => if p ∈ q.2 then (1 : ℝ) else -1)).comp hp

private theorem signs_on_finite (s : Finset C) (a : C → ℝ) :
    ∃ q : Test, ∀ x ∈ s, a x * signTest q x = ‖a x‖ := by
  classical
  have sep (x y : C) (hne : x ≠ y) : ∃ k, x k ≠ y k := by
    by_contra! h
    exact hne (funext h)
  -- A finite collection of distinct sequences is separated by a common initial segment.
  let k (p : C × C) := if h : p.1 ≠ p.2 then (sep _ _ h).choose else 0
  let n := (s ×ˢ s).sup k + 1
  have hi : Set.InjOn (initialBits n) (s : Set C) := by
    intro x hx y hy hp
    by_contra hne
    have hk : k (x, y) < n := Nat.lt_succ_of_le
      (Finset.le_sup (f := k) (Finset.mem_product.mpr ⟨hx, hy⟩))
    have he := congrFun hp (⟨k (x, y), hk⟩ : Fin n)
    exact (sep x y hne).choose_spec (by simpa [initialBits, k, hne] using he)
  refine ⟨⟨n, (s.filter fun x => 0 ≤ a x).image (initialBits n)⟩, ?_⟩
  intro x hx
  have hm : initialBits n x ∈ (s.filter fun x => 0 ≤ a x).image (initialBits n) ↔ 0 ≤ a x := by
    simp only [Finset.mem_image, Finset.mem_filter]
    exact ⟨fun ⟨y, ⟨hy, hay⟩, he⟩ => hi hy hx he ▸ hay, fun ha => ⟨x, ⟨hx, ha⟩, rfl⟩⟩
  by_cases ha : 0 ≤ a x
  · simp [signTest, hm, ha, Real.norm_eq_abs, abs_of_nonneg]
  · simp [signTest, hm, ha, Real.norm_eq_abs, abs_of_neg (lt_of_not_ge ha)]

private def signVector (x : C) : B :=
  ⟨fun n => signTest (tests n) x, memℓp_infty ⟨1, by
    rintro _ ⟨n, rfl⟩
    exact (norm_signTest _ _).le⟩⟩

private theorem norm_signVector (x : C) : ‖signVector x‖ ≤ 1 :=
  lp.norm_le_of_forall_le zero_le_one fun n => (norm_signTest (tests n) x).le

private theorem sum_norm (a : L1 C) : Summable fun x => ‖a x‖ := by
  simpa using (lp.memℓp a).summable (by norm_num : 0 < (1 : ℝ≥0∞).toReal)

private theorem norm_l1 (a : L1 C) : ‖a‖ = ∑' x, ‖a x‖ := by
  simpa using lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ℝ≥0∞).toReal) a

private theorem norm_mul_sign_le (a : L1 C) (x : C) : ‖a x • signVector x‖ ≤ ‖a x‖ := by
  rw [norm_smul]
  simpa only [mul_one] using
    mul_le_mul_of_nonneg_left (norm_signVector x) (norm_nonneg (a x))

private theorem sum_sign_norm (a : L1 C) : Summable fun x => ‖a x • signVector x‖ :=
  (sum_norm a).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_mul_sign_le a)

private theorem sum_sign (a : L1 C) : Summable fun x => a x • signVector x :=
  (sum_sign_norm a).of_norm

private def signMap : L1 C →L[ℝ] B :=
  LinearMap.mkContinuous
    { toFun := fun a => ∑' x, a x • signVector x
      map_add' := fun a b => by
        change (∑' x, (a x + b x) • signVector x) = _
        simpa only [add_smul] using (sum_sign a).tsum_add (sum_sign b)
      map_smul' := fun c a => by
        change (∑' x, (c * a x) • signVector x) = c • ∑' x, a x • signVector x
        simpa only [mul_smul] using ((sum_sign a).tsum_const_smul c) }
    1 fun a => by
      change ‖∑' x, a x • signVector x‖ ≤ 1 * ‖a‖
      rw [one_mul, norm_l1]
      exact (norm_tsum_le_tsum_norm (sum_sign_norm a)).trans <|
        (sum_sign_norm a).tsum_le_tsum
          (fun x => by simpa only [norm_smul, mul_one] using
            mul_le_mul_of_nonneg_left (norm_signVector x) (norm_nonneg (a x))) (sum_norm a)

private theorem signMap_single [DecidableEq C] (x : C) (c : ℝ) :
    signMap (lp.single (E := fun _ : C => ℝ) 1 x c) = c • signVector x := by
  change (∑' i, lp.single (E := fun _ : C => ℝ) 1 x c i • signVector i) = _
  rw [tsum_eq_single x]
  · rw [lp.single_apply_self]
  · intro i hi
    rw [lp.single_apply_ne (E := fun _ : C => ℝ) 1 x c hi, zero_smul]

private theorem norm_signMap_finset [DecidableEq C] (s : Finset C) (a : L1 C) :
    ‖signMap (∑ x ∈ s, lp.single 1 x (a x))‖ = ‖∑ x ∈ s, lp.single 1 x (a x)‖ := by
  let b : L1 C := ∑ x ∈ s, lp.single 1 x (a x)
  have hb : ‖b‖ = ∑ x ∈ s, ‖a x‖ := by
    simpa [b] using
      (lp.norm_sum_single (p := 1) (by norm_num : 0 < (1 : ℝ≥0∞).toReal) (fun x => a x) s)
  obtain ⟨q, hq⟩ := signs_on_finite s (fun x => a x)
  let n := tests.symm q
  have hn : signMap b n = ∑ x ∈ s, ‖a x‖ := by
    simp only [b, map_sum, signMap_single, lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul,
      Pi.smul_apply]
    apply Finset.sum_congr rfl
    intro x hx
    change a x * signTest (tests n) x = _
    simpa [n] using hq x hx
  refine le_antisymm ?_ ?_
  · change ‖∑' x, b x • signVector x‖ ≤ ‖b‖
    rw [norm_l1]
    exact (norm_tsum_le_tsum_norm (sum_sign_norm b)).trans <|
      (sum_sign_norm b).tsum_le_tsum (norm_mul_sign_le b) (sum_norm b)
  · rw [hb, ← Real.norm_of_nonneg (Finset.sum_nonneg fun x _ => norm_nonneg (a x)), ← hn]
    exact lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) _ n

private theorem signMap_isometry : Isometry signMap := by
  classical
  apply AddMonoidHomClass.isometry_of_norm
  intro a
  have h : Tendsto (fun s : Finset C => ∑ x ∈ s, lp.single 1 x (a x)) atTop (𝓝 a) :=
    lp.hasSum_single (p := 1) (by simp) a
  have h₁ := signMap.continuous.continuousAt.tendsto.comp h
  have h₂ := continuous_norm.continuousAt.tendsto.comp h₁
  have h₃ := continuous_norm.continuousAt.tendsto.comp h
  exact tendsto_nhds_unique (by simpa only [Function.comp_def, norm_signMap_finset] using h₂) h₃


private def weight (n : ℕ) : ℝ := (1 / 2) ^ n

private theorem weight_pos (n : ℕ) : 0 < weight n := by
  unfold weight
  positivity

private theorem summable_weight : Summable weight :=
  summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)

private def compressedTerm (b : B) (n : ℕ) : H :=
  lp.single 2 n (weight n * b n)

private theorem norm_compressedTerm (b : B) (n : ℕ) :
    ‖compressedTerm b n‖ ≤ weight n * ‖b‖ := by
  rw [compressedTerm, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2),
    norm_mul, Real.norm_of_nonneg (weight_pos n).le]
  exact mul_le_mul_of_nonneg_left
    (lp.norm_apply_le_norm (by simp : (⊤ : ℝ≥0∞) ≠ 0) b n) (weight_pos n).le

private theorem summable_compressed_norm (b : B) : Summable fun n => ‖compressedTerm b n‖ :=
  (summable_weight.mul_right ‖b‖).of_nonneg_of_le (fun _ => norm_nonneg _) (norm_compressedTerm b)

private def compress : B →L[ℝ] H :=
  LinearMap.mkContinuous
    { toFun := fun b => ∑' n, compressedTerm b n
      map_add' := fun b c => by
        simpa only [compressedTerm, lp.coeFn_add, Pi.add_apply, mul_add, lp.single_add] using
          ((summable_compressed_norm b).of_norm.tsum_add (summable_compressed_norm c).of_norm)
      map_smul' := fun c b => by
        have h (n : ℕ) : compressedTerm (c • b) n = c • compressedTerm b n := by
          unfold compressedTerm
          rw [← lp.single_smul]
          change lp.single 2 n (weight n * (c * b n)) =
            lp.single (E := fun _ : ℕ => ℝ) 2 n (c * (weight n * b n))
          congr 1
          ring
        simp only [h, RingHom.id_apply]
        exact (summable_compressed_norm b).of_norm.tsum_const_smul c }
    (∑' n, weight n) fun b => by
      change ‖∑' n, compressedTerm b n‖ ≤ (∑' n, weight n) * ‖b‖
      rw [← summable_weight.tsum_mul_right]
      exact (norm_tsum_le_tsum_norm (summable_compressed_norm b)).trans <|
        (summable_compressed_norm b).tsum_le_tsum (norm_compressedTerm b)
          (summable_weight.mul_right ‖b‖)

private theorem compress_apply (b : B) (n : ℕ) :
    compress b n = weight n * b n := by
  change (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 2 n) (∑' k, compressedTerm b k) = _
  rw [ContinuousLinearMap.map_tsum _ (summable_compressed_norm b).of_norm, tsum_eq_single n]
  · exact lp.single_apply_self 2 n _
  · intro k hk
    exact lp.single_apply_ne 2 k _ (Ne.symm hk)

private theorem compress_injective : Function.Injective compress := by
  intro a b h
  apply Subtype.ext
  funext n
  have he := congrArg (fun z : H => z n) h
  rw [compress_apply, compress_apply] at he
  exact mul_left_cancel₀ (weight_pos n).ne' he

private theorem continuous_compressed_sign : Continuous (fun x => compress (signVector x)) := by
  change Continuous (fun x => ∑' n, compressedTerm (signVector x) n)
  refine continuous_tsum (u := weight) ?_ summable_weight ?_
  · intro n
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp
      ((continuous_signTest (tests n)).const_mul (weight n))
  · intro n x
    exact (norm_compressedTerm _ _).trans (by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left (norm_signVector x) (weight_pos n).le)

private def stepIndex (x : ℝ) : ℕ := ⌊x⁻¹⌋₊ - 1

private def step (b : B) (x : ℝ) : ℝ := b (stepIndex x)

private theorem measure_stepInterval_pos (n : ℕ) :
    0 < μ (Ioc (((n : ℝ) + 2)⁻¹) (((n : ℝ) + 1)⁻¹)) := by
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < (n : ℝ) + 2 := by positivity
  have hsub : Ioc (((n : ℝ) + 2)⁻¹) (((n : ℝ) + 1)⁻¹) ⊆ U := by
    intro x hx
    refine ⟨(inv_pos.mpr h2).le.trans hx.1.le, hx.2.trans ?_⟩
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  rw [Measure.restrict_apply measurableSet_Ioc, inter_eq_left.mpr hsub, Real.volume_Ioc,
    ENNReal.ofReal_pos, sub_pos]
  exact inv_lt_inv₀ h2 h1 |>.mpr (by linarith)

private theorem stepIndex_of_mem (n : ℕ) {x : ℝ}
    (hx : x ∈ Ioc (((n : ℝ) + 2)⁻¹) (((n : ℝ) + 1)⁻¹)) : stepIndex x = n := by
  have h1 : 0 < (n : ℝ) + 1 := by positivity
  have h2 : 0 < (n : ℝ) + 2 := by positivity
  have hpos : 0 < x := (inv_pos.mpr h2).trans hx.1
  have he : ⌊x⁻¹⌋₊ = n + 1 := by
    apply (Nat.floor_eq_iff (inv_nonneg.mpr hpos.le)).mpr
    push_cast
    refine ⟨(le_inv_comm₀ h1 hpos).mpr hx.2, ?_⟩
    linarith [(inv_lt_comm₀ hpos h2).mpr hx.1]
  simp [stepIndex, he]

private theorem memLp_step (b : B) : MemLp (step b) ⊤ μ := by
  apply memLp_top_of_bound _ ‖b‖ (Eventually.of_forall fun x =>
    lp.norm_apply_le_norm (by simp) b (stepIndex x))
  exact ((measurable_of_countable (fun n : ℕ => b (n - 1))).comp
    (Nat.measurable_floor.comp measurable_inv)).aestronglyMeasurable

private def stepLinear : B →ₗ[ℝ] Y where
  toFun b := (memLp_step b).toLp (step b)
  map_add' b c := (memLp_step b).toLp_add (memLp_step c)
  map_smul' c b := (memLp_step b).toLp_const_smul c

private theorem norm_stepLinear (b : B) : ‖stepLinear b‖ = ‖b‖ := by
  change ‖(memLp_step b).toLp (step b)‖ = ‖b‖
  let f := (memLp_step b).toLp (step b)
  have hnorm : ‖f‖ = (eLpNormEssSup (step b) μ).toReal := by
    rw [Lp.norm_def, eLpNorm_congr_ae (MemLp.coeFn_toLp (memLp_step b)), eLpNorm_exponent_top]
  apply le_antisymm
  · rw [hnorm]
    have hf : eLpNormEssSup (step b) μ ≤ ENNReal.ofReal ‖b‖ :=
      eLpNormEssSup_le_of_ae_bound (Eventually.of_forall fun x =>
        lp.norm_apply_le_norm (by simp) b (stepIndex x))
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf).trans_eq
      (ENNReal.toReal_ofReal (norm_nonneg b))
  · apply lp.norm_le_of_forall_le (norm_nonneg f)
    intro n
    have hAE : ∀ᵐ x ∂μ, ‖step b x‖ ≤ ‖f‖ := by
      filter_upwards [ae_le_eLpNormEssSup (f := step b) (μ := μ)] with x hx
      have ht : eLpNormEssSup (step b) μ ≠ ⊤ := by
        rw [← eLpNorm_exponent_top]
        exact (memLp_step b).eLpNorm_lt_top.ne
      simpa only [hnorm, ← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)] using
        ENNReal.toReal_mono ht hx
    by_contra! h
    have hnull := (ae_iff.mp hAE)
    have hs : Ioc (((n : ℝ) + 2)⁻¹) (((n : ℝ) + 1)⁻¹) ⊆
        {x | ¬ ‖step b x‖ ≤ ‖f‖} := by
      intro x hx
      simpa only [mem_ofPred_eq, step, stepIndex_of_mem n hx, not_le] using h
    exact (measure_stepInterval_pos n).ne' (measure_mono_null hs hnull)

private def stepEmbed : B →ₗᵢ[ℝ] Y := ⟨stepLinear, norm_stepLinear⟩


private theorem separable_H : TopologicalSpace.SeparableSpace H := by
  classical
  let assemble (s : Finset ℕ) (a : s → ℝ) : H := ∑ n : s, lp.single 2 (n : ℕ) (a n)
  let rational : (Σ s : Finset ℕ, s → ℚ) → H :=
    fun q => assemble q.1 fun n => (q.2 n : ℝ)
  refine ⟨⟨range rational, countable_range _, fun a => ?_⟩⟩
  have h : Tendsto (fun s : Finset ℕ => ∑ n ∈ s, lp.single 2 n (a n)) atTop (𝓝 a) :=
    lp.hasSum_single (p := 2) (by simp) a
  apply isClosed_closure.mem_of_tendsto h
  apply Eventually.of_forall
  intro s
  have hf : Continuous (assemble s) := by
    apply continuous_finsetSum
    intro n _
    exact (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 2 n).continuous.comp
      (continuous_apply n)
  have hd : DenseRange (fun q : s → ℚ => fun n => (q n : ℝ)) :=
    DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have hc := mem_closure_image hf.continuousAt (hd (fun n => a n))
  have hsub : assemble s '' range (fun q : s → ℚ => fun n => (q n : ℝ)) ⊆ range rational := by
    rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
    exact mem_range_self (⟨s, q⟩ : Σ s : Finset ℕ, s → ℚ)
  rw [← Finset.sum_coe_sort s (fun n => lp.single (E := fun _ : ℕ => ℝ) 2 n (a n))]
  exact closure_mono hsub hc

private def atom (x : C) : L1 C := by
  classical
  exact lp.single 1 x 1

private theorem atom_apply_self (x : C) : atom x x = 1 := by
  classical
  exact lp.single_apply_self (E := fun _ : C => ℝ) 1 x 1

private theorem atom_apply_ne {x z : C} (h : z ≠ x) : atom x z = 0 := by
  classical
  exact lp.single_apply_ne (E := fun _ : C => ℝ) 1 x 1 h

private theorem atom_distance {x z : C} (h : x ≠ z) : 1 ≤ dist (atom x) (atom z) := by
  rw [dist_eq_norm]
  refine le_trans ?_ (lp.norm_apply_le_norm (by simp : (1 : ℝ≥0∞) ≠ 0) (atom x - atom z) x)
  change 1 ≤ ‖atom x x - atom z x‖
  rw [atom_apply_self, atom_apply_ne h]
  norm_num

private def embed : L1 C →L[ℝ] Y :=
  stepEmbed.toContinuousLinearMap.comp signMap

private theorem embed_isometry : Isometry embed :=
  stepEmbed.isometry.comp signMap_isometry

private theorem nonseparable_Y : ¬ TopologicalSpace.SeparableSpace Y := by
  intro h
  let : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have hi : Topology.IsClosedEmbedding (fun x => embed (atom x)) := by
    apply Metric.isClosedEmbedding_of_pairwise_le_dist (ε := 1) zero_lt_one
    intro x z hxz
    rw [embed_isometry.dist_eq]
    exact atom_distance hxz
  have hs : TopologicalSpace.SeparableSpace C := hi.isEmbedding.separableSpace
  have hc : Countable C := TopologicalSpace.separableSpace_iff_countable.mp hs
  have hle : Cardinal.mk C ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  rw [cantor_card] at hle
  exact Cardinal.aleph0_lt_continuum.not_ge hle

private def supported (t : Set C) : Submodule ℝ (L1 C) where
  carrier := {a | ∀ x ∉ t, a x = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x hx
    change a x + b x = 0
    rw [ha x hx, hb x hx, add_zero]
  smul_mem' := by
    intro c a ha x hx
    change c * a x = 0
    rw [ha x hx, mul_zero]

private theorem isClosed_supported (t : Set C) : IsClosed (supported t : Set (L1 C)) := by
  have he : (supported t : Set (L1 C)) =
      ⋂ x : (tᶜ : Set C), (lp.evalCLM ℝ (fun _ : C => ℝ) 1 (x : C)) ⁻¹' ({0} : Set ℝ) := by
    ext a
    simp only [mem_iInter, mem_preimage, mem_singleton_iff, Subtype.forall]
    rfl
  rw [he]
  exact isClosed_iInter fun x => isClosed_singleton.preimage
    (lp.evalCLM ℝ (fun _ : C => ℝ) 1 x).continuous

private theorem atom_supported {t : Set C} {x : C} : atom x ∈ supported t ↔ x ∈ t := by
  constructor
  · intro h
    by_contra hx
    exact one_ne_zero ((atom_apply_self x).symm.trans (h x hx))
  · intro hx z hz
    exact atom_apply_ne (fun h => hz (h.symm ▸ hx))

private def A : L1 C →L[ℝ] H := compress.comp signMap

private theorem A_injective : Function.Injective A :=
  compress_injective.comp signMap_isometry.injective

private theorem A_atom_continuous : Continuous (fun x => A (atom x)) := by
  classical
  have h : ∀ x, signMap (atom x) = signVector x := by
    intro x
    simpa only [atom, one_smul] using signMap_single x 1
  simpa only [A, ContinuousLinearMap.comp_apply, h] using continuous_compressed_sign

private theorem counterexample_H : Counterexample H := by
  classical
  obtain ⟨s, hs, hsd⟩ := TopologicalSpace.exists_countable_dense C
  obtain ⟨t, hst, ht⟩ := exists_nonborel_superset s hs
  have htd : Dense t := hsd.mono hst
  let E := supported t
  have : CompleteSpace E := (isClosed_supported t).completeSpace_coe
  let a : E →L[ℝ] H := A.comp E.subtypeL
  let j : E →L[ℝ] Y := embed.comp E.subtypeL
  have hj : Isometry j := embed_isometry.comp isometry_subtype_coe
  have ha : Function.Injective a := A_injective.comp Subtype.val_injective
  let F := a.prod j
  let S := F.toLinearMap.range
  have hS : IsClosed (S : Set (H × Y)) := by
    have hf := IsUniformEmbedding.of_comp F.uniformContinuous uniformContinuous_snd
      (show IsUniformEmbedding (Prod.snd ∘ F) from hj.isUniformEmbedding)
    exact hf.isUniformInducing.isComplete_range.isClosed
  -- Extend the graph from the closure of the range by projecting onto that closure.
  let M := a.toLinearMap.range.topologicalClosure
  have hM : (M : Set H) = closure (range a) := Submodule.topologicalClosure_coe _
  have hMc : IsClosed (M : Set H) := hM ▸ isClosed_closure
  have : CompleteSpace M := hMc.isComplete.completeSpace_coe
  let p := M.orthogonalProjectionOnto
  let P := M.starProjection
  let G := S.comap (P.prodMap (ContinuousLinearMap.id ℝ Y)).toLinearMap
  have hg (x : H) (y : Y) : (x, y) ∈ G ↔ ∃ u : E, a u = P x ∧ j u = y := by
    change (∃ u : E, (a u, j u) = (P x, y)) ↔ _
    simp only [Prod.mk.injEq]
  have hd (x : H) : x ∈ domain (G : Set (H × Y)) ↔ P x ∈ range a := by
    constructor
    · rintro ⟨y, hy⟩
      obtain ⟨u, hu, -⟩ := (hg x y).mp hy
      exact ⟨u, hu⟩
    · rintro ⟨u, hu⟩
      exact ⟨j u, (hg x (j u)).mpr ⟨u, hu, rfl⟩⟩
  refine ⟨G, hS.preimage (P.prodMap (ContinuousLinearMap.id ℝ Y)).continuous, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨u, hu, hu'⟩ := (hg 0 y).mp hy
    have hu0 : u = 0 := ha (by simpa only [map_zero] using hu)
    simpa only [hu0, map_zero] using hu'.symm
  · let aM : E →L[ℝ] M := a.codRestrict M fun u => by
      rw [show a u ∈ M ↔ a u ∈ (M : Set H) from Iff.rfl, hM]
      exact subset_closure (mem_range_self _)
    have haM : DenseRange aM := by
      rw [DenseRange, Subtype.dense_iff, ← Set.range_comp]
      exact hM.le
    have hp : Function.Surjective p := fun m =>
      ⟨m, M.orthogonalProjectionOnto_mem_subspace_eq_self m⟩
    convert haM.preimage (p.isOpenMap hp) using 1
    ext x
    rw [hd]
    change (∃ u : E, a u = P x) ↔ ∃ u : E, aM u = p x
    simp only [Subtype.ext_iff]
    rfl
  · let : MeasurableSpace H := borel H
    let : BorelSpace H := ⟨rfl⟩
    let : MeasurableSpace C := borel C
    let : BorelSpace C := ⟨rfl⟩
    intro hmeas
    have hb (x : C) : P (A (atom x)) = A (atom x) := by
      apply Submodule.starProjection_eq_self_iff.mpr
      change A (atom x) ∈ (M : Set H)
      rw [hM]
      have hsub : (fun z => A (atom z)) '' t ⊆ range a := by
        rintro _ ⟨z, hz, rfl⟩
        exact ⟨⟨atom z, atom_supported.mpr hz⟩, rfl⟩
      exact closure_mono hsub (mem_closure_image A_atom_continuous.continuousAt (htd x))
    have heq : (fun x => A (atom x)) ⁻¹' domain (G : Set (H × Y)) = t := by
      ext x
      change _ ∈ domain (G : Set (H × Y)) ↔ _
      rw [hd, hb]
      constructor
      · rintro ⟨u, hu⟩
        have he : (u : L1 C) = atom x := A_injective hu
        exact atom_supported.mp (he ▸ u.property)
      · intro hx
        exact ⟨⟨atom x, atom_supported.mpr hx⟩, rfl⟩
    exact ht (heq ▸ A_atom_continuous.measurable hmeas)

private theorem counterexample_prod : Counterexample (H × Y) := by
  obtain ⟨G, hc, hg, hd, hn⟩ := counterexample_H
  let Q := (ContinuousLinearMap.fst ℝ H Y).prodMap (ContinuousLinearMap.id ℝ Y)
  let G' := G.comap Q.toLinearMap
  have hdom : domain (G' : Set ((H × Y) × Y)) = domain (G : Set (H × Y)) ×ˢ univ := by
    ext v
    simp only [domain, mem_prod, mem_univ, and_true]
    rfl
  refine ⟨G', hc.preimage Q.continuous, hg, ?_, ?_⟩
  · rw [hdom]
    exact hd.prod dense_univ
  · let : MeasurableSpace (H × Y) := borel (H × Y)
    let : BorelSpace (H × Y) := ⟨rfl⟩
    let : MeasurableSpace H := borel H
    let : BorelSpace H := ⟨rfl⟩
    intro hm
    have he : (fun x : H => (x, (0 : Y))) ⁻¹' domain (G' : Set ((H × Y) × Y)) =
        domain (G : Set (H × Y)) := by
      rw [hdom]
      ext x
      simp
    exact hn (he ▸ (continuous_id.prodMk continuous_const).measurable hm)

private theorem nonseparable_prod : ¬ TopologicalSpace.SeparableSpace (H × Y) := by
  intro h
  exact nonseparable_Y ((Prod.snd_surjective : Function.Surjective (Prod.snd : H × Y → Y)).denseRange.separableSpace continuous_snd)

end OMA.Mo500625

open OMA.Mo500625 OMA.S_mo_500625

theorem OMA.solution : type_of% @OMA.S_mo_500625.main := by
  exact ⟨positive, separable_H, nonseparable_Y, counterexample_H,
    nonseparable_prod, counterexample_prod⟩
