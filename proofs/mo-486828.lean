import OMAStatements.S_mo_486828

open scoped BigOperators ContDiff ENat Manifold
open MeasureTheory Set Function

namespace OMA.S_mo_486828

section ReferenceMeasure

variable {n : ℕ} {M : Type*} [TopologicalSpace M]
  [ChartedSpace (Model n) M] [MeasurableSpace M] [BorelSpace M]
  (ν : ReferenceVolume n M)

private theorem measure_in_chart (p : M) {s : Set M}
    (hs : s ⊆ (chartAt (Model n) p).source)
    (ht : MeasurableSet ((chartAt (Model n) p) '' s)) :
    ν.measure s = ∫⁻ y in (chartAt (Model n) p) '' s,
      ENNReal.ofReal |chartCoefficient ν.form p y| ∂(volume : Measure (Model n)) := by
  let e := chartAt (Model n) p
  have he : AEMeasurable (e : M → Model n) (ν.measure.restrict e.source) :=
    e.continuousOn.aemeasurable e.open_source.measurableSet
  have htarget : e '' s ⊆ e.target := (e.mapsTo.mono_left hs).image_subset
  calc
    ν.measure s = Measure.map (e : M → Model n) (ν.measure.restrict e.source) (e '' s) := by
      rw [Measure.map_apply_of_aemeasurable he ht, Measure.restrict_apply' e.open_source.measurableSet,
        e.injOn.preimage_image_inter hs]
    _ = _ := by
      change Measure.map ((chartAt (Model n) p) : M → Model n)
        (ν.measure.restrict e.source) (e '' s) = _
      rw [ν.map_restrict p, withDensity_apply _ ht, Measure.restrict_restrict_of_subset htarget]

private theorem reference_measure_finite : IsFiniteMeasureOnCompacts ν.measure := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model n) M
  let _ : IsLocallyFiniteMeasure ν.measure := by
    constructor
    intro x
    let e := chartAt (Model n) x
    obtain ⟨K, hK, hxK, hKe⟩ := exists_compact_subset e.open_source (mem_chart_source _ x)
    have hC : IsCompact (e '' K) := hK.image_of_continuousOn (e.continuousOn.mono hKe)
    have hs : MeasurableSet (e '' K) := hC.isClosed.measurableSet
    have htarget : e '' K ⊆ e.target := (e.mapsTo.mono_left hKe).image_subset
    let coeff (y : Model n) := |chartCoefficient ν.form x y|
    have hcont : ContinuousOn coeff (e '' K) :=
      (continuous_abs.comp_continuousOn (ν.smooth x).continuousOn).mono htarget
    obtain ⟨B, hB⟩ := hC.bddAbove_image hcont
    refine ⟨K, mem_interior_iff_mem_nhds.mp hxK, ?_⟩
    calc
      ν.measure K = ∫⁻ y in e '' K, ENNReal.ofReal (coeff y) ∂volume :=
        measure_in_chart ν x hKe hs
      _ ≤ ∫⁻ _ in e '' K, ENNReal.ofReal B ∂volume := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hs] with y hy
        exact ENNReal.ofReal_le_ofReal (hB (mem_image_of_mem coeff hy))
      _ = ENNReal.ofReal B * volume (e '' K) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hC.measure_lt_top
  infer_instance

variable [IsManifold (𝓘(ℝ, Model n)) ∞ M]

omit [BorelSpace M] in
private theorem chart_coefficient_ne_zero (p : M) {y : Model n}
    (hy : y ∈ (chartAt (Model n) p).target) : chartCoefficient ν.form p y ≠ 0 := by
  intro hz
  let e := chartAt (Model n) p
  let D := (mdifferentiable_chart (I := 𝓘(ℝ, Model n)) p).symm.mfderiv hy
  let b := (Pi.basisFun ℝ (Fin n)).map D.toLinearEquiv
  apply ν.nonvanishing (e.symm y)
  apply ContinuousAlternatingMap.toAlternatingMap_injective
  change (ν.form (e.symm y)).toAlternatingMap = 0
  have hb : (ν.form (e.symm y)).toAlternatingMap b = 0 := hz
  rw [AlternatingMap.eq_smul_basis_det b (ν.form (e.symm y)).toAlternatingMap, hb, zero_smul]

private theorem reference_measure_positive : ν.measure.IsOpenPosMeasure := by
  constructor
  intro U hU hUn hz
  obtain ⟨x, hx⟩ := hUn
  let e := chartAt (Model n) x
  let V := U ∩ e.source
  let S := e '' V
  have hV : IsOpen V := hU.inter e.open_source
  have hxs : x ∈ V := ⟨hx, mem_chart_source _ _⟩
  have hvs : V ⊆ e.source := inter_subset_right
  have hS : IsOpen S := e.isOpen_image_of_subset_source hV hvs
  have htarget : S ⊆ e.target := (e.mapsTo.mono_left hvs).image_subset
  have hvol : (volume : Measure (Model n)) S ≠ 0 :=
    hS.measure_ne_zero _ ⟨e x, mem_image_of_mem _ hxs⟩
  have h0 : ν.measure V = 0 :=
    nonpos_iff_eq_zero.mp (hz ▸ measure_mono (μ := ν.measure) (inter_subset_left : V ⊆ U))
  have hf : AEMeasurable (fun y ↦ ENNReal.ofReal |chartCoefficient ν.form x y|)
      ((volume : Measure (Model n)).restrict S) :=
    ((ENNReal.continuous_ofReal.comp_continuousOn
      (continuous_abs.comp_continuousOn (ν.smooth x).continuousOn)).mono htarget).aemeasurable
      hS.measurableSet
  have hzero := (lintegral_eq_zero_iff' hf).mp ((measure_in_chart ν x hvs hS.measurableSet).symm.trans h0)
  have habsurd : ∀ᵐ y ∂((volume : Measure (Model n)).restrict S), False := by
    filter_upwards [ae_restrict_mem hS.measurableSet, hzero] with y hy hzy
    exact (ENNReal.ofReal_pos.mpr (abs_pos.mpr (chart_coefficient_ne_zero ν x (htarget hy)))).ne' hzy
  have hμ : (volume : Measure (Model n)).restrict S = 0 :=
    ae_eq_bot.mp (Filter.eventually_false_iff_eq_bot.mp habsurd)
  exact hvol (Measure.restrict_eq_zero.mp hμ)

end ReferenceMeasure

section CompactForms

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (Model n) M]

private def compactForms (n : ℕ) (M : Type*) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (Model n) M] : Submodule ℝ (TopForm n M) where
  carrier := {f | HasCompactSupport (f : M → ℝ)}
  zero_mem' := HasCompactSupport.zero
  add_mem' := fun hf hg ↦ HasCompactSupport.add hf hg
  smul_mem' := fun r _ hf ↦ HasCompactSupport.smul_left (f := fun _ : M ↦ r) hf

private def supportedIn (U : Set M) : Submodule ℝ (compactForms n M) where
  carrier := {f | tsupport (f.val : M → ℝ) ⊆ U}
  zero_mem' := by simp [tsupport]
  add_mem' := fun {f g} hf hg ↦
    (tsupport_add (f.val : M → ℝ) (g.val : M → ℝ)).trans (union_subset hf hg)
  smul_mem' := fun r f hf ↦
    (tsupport_smul_subset_right (fun _ : M ↦ r) (f.val : M → ℝ)).trans hf

private noncomputable def integrate [MeasurableSpace M] [BorelSpace M]
    (μ : Measure M) [IsFiniteMeasureOnCompacts μ] : compactForms n M →ₗ[ℝ] ℝ where
  toFun f := ∫ x, f.val x ∂μ
  map_add' f g :=
    integral_add ((map_continuous (f.val : TopForm n M)).integrable_of_hasCompactSupport f.property)
      ((map_continuous (g.val : TopForm n M)).integrable_of_hasCompactSupport g.property)
  map_smul' r f := integral_smul r (f.val : M → ℝ)

variable [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Model n)) ∞ M]

private theorem exists_unit_integral [MeasurableSpace M] [BorelSpace M] (μ : Measure M) [IsFiniteMeasureOnCompacts μ]
    [μ.IsOpenPosMeasure] {U : Set M} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ f : compactForms n M, f ∈ supportedIn U ∧ integrate μ f = 1 := by
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model n) M
  obtain ⟨x, hx⟩ := hne
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_subset hU hx
  obtain ⟨f, hf0, hf1, hf01⟩ :=
    exists_contMDiffMap_zero_one_of_isClosed (n := (⊤ : ℕ∞)) (𝓘(ℝ, Model n))
            (s := (interior K)ᶜ) (t := {x}) isOpen_interior.isClosed_compl isClosed_singleton
      (by
        rw [Set.disjoint_left]
        intro y hy hxy
        obtain rfl := mem_singleton_iff.mp hxy
        exact hy hxK)
  have hfK : tsupport (f : M → ℝ) ⊆ K := by
    apply closure_minimal _ hK.isClosed
    intro y hy
    by_contra hyK
    exact hy (hf0 (fun hy' ↦ hyK (interior_subset hy')))
  have hfcc : HasCompactSupport (f : M → ℝ) :=
    hK.of_isClosed_subset isClosed_closure hfK
  let g : compactForms n M := ⟨f, hfcc⟩
  have hpos : 0 < integrate μ g :=
    integral_pos_of_integrable_nonneg_nonzero (x := x) (map_continuous f)
      ((map_continuous f).integrable_of_hasCompactSupport hfcc)
      (fun y ↦ (hf01 y).1) (by
        have h : f x = 1 := hf1 (mem_singleton x)
        rw [h]
        exact one_ne_zero)
  exact ⟨(integrate μ g)⁻¹ • g,
    (supportedIn U).smul_mem _ (hfK.trans hKU), by
      rw [map_smul]
      exact inv_mul_cancel₀ hpos.ne'⟩

private theorem exists_local_sum (f : compactForms n M) :
    ∃ l : List (compactForms n M), l.sum = f ∧
      ∀ g ∈ l, ∃ p : M, g ∈ supportedIn (chartAt (Model n) p).source := by
  classical
  let _ : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace (Model n) M
  obtain ⟨ρ, hρ⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate_chartAt_source (𝓘(ℝ, Model n)) M
  let g : M → compactForms n M := fun i ↦
    ⟨ρ i * f.val, f.property.mono (support_mul_subset_right _ _)⟩
  -- Keep the finitely many pieces meeting the compact support.
  let s := (ρ.locallyFinite.finite_nonempty_inter_compact f.property).toFinset
  have hsum : ∑ i ∈ s, g i = f := by
    apply Subtype.ext
    ext x
    let ev : compactForms n M →ₗ[ℝ] ℝ :=
      (LinearMap.proj x).comp
        (ContMDiffMap.coeFnLinearMap.comp (compactForms n M).subtype)
    change ev (∑ i ∈ s, g i) = ev f
    rw [map_sum]
    change (∑ i ∈ s, ρ i x * f.val x) = f.val x
    by_cases hf : f.val x = 0
    · simp [hf]
    rw [← Finset.sum_mul]
    have hr : ∑ i ∈ s, ρ i x = 1 := by
      rw [← ρ.sum_eq_one (mem_univ x)]
      symm
      apply finsum_eq_sum_of_support_subset (fun i ↦ ρ i x)
      intro i hi
      exact (Set.Finite.mem_toFinset _).mpr ⟨x, hi, subset_tsupport _ hf⟩
    rw [hr, one_mul]
  refine ⟨s.toList.map g, ?_, ?_⟩
  · simpa using hsum
  · intro u hu
    obtain ⟨i, -, rfl⟩ := List.mem_map.mp hu
    exact ⟨i, tsupport_mul_subset_left.trans (hρ i)⟩

end CompactForms

section EqualIntegrals

variable {M F ι : Type*} [TopologicalSpace M] [ConnectedSpace M]
  [AddCommGroup F] [Module ℝ F]
  (U : ι → Set M) (E : ι → Submodule ℝ F) (L : F →ₗ[ℝ] ℝ)

private theorem sum_of_local_zero (f : F) (hf : f ∈ ⨆ i, E i ⊓ LinearMap.ker L) :
    ∃ l : List F, l.sum = f ∧ ∀ g ∈ l, L g = 0 ∧ ∃ i, g ∈ E i := by
  refine Submodule.iSup_induction (fun i ↦ E i ⊓ LinearMap.ker L) (x := f)
    (motive := fun f ↦ ∃ l : List F, l.sum = f ∧ ∀ g ∈ l, L g = 0 ∧ ∃ i, g ∈ E i)
    hf ?_ ?_ ?_
  · intro i g hg
    refine ⟨[g], by simp, ?_⟩
    intro h hh
    simp only [List.mem_singleton] at hh
    subst h
    exact ⟨hg.2, i, hg.1⟩
  · exact ⟨[], rfl, by simp⟩
  · rintro g h ⟨lg, hg, hl⟩ ⟨lh, hh, hr⟩
    refine ⟨lg ++ lh, by simp [hg, hh], ?_⟩
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hl a ha
    · exact hr a ha

private theorem quotient_unit_eq (u : ι → F)
    (hU : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (hu : ∀ i, u i ∈ E i ∧ L (u i) = 1)
    (hoverlap : ∀ i j, (U i ∩ U j).Nonempty → ∃ b : F, b ∈ E i ∧ b ∈ E j ∧ L b = 1)
    (i₀ : ι) :
    ∀ i, (⨆ j, E j ⊓ LinearMap.ker L : Submodule ℝ F).mkQ (u i) =
      (⨆ j, E j ⊓ LinearMap.ker L : Submodule ℝ F).mkQ (u i₀) := by
  -- In the quotient, local changes of integral zero vanish.
  let K : Submodule ℝ F := ⨆ i, E i ⊓ LinearMap.ker L
  let q := K.mkQ
  have same : ∀ i j, (U i ∩ U j).Nonempty → q (u i) = q (u j) := by
    intro i j hij
    obtain ⟨b, hbi, hbj, hb⟩ := hoverlap i j hij
    have eq (k : ι) (hk : b ∈ E k) : q (u k) = q b := by
      apply sub_eq_zero.mp
      rw [← map_sub]
      have hm : u k - b ∈ K :=
        le_iSup (fun i ↦ E i ⊓ LinearMap.ker L) k
          ⟨(E k).sub_mem (hu k).1 hk, by simp [(hu k).2, hb]⟩
      exact (Submodule.Quotient.mk_eq_zero K).mpr hm
    exact (eq i hbi).trans (eq j hbj).symm
  -- Any chart meeting this set is contained in it.
  let S := {x : M | ∃ i, x ∈ U i ∧ q (u i) = q (u i₀)}
  have hopen : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    rintro x ⟨i, hxi, hi⟩
    exact Filter.mem_of_superset ((hU i).mem_nhds hxi) (fun _ hy ↦ ⟨i, hy, hi⟩)
  have hcopen : IsOpen Sᶜ := by
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨i, hi⟩ := hcover x
    exact Filter.mem_of_superset ((hU i).mem_nhds hi) fun y hy ↦ by
      rintro ⟨j, hyj, hj⟩
      exact hx ⟨i, hi, (same i j ⟨y, hy, hyj⟩).trans hj⟩
  obtain ⟨x₀, hx₀⟩ := hn i₀
  have hS : S = univ :=
    IsClopen.eq_univ ⟨isOpen_compl_iff.mp hcopen, hopen⟩ ⟨x₀, i₀, hx₀, rfl⟩
  intro i
  obtain ⟨x, hx⟩ := hn i
  have hxS : x ∈ S := by simp [hS]
  obtain ⟨j, hj, hq⟩ := hxS
  exact (same i j ⟨x, hx, hj⟩).trans hq

private theorem local_zero_of_integral_zero (u : ι → F)
    (hU : ∀ i, IsOpen (U i)) (hn : ∀ i, (U i).Nonempty) (hcover : ∀ x : M, ∃ i, x ∈ U i)
    (hu : ∀ i, u i ∈ E i ∧ L (u i) = 1)
    (hoverlap : ∀ i j, (U i ∩ U j).Nonempty → ∃ b : F, b ∈ E i ∧ b ∈ E j ∧ L b = 1)
    (i₀ : ι) (l : List F) (hl : ∀ f ∈ l, ∃ i, f ∈ E i) (hz : L l.sum = 0) :
    ∃ z : List F, z.sum = l.sum ∧ ∀ g ∈ z, L g = 0 ∧ ∃ i, g ∈ E i := by
  let K : Submodule ℝ F := ⨆ i, E i ⊓ LinearMap.ker L
  let q := K.mkQ
  have hunit : ∀ i, q (u i) = q (u i₀) :=
    quotient_unit_eq U E L u hU hn hcover hu hoverlap i₀
  have hlocal (f : F) (hf : ∃ i, f ∈ E i) : q f = L f • q (u i₀) := by
    obtain ⟨i, hi⟩ := hf
    have hm : f - L f • u i ∈ K :=
      le_iSup (fun i ↦ E i ⊓ LinearMap.ker L) i
        ⟨(E i).sub_mem hi ((E i).smul_mem _ (hu i).1), by simp [(hu i).2]⟩
    have hq : q (f - L f • u i) = 0 := (Submodule.Quotient.mk_eq_zero K).mpr hm
    simpa only [map_sub, map_smul, hunit, sub_eq_zero] using hq
  have hs : q l.sum = L l.sum • q (u i₀) := by
    clear hz
    induction l with
    | nil => simp
    | cons f l ih =>
      simp only [List.sum_cons, map_add, add_smul]
      rw [hlocal f (hl f (List.mem_cons_self ..)), ih (fun g hg ↦ hl g (List.mem_cons_of_mem _ hg))]
  have hzq : q l.sum = 0 := by simp [hs, hz]
  exact sum_of_local_zero E L _ ((Submodule.Quotient.mk_eq_zero K).mp hzq)

end EqualIntegrals

end OMA.S_mo_486828

open OMA.S_mo_486828

private theorem support_realize {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [MeasurableSpace M]
    (ν : ReferenceVolume n M) (f : TopForm n M) :
    formSupport (f.realize ν) = tsupport (f : M → ℝ) := by
  unfold formSupport tsupport
  congr 1
  ext x
  change f x • ν.form x ≠ 0 ↔ f x ≠ 0
  constructor
  · intro h hx
    exact h (by rw [hx, zero_smul])
  · intro hx hz
    apply ν.nonvanishing x
    calc
      ν.form x = (f x)⁻¹ • (f x • ν.form x) := (inv_smul_smul₀ hx _).symm
      _ = 0 := by rw [hz, smul_zero]

private noncomputable def realizeAddHom {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Model n) M] [MeasurableSpace M]
    (ν : ReferenceVolume n M) : TopForm n M →+ AlternatingField n M where
  toFun f := f.realize ν
  map_zero' := by
    funext x
    exact zero_smul ℝ (ν.form x)
  map_add' f g := by
    funext x
    exact add_smul (f x) (g x) (ν.form x)

private theorem sum_list_entries {G F : Type*} [AddCommMonoid F] (l : List G) (f : G → F) :
    (∑ i : Fin l.length, f (l.get i)) = (l.map f).sum := by
  rw [← List.sum_ofFn, ← Function.comp_def, ← List.map_ofFn, List.ofFn_get]

theorem OMA.solution : type_of% @OMA.S_mo_486828.main := by
  classical
  intro n M _ _ _ _ _ _ _ _ ν α β hα hβ hmass
  let μ := ν.measure
  let _ : IsFiniteMeasureOnCompacts μ := reference_measure_finite ν
  let _ : μ.IsOpenPosMeasure := reference_measure_positive ν
  let A : compactForms n M := ⟨α, by
    change IsCompact (tsupport (α : M → ℝ))
    simpa only [support_realize] using hα⟩
  let B : compactForms n M := ⟨β, by
    change IsCompact (tsupport (β : M → ℝ))
    simpa only [support_realize] using hβ⟩
  let U (p : M) := (chartAt (Model n) p).source
  let E (p : M) : Submodule ℝ (compactForms n M) := supportedIn (U p)
  let L : compactForms n M →ₗ[ℝ] ℝ := integrate μ
  have hU (p : M) : IsOpen (U p) := (chartAt (Model n) p).open_source
  have hself (p : M) : p ∈ U p := mem_chart_source _ _
  have hcover (x : M) : ∃ p, x ∈ U p := ⟨x, hself x⟩
  have hnonempty (p : M) : (U p).Nonempty := ⟨p, hself p⟩
  have hex (p : M) : ∃ f, f ∈ E p ∧ L f = 1 := exists_unit_integral μ (hU p) (hnonempty p)
  choose u hu using hex
  have hoverlap (p q : M) (hpq : (U p ∩ U q).Nonempty) :
      ∃ f, f ∈ E p ∧ f ∈ E q ∧ L f = 1 := by
    obtain ⟨f, hf, hLf⟩ := exists_unit_integral (n := n) μ ((hU p).inter (hU q)) hpq
    exact ⟨f, hf.trans inter_subset_left, hf.trans inter_subset_right, hLf⟩
  obtain ⟨l, hl, hlocal⟩ := exists_local_sum A
  obtain ⟨d, hd, hlocald⟩ := exists_local_sum (B - A)
  have hz : L d.sum = 0 := by
    rw [hd, map_sub]
    exact sub_eq_zero.mpr hmass.symm
  let p₀ : M := Classical.choice inferInstance
  obtain ⟨z, hzs, hlocalz⟩ :=
    local_zero_of_integral_zero U E L u hU hnonempty hcover hu hoverlap p₀ d hlocald hz
  -- Start with identical pieces, then add the local zero-integral difference.
  let pairs : List (compactForms n M × compactForms n M) :=
    (0, 0) :: (l.map (fun f ↦ (f, f)) ++ z.map (fun f ↦ (0, f)))
  have hleft : (pairs.map Prod.fst).sum = A := by
    simp [pairs, List.map_map, Function.comp_def, hl]
  have hright : (pairs.map Prod.snd).sum = B := by
    simp [pairs, List.map_map, Function.comp_def, hl, hzs, hd]
  have hpairs (g : compactForms n M × compactForms n M) (hg : g ∈ pairs) :
      L g.1 = L g.2 ∧ ∃ p, g.1 ∈ E p ∧ g.2 ∈ E p := by
    rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, p₀, (E p₀).zero_mem, (E p₀).zero_mem⟩
    · rcases List.mem_append.mp hg with hg | hg
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        obtain ⟨p, hp⟩ := hlocal f hf
        exact ⟨rfl, p, hp, hp⟩
      · obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hzero, p, hp⟩ := hlocalz f hf
        exact ⟨(map_zero L).trans hzero.symm, p, (E p).zero_mem, hp⟩
  let a (i : Fin pairs.length) : TopForm n M := (pairs.get i).1.val
  let b (i : Fin pairs.length) : TopForm n M := (pairs.get i).2.val
  refine ⟨pairs.length, by simp [pairs], a, b, ?_, ?_, ?_⟩
  · let decode := (realizeAddHom ν).comp (compactForms n M).subtype.toAddMonoidHom
    change ∑ i : Fin pairs.length, decode (pairs.get i).1 = decode A
    rw [← map_sum, sum_list_entries, hleft]
  · let decode := (realizeAddHom ν).comp (compactForms n M).subtype.toAddMonoidHom
    change ∑ i : Fin pairs.length, decode (pairs.get i).2 = decode B
    rw [← map_sum, sum_list_entries, hright]
  · intro i
    obtain ⟨he, p, ha, hb⟩ := hpairs (pairs.get i) (List.getElem_mem i.isLt)
    simp only [support_realize]
    exact ⟨(pairs.get i).1.property, (pairs.get i).2.property, he,
      chartAt (Model n) p, IsManifold.chart_mem_maximalAtlas p, ha, hb⟩
