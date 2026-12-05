import OMAStatements.S_mo_511722
/- References:
Nate River, Does large additive structure imply rectifiability?, MathOverflow, 2026. https://mathoverflow.net/questions/511722
-/

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo511722

section Translations

variable {V : Type*} [NormedAddCommGroup V]

def shift (t : V) (A : Set V) : Set V := (fun x => t + x) '' A

theorem mem_shift {x t : V} {A : Set V} : x ∈ shift t A ↔ x - t ∈ A := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [add_comm t y] using hy
  · intro hx
    exact ⟨x - t, hx, by abel⟩

theorem shift_zero (A : Set V) : shift 0 A = A := by
  ext x
  simp [mem_shift]

theorem shift_add (t s : V) (A : Set V) : shift (t + s) A = shift t (shift s A) := by
  ext x
  simp only [mem_shift]
  rw [show x - (t + s) = x - t - s by abel]

theorem shift_mono (t : V) {A B : Set V} (h : A ⊆ B) : shift t A ⊆ shift t B :=
  image_mono h

theorem shift_inter (t : V) (A B : Set V) : shift t (A ∩ B) = shift t A ∩ shift t B := by
  ext x
  simp only [mem_shift, mem_inter_iff]

theorem shift_sdiff (t : V) (A B : Set V) : shift t (A \ B) = shift t A \ shift t B := by
  ext x
  simp only [mem_shift, Set.mem_sdiff]

theorem shift_symmDiff (t : V) (A B : Set V) :
    shift t (symmDiff A B) = symmDiff (shift t A) (shift t B) := by
  ext x
  simp only [Set.mem_symmDiff, mem_shift]

theorem shift_preimage (x : V) (A : Set V) : (fun y => x + y) ⁻¹' A = shift (-x) A := by
  ext y
  simp [mem_shift, add_comm]

theorem shift_meas [MeasurableSpace V] [BorelSpace V] (t : V) {A : Set V} (hA : MeasurableSet A) : MeasurableSet (shift t A) := by
  rw [← neg_neg t, ← shift_preimage]
  exact hA.preimage (continuous_const.add continuous_id).measurable

theorem shift_compact (t : V) {A : Set V} (hA : IsCompact A) : IsCompact (shift t A) :=
  hA.image (continuous_const.add continuous_id)

variable [MeasurableSpace V] [BorelSpace V]

theorem hmeasure_shift (d : ℝ) (t : V) (A : Set V) : μH[d] (shift t A) = μH[d] A :=
  (IsometryEquiv.addLeft t).hausdorffMeasure_image d A

theorem hmeasure_real_shift (d : ℝ) (t : V) (A : Set V) :
    (μH[d] : Measure V).real (shift t A) = (μH[d] : Measure V).real A :=
  congrArg ENNReal.toReal (hmeasure_shift d t A)

/-- The mass of the part of a set lost under translation. -/
noncomputable def deficit (d : ℝ) (A : Set V) (t : V) : ℝ := (μH[d] : Measure V).real (A \ shift t A)

theorem deficit_neg (d : ℝ) {A : Set V} (hA : MeasurableSet A) (hfin : μH[d] A ≠ ⊤) (t : V) :
    deficit d A (-t) = deficit d A t := by
  have heq : (μH[d] : Measure V).real (A ∩ shift (-t) A) =
      (μH[d] : Measure V).real (A ∩ shift t A) := by
    rw [← hmeasure_real_shift d t (A ∩ shift (-t) A), shift_inter,
      ← shift_add, add_neg_cancel, shift_zero, inter_comm]
  have h₁ := measureReal_inter_add_sdiff (μ := (μH[d] : Measure V)) (s := A)
    (shift_meas (-t) hA) hfin
  have h₂ := measureReal_inter_add_sdiff (μ := (μH[d] : Measure V)) (s := A) (shift_meas t hA) hfin
  dsimp [deficit]
  linarith

theorem deficit_add_le (d : ℝ) {A : Set V} (hfin : μH[d] A ≠ ⊤) (t s : V) :
    deficit d A (t + s) ≤ deficit d A t + deficit d A s := by
  have hsub : A \ shift (t + s) A ⊆ (A \ shift t A) ∪ shift t (A \ shift s A) := by
    intro x hx
    rw [shift_sdiff, ← shift_add]
    by_cases ht : x ∈ shift t A
    · exact Or.inr ⟨ht, hx.2⟩
    · exact Or.inl ⟨hx.1, ht⟩
  have h₁ := measure_ne_top_of_subset (sdiff_subset : A \ shift t A ⊆ A) hfin
  have h₂ : μH[d] (shift t (A \ shift s A)) ≠ ⊤ := by
    rw [hmeasure_shift]
    exact measure_ne_top_of_subset sdiff_subset hfin
  dsimp [deficit]
  exact (measureReal_mono hsub (measure_union_ne_top h₁ h₂)).trans
    ((measureReal_union_le _ _).trans (by rw [hmeasure_real_shift]))

theorem deficit_le_symmDiff (d : ℝ) {A : Set V} (hfin : μH[d] A ≠ ⊤) (t : V) :
    deficit d A t ≤ (μH[d] : Measure V).real (symmDiff A (shift t A)) := by
  refine measureReal_mono (by intro x hx; exact Set.mem_symmDiff.mpr (Or.inl hx)) ?_
  apply measure_ne_top_of_subset Set.symmDiff_subset_union
  apply measure_union_ne_top hfin
  rwa [hmeasure_shift]

theorem isClosed_deficit [SecondCountableTopology V] [ProperSpace V] (d : ℝ)
    {C : Set V} (hC : IsCompact C) (hfin : μH[d] C ≠ ⊤) {r : ℝ} (hr : 0 ≤ r) :
    IsClosed {t | deficit d C t ≤ r} := by
  let ν : Measure V := μH[d]
  have : IsFiniteMeasure (ν.restrict C) := ⟨by rwa [Measure.restrict_apply_univ, lt_top_iff_ne_top]⟩
  rw [← isOpen_compl_iff]
  apply isOpen_iff_mem_nhds.mpr
  intro t ht
  have hlt : r < deficit d C t := lt_of_not_ge ht
  have hA := hC.isClosed.measurableSet.diff (shift_meas t hC.isClosed.measurableSet)
  have hAr : (ν.restrict C) (C \ shift t C) = ν (C \ shift t C) := by
    rw [Measure.restrict_apply hA, inter_eq_left.mpr sdiff_subset]
  have hσ : ENNReal.ofReal r < (ν.restrict C) (C \ shift t C) := by
    rw [hAr, ← ENNReal.ofReal_toReal (measure_ne_top_of_subset (μ := ν) sdiff_subset hfin)]
    change ENNReal.ofReal r < ENNReal.ofReal (deficit d C t)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hlt
  obtain ⟨F, hFsub, hF, hFpos⟩ := hA.exists_lt_isCompact hσ
  have hFν : ENNReal.ofReal r < ν F := by
    rw [Measure.restrict_apply hF.isClosed.measurableSet,
      inter_eq_left.mpr (hFsub.trans sdiff_subset)] at hFpos
    exact hFpos
  have hfc : IsCompact ((fun p : V × V => p.1 - p.2) '' (F ×ˢ C)) :=
    (hF.prod hC).image (continuous_fst.sub continuous_snd)
  have htout : t ∉ (fun p : V × V => p.1 - p.2) '' (F ×ˢ C) := by
    rintro ⟨⟨x, y⟩, hxy, rfl⟩
    exact (hFsub hxy.1).2 (mem_shift.mpr (by simpa [sub_sub_cancel] using hxy.2))
  refine Filter.mem_of_superset (hfc.isClosed.isOpen_compl.mem_nhds htout) ?_
  intro t' ht'
  have hsub : F ⊆ C \ shift t' C := by
    intro x hx
    refine ⟨(hFsub hx).1, fun hxc => ?_⟩
    exact ht' ⟨(x, x - t'), ⟨hx, mem_shift.mp hxc⟩, by simp⟩
  have hp := hFν.trans_le (measure_mono hsub)
  have hf : ν (C \ shift t' C) ≠ ⊤ := measure_ne_top_of_subset sdiff_subset hfin
  have hp' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top hf).mpr hp
  rw [ENNReal.toReal_ofReal hr] at hp'
  exact not_le.mpr hp'

theorem volume_section_swap [SecondCountableTopology V] (μ ν : Measure V) [SFinite μ] [SFinite ν] {A : Set V}
    (hA : MeasurableSet A) :
    (∫⁻ x, ν (shift (-x) A) ∂μ) = ∫⁻ y, μ (shift (-y) A) ∂ν := by
  let f : V × V → V := fun p => p.1 + p.2
  have hf : Measurable f := measurable_add
  have heq := (Measure.prod_apply (μ := μ) (ν := ν) (hf hA)).symm.trans
    (Measure.prod_apply_symm (μ := μ) (ν := ν) (hf hA))
  rw [show (fun x => ν (shift (-x) A)) = fun x => ν (Prod.mk x ⁻¹' (f ⁻¹' A)) by
    funext x
    rw [← shift_preimage]
    rfl]
  convert heq using 1
  apply lintegral_congr
  intro y
  rw [← shift_preimage]
  congr 1
  ext x
  change y + x ∈ A ↔ x + y ∈ A
  rw [add_comm]

theorem bounded_overlap_subsets [SecondCountableTopology V] (d : ℝ) {A P : Set V} (hA : MeasurableSet A)
    (hAfin : μH[d] A ≠ ⊤) (hP : MeasurableSet P) (hPfin : μH[d] P ≠ ⊤)
    {s : ℝ≥0∞} (hs : ∀ t ∈ P, s ≤ μH[d] (A ∩ shift (-t) A)) :
    s * μH[d] P ≤ μH[d] A * μH[d] A := by
  let H : Measure V := μH[d]
  let μ := H.restrict P
  let ν := H.restrict A
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hPfin.lt_top⟩
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin.lt_top⟩
  have hconst (t : V) : ν (shift (-t) A) = H (A ∩ shift (-t) A) := by
    rw [Measure.restrict_apply (shift_meas _ hA), inter_comm]
  calc
    s * H P = ∫⁻ _ : V, s ∂μ := by
      rw [lintegral_const, Measure.restrict_apply_univ]
    _ ≤ ∫⁻ t, ν (shift (-t) A) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hP (μ := H)] with t ht
      rw [hconst]
      exact hs t ht
    _ = ∫⁻ x, μ (shift (-x) A) ∂ν := volume_section_swap μ ν hA
    _ ≤ ∫⁻ _ : V, H A ∂ν := by
      apply lintegral_mono
      intro x
      exact (Measure.le_iff.mp Measure.restrict_le_self (shift (-x) A)
        (shift_meas _ hA)).trans (hmeasure_shift d (-x) A).le
    _ = H A * H A := by rw [lintegral_const, Measure.restrict_apply_univ]

end Translations

end Mo511722

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo511722

section Approximation

variable {X : Type*} [MetricSpace X]
  [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]

theorem compact_small_diff {s : Set X} (hs : MeasurableSet s)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ K ⊆ s, IsCompact K ∧ μ.real (s \ K) < ε := by
  by_cases hsmall : μ.real s < ε
  · exact ⟨∅, empty_subset _, isCompact_empty, by simpa using hsmall⟩
  have hnonneg : 0 ≤ μ.real s - ε := by linarith
  have hlt : ENNReal.ofReal (μ.real s - ε) < μ s := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ s)]
    change ENNReal.ofReal (μ.real s - ε) < ENNReal.ofReal (μ.real s)
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
  obtain ⟨K, hKs, hK, hKμ⟩ := hs.exists_lt_isCompact hlt
  refine ⟨K, hKs, hK, ?_⟩
  have hKμ' := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top (measure_ne_top μ K)).mpr hKμ
  rw [ENNReal.toReal_ofReal hnonneg] at hKμ'
  rw [measureReal_sdiff hKs hK.isClosed.measurableSet]
  exact sub_lt_comm.mp hKμ'

/-- A countable family approximates Borel sets in symmetric difference for a finite measure. -/
theorem countable_measure_approximants [SecondCountableTopology X] [μ.OuterRegular] :
    ∃ B : ℕ → Set X, (∀ i, MeasurableSet (B i)) ∧
      ∀ s : Set X, MeasurableSet s → ∀ ε : ℝ, 0 < ε →
        ∃ i, μ.real (symmDiff s (B i)) < ε := by
  classical
  let basis := TopologicalSpace.countableBasis X
  have hb := TopologicalSpace.isBasis_countableBasis X
  have : Countable basis := TopologicalSpace.countable_countableBasis X
  let U : Finset basis → Set X := fun F => ⋃ i ∈ F, (i : Set X)
  have : Countable (Finset basis) := Finset.countable
  obtain ⟨B, hB⟩ := (countable_range U).exists_eq_range ⟨U ∅, ⟨∅, rfl⟩⟩
  have hU (F : Finset basis) : IsOpen (U F) :=
    isOpen_iUnion fun i => isOpen_iUnion fun _ => hb.isOpen i.property
  refine ⟨B, fun i => ?_, fun s hs ε hε => ?_⟩
  · obtain ⟨F, hF⟩ := (hB ▸ mem_range_self i : B i ∈ range U)
    exact hF ▸ (hU F).measurableSet
  obtain ⟨K, hKs, hK, hKμ⟩ := compact_small_diff μ hs (half_pos hε)
  have hsnonneg : 0 ≤ μ.real s := ENNReal.toReal_nonneg
  have hlt : μ s < ENNReal.ofReal (μ.real s + ε / 2) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top μ s)]
    change ENNReal.ofReal (μ.real s) < ENNReal.ofReal (μ.real s + ε / 2)
    apply (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
    linarith
  obtain ⟨O, hsO, hO, hOμ⟩ :=
    Measure.OuterRegular.outerRegular hs _ hlt
  have hOμ' := (ENNReal.toReal_lt_toReal (measure_ne_top μ O) ENNReal.ofReal_ne_top).mpr hOμ
  rw [ENNReal.toReal_ofReal (by linarith)] at hOμ'
  have hcover : K ⊆ ⋃ i : {i : basis // (i : Set X) ⊆ O}, (i.1 : Set X) := by
    intro x hx
    obtain ⟨b, hbB, hxb, hbO⟩ := hb.exists_subset_of_mem_open (hsO (hKs hx)) hO
    exact mem_iUnion.mpr ⟨⟨⟨b, hbB⟩, hbO⟩, hxb⟩
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover
    (fun i : {i : basis // (i : Set X) ⊆ O} => (i.1 : Set X))
    (fun i => hb.isOpen i.1.property) hcover
  let G := F.image Subtype.val
  have hKG : K ⊆ U G := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp (hF hx)
    exact mem_iUnion₂.mpr ⟨i.1, Finset.mem_image_of_mem _ hi, hxi⟩
  have hGO : U G ⊆ O := by
    intro x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
    exact j.property hxi
  obtain ⟨i, hi⟩ := (hB ▸ mem_range_self G : U G ∈ range B)
  refine ⟨i, ?_⟩
  rw [hi]
  have hsub : symmDiff s (U G) ⊆ (s \ K) ∪ (O \ s) := by
    change (s \ U G) ∪ (U G \ s) ⊆ _
    exact union_subset_union (sdiff_subset_sdiff_right hKG) (sdiff_subset_sdiff_left hGO)
  have hdiff : μ.real (O \ s) < ε / 2 := by
    rw [measureReal_sdiff hsO hs]
    change μ.real O < μ.real s + ε / 2 at hOμ'
    linarith
  exact (measureReal_mono hsub).trans_lt ((measureReal_union_le _ _).trans_lt (by linarith))

end Approximation

/-- On a positive compact subset, the restrictions of countably many closed sets are clopen. -/
theorem compact_with_closed_cells {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular] {C : Set X}
    (hC : IsCompact C) (hCpos : 0 < μ C)
    (T : ℕ → Set X) (hT : ∀ j, IsClosed (T j)) :
    ∃ B ⊆ C, IsCompact B ∧ 0 < μ B ∧ ∀ j, IsCompact (B \ T j) := by
  let loss : ℕ → ℝ≥0∞ := fun j => (μ C / 4) * (1 / 2) ^ j
  have hsum : ∑' j, loss j = μ C / 2 := by
    rw [show (∑' j, loss j) = (μ C / 4) * ∑' j : ℕ, ((1 / 2 : ℝ≥0∞) ^ j) by
      exact ENNReal.tsum_mul_left]
    rw [ENNReal.tsum_geometric]
    norm_num [div_eq_mul_inv, mul_assoc]
    congr 1
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv, mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one] <;>
      norm_num
  have hsumlt : (∑' j, loss j) < μ C := by
    rw [hsum, div_eq_mul_inv]
    calc
      μ C * (2 : ℝ≥0∞)⁻¹ < μ C * 1 :=
        ENNReal.mul_lt_mul_right hCpos.ne' (measure_ne_top μ C) (by norm_num)
      _ = μ C := mul_one _
  have hloss (j : ℕ) : loss j ≠ ∞ :=
    ne_top_of_le_ne_top (ne_top_of_lt hsumlt) (ENNReal.le_tsum j)
  have hpos (j : ℕ) : 0 < loss j := by
    change 0 < (μ C / 4) * ((1 : ℝ≥0∞) / 2) ^ j
    rw [div_eq_mul_inv]
    apply pos_iff_ne_zero.mpr
    apply mul_ne_zero
    · exact mul_ne_zero hCpos.ne' (by norm_num)
    · exact pow_ne_zero _ (by norm_num)
  have hh (j : ℕ) : ∃ Bj ⊆ C \ T j, IsCompact Bj ∧ μ ((C \ T j) \ Bj) ≤ loss j := by
    have hreal : 0 < (loss j).toReal := ENNReal.toReal_pos (hpos j).ne' (hloss j)
    obtain ⟨Bj, hBj, hBc, hBμ⟩ := compact_small_diff μ
      (hC.isClosed.measurableSet.diff (hT j).measurableSet) hreal
    refine ⟨Bj, hBj, hBc, ?_⟩
    exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (hloss j)).mp hBμ.le
  choose B hBsub hBc hBμ using hh
  let F (j : ℕ) : Set X := (C ∩ T j) ∪ B j
  have hFc (j : ℕ) : IsCompact (F j) := (hC.inter_right (hT j)).union (hBc j)
  let K := C ∩ ⋂ j, F j
  have hK : IsCompact K := hC.inter_right (isClosed_iInter fun j => (hFc j).isClosed)
  have hremoved : C \ K = ⋃ j, (C \ T j) \ B j := by
    classical
    ext x
    by_cases hx : x ∈ C <;> simp [K, F, hx]
  have hmeasure : μ (C \ K) < μ C := by
    rw [hremoved]
    exact ((measure_iUnion_le _).trans (ENNReal.tsum_le_tsum hBμ)).trans_lt hsumlt
  have hKpos : 0 < μ K := by
    have heq := measure_inter_add_sdiff C hK.isClosed.measurableSet (μ := μ)
    have hCK : C ∩ K = K := inter_eq_right.mpr inter_subset_left
    rw [hCK] at heq
    by_contra! h
    rw [nonpos_iff_eq_zero.mp h, zero_add] at heq
    exact (ne_of_lt hmeasure) heq
  refine ⟨K, inter_subset_left, hK, hKpos, fun j => ?_⟩
  have hEq : K \ T j = K ∩ B j := by
    ext x
    constructor
    · intro hx
      have hmem : x ∈ F j := mem_iInter.mp hx.1.2 j
      exact ⟨hx.1, hmem.resolve_left fun h => hx.2 h.2⟩
    · exact fun hx => ⟨hx.1, (hBsub j hx.2).2⟩
  rw [hEq]
  exact hK.inter_right (hBc j).isClosed

end Mo511722

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo511722

section Support

variable {V : Type*} [MeasurableSpace V]

/-- A uniform bound on the mass of finite unions gives one finite-measure support up to null sets. -/
theorem finite_common_support {I : Type*} (H : Measure V) (A : I → Set V)
    (hA : ∀ i, MeasurableSet (A i)) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (hbound : ∀ F : Finset I, H (⋃ i ∈ F, A i) ≤ c) :
    ∃ U : Set V, MeasurableSet U ∧ H U ≠ ⊤ ∧ ∀ i, H (A i \ U) = 0 := by
  classical
  let B (F : Finset I) : Set V := ⋃ i ∈ F, A i
  let M := ⨆ F : Finset I, H (B F)
  have hM : M ≠ ⊤ := ne_top_of_le_ne_top hc (iSup_le hbound)
  have hselect (n : ℕ) : ∃ F : Finset I,
      M.toReal - 1 / ((n : ℝ) + 1) < H.real (B F) := by
    by_cases hn : M.toReal - 1 / ((n : ℝ) + 1) < 0
    · exact ⟨∅, hn.trans_le ENNReal.toReal_nonneg⟩
    have hp : 0 < (1 : ℝ) / ((n : ℝ) + 1) := by positivity
    have hL : ENNReal.ofReal (M.toReal - 1 / ((n : ℝ) + 1)) < M := by
      conv_rhs => rw [← ENNReal.ofReal_toReal hM]
      exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    obtain ⟨F, hF⟩ := lt_iSup_iff.mp hL
    have hr := (ENNReal.toReal_lt_toReal ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hc (hbound F))).mpr hF
    rw [ENNReal.toReal_ofReal (le_of_not_gt hn)] at hr
    exact ⟨F, hr⟩
  choose F hF using hselect
  let G (n : ℕ) := (Finset.range (n + 1)).biUnion F
  let U := ⋃ n, B (G n)
  have hG : Monotone G := by
    intro m n hmn i hi
    obtain ⟨j, hj, hji⟩ := Finset.mem_biUnion.mp hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr
      ((Finset.mem_range.mp hj).trans_le (Nat.succ_le_succ hmn)), hji⟩
  have hB : Monotone B := by
    intro F₁ F₂ h₁₂ x hx
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨i, h₁₂ hi, hxi⟩
  have hU : H U ≤ M := le_of_tendsto' (tendsto_measure_iUnion_atTop (hB.comp hG))
    (fun n => le_iSup (fun F => H (B F)) (G n))
  have hfin : H U ≠ ⊤ := ne_top_of_le_ne_top hM hU
  have hUeq : H U = M := by
    refine le_antisymm hU ?_
    apply (ENNReal.toReal_le_toReal hM hfin).mp
    by_contra! hcontra
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hcontra)
    have hfsub : F n ⊆ G n := Finset.subset_biUnion_of_mem F (Finset.mem_range.mpr (Nat.lt_succ_self n))
    have hle := measureReal_mono ((hB hfsub).trans (subset_iUnion (fun n => B (G n)) n)) hfin
    have hlt := hF n
    change _ ≤ (H U).toReal at hle
    linarith
  have hUm : MeasurableSet U := MeasurableSet.iUnion fun n =>
    (G n).finite_toSet.measurableSet_biUnion fun i _ => hA i
  refine ⟨U, hUm, hfin, fun i => ?_⟩
  have hinc : Monotone (fun n => B (insert i (G n))) := by
    intro m n hmn
    apply hB
    exact Finset.insert_subset_insert i (hG hmn)
  have hset : (⋃ n, B (insert i (G n))) = A i ∪ U := by
    ext x
    simp only [B, U, mem_iUnion, Finset.mem_insert, mem_union]
    constructor
    · rintro ⟨n, j, rfl | hj, hx⟩
      · exact Or.inl hx
      · exact Or.inr ⟨n, j, hj, hx⟩
    · rintro (hx | ⟨n, j, hj, hx⟩)
      · exact ⟨0, i, Or.inl rfl, hx⟩
      · exact ⟨n, j, Or.inr hj, hx⟩
  have hall : H (A i ∪ U) ≤ M := by
    rw [← hset]
    exact le_of_tendsto' (tendsto_measure_iUnion_atTop hinc)
      (fun n => le_iSup (fun F => H (B F)) (insert i (G n)))
  have hs : (A i ∪ U) \ U = A i \ U := by ext x; simp
  rw [← hs, measure_sdiff (subset_union_right : U ⊆ A i ∪ U) hUm.nullMeasurableSet hfin, hUeq, tsub_eq_zero_of_le hall]

end Support

end Mo511722

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo511722

section Uniform

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [ProperSpace V]

theorem real_symmDiff_triangle {V : Type*} [MeasurableSpace V] {μ : Measure V} [IsFiniteMeasure μ] (A B C : Set V) :
    μ.real (symmDiff A C) ≤ μ.real (symmDiff A B) + μ.real (symmDiff B C) :=
  (measureReal_mono (symmDiff_triangle A B C)).trans (measureReal_union_le _ _)

/-- A compact subfamily on which nearby translates have uniformly small deficit. -/
theorem compact_uniform_deficit (d : ℝ) {C U : Set V} (hC : IsCompact C) (hCpos : 0 < μH[d] C)
    (hCfin : μH[d] C ≠ ⊤) (hU : MeasurableSet U) (hUfin : μH[d] U ≠ ⊤)
    (hsupport : ∀ t ∈ C, μH[d] (shift t C \ U) = 0) :
    ∃ B ⊆ C, IsCompact B ∧ 0 < μH[d] B ∧
      ∀ ε : ℝ, 0 < ε → ∃ δ > (0 : ℝ), ∀ x ∈ B, ∀ y ∈ B,
        ‖x - y‖ < δ → deficit d C (x - y) < ε := by
  classical
  let H : Measure V := μH[d]
  let ν := H.restrict U
  let μ := H.restrict C
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hUfin.lt_top⟩
  have : IsFiniteMeasure μ := ⟨by rw [Measure.restrict_apply_univ]; exact hCfin.lt_top⟩
  have hμ (s : Set V) (hs : MeasurableSet s) (hsub : s ⊆ C) : μ s = H s := by
    rw [Measure.restrict_apply hs, inter_eq_left.mpr hsub]
  have hshiftMeas (t : V) : MeasurableSet (shift t C) := shift_meas t hC.isClosed.measurableSet
  have hdist (x : V) (hx : x ∈ C) (y : V) (hy : y ∈ C) :
      deficit d C (x - y) ≤ ν.real (symmDiff (shift y C) (shift x C)) := by
    let S := symmDiff (shift y C) (shift x C)
    have hS : MeasurableSet S := (hshiftMeas y).symmDiff (hshiftMeas x)
    have hnull : H (S \ U) = 0 := by
      apply measure_mono_null (t := (shift y C \ U) ∪ (shift x C \ U)) ?_
        (measure_union_null (hsupport y hy) (hsupport x hx))
      exact fun t ht => (Set.symmDiff_subset_union ht.1).imp
        (fun l => ⟨l, ht.2⟩) (fun r => ⟨r, ht.2⟩)
    have hν : ν S = H S := by
      rw [Measure.restrict_apply hS]
      simpa only [hnull, add_zero] using (measure_inter_add_sdiff S hU (μ := H))
    have heq : deficit d C (x - y) = H.real (shift y C \ shift x C) := by
      rw [deficit, ← hmeasure_real_shift d y (C \ shift (x - y) C), shift_sdiff,
        ← shift_add, show y + (x - y) = x by abel]
    rw [heq]
    change H.real (shift y C \ shift x C) ≤ (ν S).toReal
    rw [hν]
    refine measureReal_mono (μ := H)
      (fun t ht => Set.mem_symmDiff.mpr (Or.inl ht)) ?_
    refine measure_ne_top_of_subset Set.symmDiff_subset_union
      (measure_union_ne_top ?_ ?_) <;> rwa [hmeasure_shift]
  obtain ⟨P, hPm, hP⟩ := countable_measure_approximants ν
  let q (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
  have hq (n : ℕ) : 0 < q n := by dsimp [q]; positivity
  let Good (n j : ℕ) (t : V) := t ∈ C ∧ ν.real (symmDiff (shift t C) (P j)) < q n / 2
  let center (n j : ℕ) : V := if h : ∃ t, Good n j t then Classical.choose h else 0
  have hcenter (n j : ℕ) (h : ∃ t, Good n j t) : Good n j (center n j) := by
    simpa [center, dif_pos h] using Classical.choose_spec h
  let T (i : ℕ) : Set V := {t | deficit d C (t - center i.unpair.1 i.unpair.2) ≤ q i.unpair.1}
  have hT (i : ℕ) : IsClosed (T i) :=
    (isClosed_deficit d hC hCfin (hq _).le).preimage (continuous_id.sub continuous_const)
  have hcover (n : ℕ) (t : V) (ht : t ∈ C) : ∃ j, t ∈ T (Nat.pair n j) := by
    obtain ⟨j, hj⟩ := hP (shift t C) (hshiftMeas t) _ (half_pos (hq n))
    have hc := hcenter n j ⟨t, ht, hj⟩
    refine ⟨j, ?_⟩
    change deficit d C (t - center (Nat.pair n j).unpair.1 (Nat.pair n j).unpair.2) ≤ _
    rw [Nat.unpair_pair]
    have htri := real_symmDiff_triangle (μ := ν) (shift (center n j) C) (P j) (shift t C)
    rw [symmDiff_comm (P j)] at htri
    have hle := (hdist t ht (center n j) hc.1).trans htri
    exact hle.trans (by linarith [hc.2])
  obtain ⟨B, hBC, hB, hBpos, hBcells⟩ :=
    compact_with_closed_cells μ hC (by simpa [hμ C hC.isClosed.measurableSet Subset.rfl] using hCpos)
      T hT
  refine ⟨B, hBC, hB, ?_, ?_⟩
  · rwa [hμ B hB.isClosed.measurableSet hBC] at hBpos
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
  by_contra! hbad
  choose x hx y hy hxy hdistbad using fun j => hbad (q j) (hq j)
  have hnorm0 : Tendsto (fun j => ‖x j - y j‖) atTop (𝓝 0) :=
    squeeze_zero' (Eventually.of_forall fun j => norm_nonneg _)
      (Eventually.of_forall fun j => (hxy j).le) tendsto_one_div_add_atTop_nhds_zero_nat
  obtain ⟨⟨a, b⟩, hab, φ, hφ, hlim⟩ := (hB.prod hB).tendsto_subseq
    (x := fun j => (x j, y j)) (fun j => ⟨hx j, hy j⟩)
  have hax : Tendsto (fun j => x (φ j)) atTop (𝓝 a) := continuous_fst.continuousAt.tendsto.comp hlim
  have hby : Tendsto (fun j => y (φ j)) atTop (𝓝 b) := continuous_snd.continuousAt.tendsto.comp hlim
  have hab0 : a = b := by
    have hz := (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm0).comp hφ.tendsto_atTop
    exact sub_eq_zero.mp (tendsto_nhds_unique (hax.sub hby) hz)
  subst b
  obtain ⟨j, hj⟩ := hcover n a (hBC hab.1)
  have hanot : a ∉ B \ T (Nat.pair n j) := fun ha => ha.2 hj
  have hopen := (hBcells (Nat.pair n j)).isClosed.isOpen_compl
  have hxt : ∀ᶠ i in atTop, x (φ i) ∈ T (Nat.pair n j) :=
    (hax.eventually (hopen.mem_nhds hanot)).mono fun i hi =>
      not_not.mp fun h => hi ⟨hx (φ i), h⟩
  have hyt : ∀ᶠ i in atTop, y (φ i) ∈ T (Nat.pair n j) :=
    (hby.eventually (hopen.mem_nhds hanot)).mono fun i hi =>
      not_not.mp fun h => hi ⟨hy (φ i), h⟩
  obtain ⟨i, hxi, hyi⟩ := (hxt.and hyt).exists
  have hl (t : V) (ht : t ∈ T (Nat.pair n j)) : deficit d C (t - center n j) ≤ q n := by
    simpa [T, Nat.unpair_pair] using ht
  have ha := hl _ hxi
  have hb := hl _ hyi
  have hδ := deficit_add_le d hCfin (x (φ i) - center n j) (-(y (φ i) - center n j))
  rw [show x (φ i) - center n j + -(y (φ i) - center n j) = x (φ i) - y (φ i) by abel,
    deficit_neg d hC.isClosed.measurableSet hCfin] at hδ
  have hbad' := hdistbad (φ i)
  change q n < ε / 2 at hn
  linarith

end Uniform

end Mo511722

open Set Filter
open scoped Topology BigOperators

namespace Mo511722

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A closed symmetric set stable under small sums agrees locally with a vector subspace. -/
theorem local_subspace {K : Set V} (hK : IsClosed K) (h0 : (0 : V) ∈ K)
    (hneg : ∀ x ∈ K, -x ∈ K) {r : ℝ} (hr : 0 < r)
    (hadd : ∀ x ∈ K, ∀ y ∈ K, ‖x‖ < r → ‖y‖ < r → x + y ∈ K) :
    ∃ (W : Submodule ℝ V) (δ : ℝ), 0 < δ ∧ ∀ x : V, ‖x‖ < δ → (x ∈ K ↔ x ∈ W) := by
  classical
  let W : Submodule ℝ V :=
    { carrier := {x | ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, |a| < ε → a • x ∈ K}
      zero_mem' := ⟨1, one_pos, by simp [h0]⟩
      add_mem' := by
        rintro x y ⟨εx, hx, hxK⟩ ⟨εy, hy, hyK⟩
        refine ⟨min (min εx εy) (r / (1 + ‖x‖ + ‖y‖)), lt_min (lt_min hx hy)
          (div_pos hr (by positivity)), ?_⟩
        intro a ha
        have hax := (lt_min_iff.mp (lt_min_iff.mp ha).1).1
        have hay := (lt_min_iff.mp (lt_min_iff.mp ha).1).2
        have har := (lt_div_iff₀ (by positivity : 0 < 1 + ‖x‖ + ‖y‖)).mp (lt_min_iff.mp ha).2
        have hnx : ‖a • x‖ < r := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [mul_nonneg (abs_nonneg a) (norm_nonneg y), abs_nonneg a]
        have hny : ‖a • y‖ < r := by
          rw [norm_smul, Real.norm_eq_abs]
          nlinarith [mul_nonneg (abs_nonneg a) (norm_nonneg x), abs_nonneg a]
        exact smul_add a x y ▸ hadd _ (hxK a hax) _ (hyK a hay) hnx hny
      smul_mem' := by
        rintro a x ⟨ε, hε, hx⟩
        refine ⟨ε / (1 + |a|), div_pos hε (by positivity), ?_⟩
        intro b hb
        rw [smul_smul]
        apply hx
        rw [abs_mul]
        have := (lt_div_iff₀ (by positivity : 0 < 1 + |a|)).mp hb
        nlinarith [abs_nonneg b] }
  let b := Module.finBasis ℝ W
  let e := b.equivFun.toContinuousLinearEquiv
  have hb (i) : ∃ ε : ℝ, 0 < ε ∧ ∀ a : ℝ, |a| < ε → a • (b i : V) ∈ K := (b i).property
  choose ε hε hbK using hb
  have he (x : W) (i) : e x i = b.repr x i := rfl
  have hpartial : ∀ s : Finset (Fin (Module.finrank ℝ W)),
      Continuous (fun x : W => ∑ i ∈ s, e x i • (b i : V)) := by
    intro s
    fun_prop
  have ha (i : Fin (Module.finrank ℝ W)) :
      ∀ᶠ x : W in 𝓝 0, |e x i| < ε i := by
    have hcont : Continuous (fun x : W => |e x i|) := by fun_prop
    apply hcont.continuousAt.eventually_lt continuousAt_const
    simpa [e] using hε i
  have hp (s : Finset (Fin (Module.finrank ℝ W))) :
      ∀ᶠ x : W in 𝓝 0, ‖∑ i ∈ s, e x i • (b i : V)‖ < r := by
    apply (hpartial s).norm.continuousAt.eventually_lt continuousAt_const
    simpa [e] using hr
  have hWK : ∀ᶠ x : W in 𝓝 0, (x : V) ∈ K := by
    filter_upwards [eventually_all.mpr ha, eventually_all.mpr hp] with x hax hpx
    have hs (s : Finset (Fin (Module.finrank ℝ W))) :
        (∑ i ∈ s, e x i • (b i : V)) ∈ K := by
      induction s using Finset.induction_on with
      | empty => simpa using h0
      | @insert i s hi ih =>
        rw [Finset.sum_insert hi]
        apply hadd _ (hbK i _ (hax i)) _ ih _ (hpx s)
        simpa using hpx ({i} : Finset _)
    have hsum : (∑ i, e x i • (b i : V)) = (x : V) := by
      simpa only [he, Submodule.coe_sum, Submodule.coe_smul] using
        congrArg (fun y : W => (y : V)) (b.sum_repr x)
    rw [← hsum]
    exact hs Finset.univ
  obtain ⟨δ, hδ, hδK⟩ := Metric.eventually_nhds_iff_ball.mp hWK
  have hsmallW {x : V} (hx : x ∈ W) (hxδ : ‖x‖ < δ) : x ∈ K := by
    apply hδK ⟨x, hx⟩
    simpa [Metric.mem_ball, dist_zero_right] using hxδ
  have hsmallK : ∃ η : ℝ, 0 < η ∧ ∀ x ∈ K, ‖x‖ < η → x ∈ W := by
    by_contra! hfail
    let R : ℕ → ℝ := fun j => 1 / ((j : ℝ) + 1)
    have hR (j : ℕ) : 0 < R j := by dsimp [R]; positivity
    choose x hxK hxR hxW using fun j => hfail (R j) (hR j)
    have hx0 : Tendsto x atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr
      (squeeze_zero' (Eventually.of_forall fun j => norm_nonneg (x j))
        (Eventually.of_forall fun j => (hxR j).le) tendsto_one_div_add_atTop_nhds_zero_nat)
    let p := W.starProjection
    let w : ℕ → V := fun j => x j - p (x j)
    have hp0 : Tendsto (fun j => p (x j)) atTop (𝓝 0) := by
      simpa only [map_zero, Function.comp_def] using (p.continuous.tendsto (0 : V)).comp hx0
    have hw0 : Tendsto w atTop (𝓝 0) := by
      simpa only [sub_zero] using hx0.sub hp0
    have hwOrth (j : ℕ) : w j ∈ Wᗮ := W.sub_starProjection_mem_orthogonal (x j)
    have hwne (j : ℕ) : w j ≠ 0 := by
      intro hw
      exact hxW j ((sub_eq_zero.mp hw).symm ▸ W.starProjection_apply_mem (x j))
    have hwpos (j : ℕ) : 0 < ‖w j‖ := norm_pos_iff.mpr (hwne j)
    have hwK : ∀ᶠ j in atTop, w j ∈ K := by
      have hpx := tendsto_zero_iff_norm_tendsto_zero.mp hp0
      have hxx := tendsto_zero_iff_norm_tendsto_zero.mp hx0
      filter_upwards [hpx.eventually_lt_const hδ, hpx.eventually_lt_const hr,
        hxx.eventually_lt_const hr] with j hjδ hjr hxjr
      simpa only [w, sub_eq_add_neg, norm_neg] using
        hadd (x j) (hxK j) (-(p (x j)))
          (hneg _ (hsmallW (W.starProjection_apply_mem _) hjδ)) hxjr (by simpa using hjr)
    let u : ℕ → V := fun j => ‖w j‖⁻¹ • w j
    have huNorm (j : ℕ) : ‖u j‖ = 1 := by
      change ‖‖w j‖⁻¹ • w j‖ = 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hwpos j)),
        inv_mul_cancel₀ (hwpos j).ne']
    obtain ⟨v, hv, φ, hφ, huφ⟩ := (isCompact_sphere (0 : V) 1).tendsto_subseq
      (fun j => by simpa [Metric.mem_sphere, dist_zero_right] using huNorm j)
    have hvOrth : v ∈ Wᗮ := by
      have hclosed : IsClosed ((Wᗮ : Submodule ℝ V) : Set V) := Submodule.isClosed_orthogonal W
      apply hclosed.mem_of_tendsto huφ
      exact Eventually.of_forall fun j => (Wᗮ).smul_mem _ (hwOrth (φ j))
    have hvK (a : ℝ) (ha : 0 ≤ a) (har : a < r) : a • v ∈ K := by
      let l : ℕ → ℝ := fun j => ‖w (φ j)‖
      let m : ℕ → ℕ := fun j => ⌊a / l j⌋₊
      have hl (j : ℕ) : 0 < l j := hwpos (φ j)
      have hl0 : Tendsto l atTop (𝓝 0) :=
        (tendsto_zero_iff_norm_tendsto_zero.mp hw0).comp hφ.tendsto_atTop
      have hmle (j : ℕ) : (m j : ℝ) * l j ≤ a :=
        (le_div_iff₀ (hl j)).mp (Nat.floor_le (div_nonneg ha (hl j).le))
      have hmlt (j : ℕ) : a < ((m j : ℝ) + 1) * l j :=
        (div_lt_iff₀ (hl j)).mp (Nat.lt_floor_add_one _)
      have hm_lim : Tendsto (fun j => (m j : ℝ) * l j) atTop (𝓝 a) := by
        apply tendsto_iff_dist_tendsto_zero.mpr
        refine squeeze_zero' (Eventually.of_forall fun j => dist_nonneg) ?_ hl0
        exact Eventually.of_forall fun j => by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hmle j))]
          linarith [hmlt j]
      have hmul : ∀ᶠ j in atTop, (m j : ℝ) • w (φ j) ∈ K := by
        filter_upwards [hφ.tendsto_atTop.eventually hwK, hl0.eventually_lt_const hr] with j hjK hjr
        have hwise (i : ℕ) (hi : i ≤ m j) : (i : ℝ) • w (φ j) ∈ K := by
          induction i with
          | zero => simpa using h0
          | succ i ih =>
            rw [Nat.cast_succ, add_smul, one_smul]
            refine hadd _ (ih (by omega)) _ hjK ?_ hjr
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _)]
            exact ((mul_le_mul_of_nonneg_right (by exact_mod_cast (show i ≤ m j by omega))
              (hl j).le).trans (hmle j)).trans_lt har
        exact hwise _ le_rfl
      apply hK.mem_of_tendsto (hm_lim.smul huφ)
      filter_upwards [hmul] with j hj
      change (((m j : ℝ) * l j) • u (φ j)) ∈ K
      have hlj : ‖w (φ j)‖ = l j := rfl
      simpa only [u, smul_smul, mul_assoc, hlj, mul_inv_cancel₀ (hl j).ne', mul_one] using hj
    have hvW : v ∈ W := by
      refine ⟨r, hr, fun a ha => ?_⟩
      by_cases hn : 0 ≤ a
      · exact hvK a hn (by simpa [abs_of_nonneg hn] using ha)
      · have h := hvK (-a) (by linarith) (by simpa [abs_of_neg (lt_of_not_ge hn)] using ha)
        simpa using hneg _ h
    have hvbot : v ∈ (⊥ : Submodule ℝ V) := by
      rw [← W.inf_orthogonal_eq_bot]
      exact ⟨hvW, hvOrth⟩
    have hvzero : v = 0 := hvbot
    simp [hvzero] at hv
  obtain ⟨η, hη, hηW⟩ := hsmallK
  exact ⟨W, min δ η, lt_min hδ hη, fun x hx =>
    ⟨fun hxK => hηW x hxK (lt_min_iff.mp hx).2,
      fun hxW => hsmallW hxW (lt_min_iff.mp hx).1⟩⟩

end Mo511722

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo511722

section Initial

variable {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
  [SecondCountableTopology V] [ProperSpace V]

theorem measurable_symmDiff_section {V : Type*} [MeasurableSpace V] (ν : Measure V) [SFinite ν] {S : Set (V × V)}
    (hS : MeasurableSet S) {B : Set V} (hB : MeasurableSet B) :
    Measurable (fun t => ν (symmDiff (Prod.mk t ⁻¹' S) B)) := by
  convert measurable_measure_prodMk_left (ν := ν) (hS.symmDiff (hB.preimage measurable_snd)) using 1
  funext t
  congr 1

theorem hmeasure_symmDiff_ne_top {V : Type*} [MeasurableSpace V] {H : Measure V} {A B : Set V} (hA : H A ≠ ⊤) (hB : H B ≠ ⊤) :
    H (symmDiff A B) ≠ ⊤ :=
  measure_ne_top_of_subset Set.symmDiff_subset_union (measure_union_ne_top hA hB)

/-- Positive return gives a translated positive compact piece whose shifts nearly preserve a set. -/
theorem initial_near_translations (d : ℝ) {E : Set V} (hE : MeasurableSet E)
    (hpos : 0 < μH[d] E) (hfin : μH[d] E ≠ ⊤)
    (hret :
      let H : Measure V := μH[d]
      let μ : Measure V := (H E)⁻¹ • H.restrict E
      0 < ((μ.prod μ).map (fun p : V × V => p.1 + p.2)) E) :
    ∃ (t₀ : V) (A C : Set V), MeasurableSet A ∧ μH[d] A ≠ ⊤ ∧
      0 < (μH[d] : Measure V).real A ∧ IsCompact C ∧ C ⊆ shift (-t₀) E ∧ 0 < μH[d] C ∧
      ∀ t ∈ C, deficit d A t < (μH[d] : Measure V).real A / 4 := by
  classical
  let H : Measure V := μH[d]
  let ν := H.restrict E
  let μ : Measure V := (H E)⁻¹ • ν
  have hμ (s : Set V) : μ s = (H E)⁻¹ * ν s := rfl
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hfin.lt_top⟩
  have : IsFiniteMeasure μ := ⟨by
    rw [hμ, Measure.restrict_apply_univ, ENNReal.inv_mul_cancel hpos.ne' hfin]
    exact ENNReal.one_lt_top⟩
  have hν (S : Set V) (hS : MeasurableSet S) (hSE : S ⊆ E) : ν S = H S := by
    rw [Measure.restrict_apply hS, inter_eq_left.mpr hSE]
  have hνr (S : Set V) (hS : MeasurableSet S) (hSE : S ⊆ E) : ν.real S = H.real S :=
    congrArg ENNReal.toReal (hν S hS hSE)
  let L (t : V) := E ∩ shift (-t) E
  let R (t : V) := E ∩ shift t E
  have hL (t : V) : MeasurableSet (L t) := hE.inter (shift_meas _ hE)
  have hR (t : V) : MeasurableSet (R t) := hE.inter (shift_meas _ hE)
  have hLR (t : V) : shift t (L t) = R t := by
    change shift t (E ∩ shift (-t) E) = E ∩ shift t E
    rw [shift_inter, ← shift_add, add_neg_cancel, shift_zero, inter_comm]
  let addPair : V × V → V := fun p => p.1 + p.2
  have ha : Measurable addPair := measurable_add
  let S₁ := Prod.snd ⁻¹' E ∩ addPair ⁻¹' E
  let S₂ := Prod.snd ⁻¹' E ∩ (fun p : V × V => p.2 - p.1) ⁻¹' E
  have hS₁ : MeasurableSet S₁ := (hE.preimage measurable_snd).inter (ha hE)
  have hS₂ : MeasurableSet S₂ := (hE.preimage measurable_snd).inter
    (hE.preimage (continuous_snd.sub continuous_fst).measurable)
  have hsec₁ (t : V) : Prod.mk t ⁻¹' S₁ = L t := by
    ext x
    simp [S₁, L, mem_shift, addPair, add_comm]
  have hsec₂ (t : V) : Prod.mk t ⁻¹' S₂ = R t := by
    ext x
    simp [S₂, R, mem_shift]
  have hLfun : Measurable (fun t => H.real (L t)) := by
    simp_rw [← hνr (L _) (hL _) inter_subset_left, measureReal_def, ← hsec₁]
    exact measurable_measure_prodMk_left hS₁ |>.ennreal_toReal
  have hret' : 0 < ∫⁻ t, μ (shift (-t) E) ∂μ := by
    change 0 < (μ.prod μ).map addPair E at hret
    rw [Measure.map_apply ha hE, Measure.prod_apply (ha hE)] at hret
    simp_rw [← shift_preimage]
    exact hret
  have hμν : μ ≪ ν := fun s hs => by rw [hμ, hs, mul_zero]
  have hνH : ν ≪ H := Measure.absolutelyContinuous_of_le Measure.restrict_le_self
  have hDpos : 0 < H {t : V | t ∈ E ∧ 0 < H.real (L t)} := by
    by_contra! hD
    have hz : H {t : V | t ∈ E ∧ 0 < H.real (L t)} = 0 := nonpos_iff_eq_zero.mp hD
    have hae := measure_eq_zero_iff_ae_notMem.mp (hμν (hνH hz))
    have haeE := hμν.ae_le (ae_restrict_mem hE (μ := H))
    have hνzero : (fun t => μ (shift (-t) E)) =ᵐ[μ] (0 : V → ℝ≥0∞) := by
      filter_upwards [hae, haeE] with t ht htE
      have hle : H.real (L t) ≤ 0 := le_of_not_gt fun hp => ht ⟨htE, hp⟩
      have hL0 : H (L t) = 0 := by
        have hfinLt : H (L t) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hfin
        exact (ENNReal.toReal_eq_zero_iff _).mp (le_antisymm hle ENNReal.toReal_nonneg) |>.resolve_right hfinLt
      rw [hμ, Measure.restrict_apply (shift_meas _ hE), inter_comm]
      change (H E)⁻¹ * H (L t) = 0
      rw [hL0, mul_zero]
    rw [lintegral_congr_ae hνzero] at hret'
    have hz : (∫⁻ _ : V, (0 : ℝ≥0∞) ∂μ) = 0 := lintegral_zero
    exact (lt_irrefl 0) (hz ▸ hret')
  let q (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hq (j : ℕ) : 0 < q j := by dsimp [q]; positivity
  let D (j : ℕ) := {t : V | t ∈ E ∧ q j < H.real (L t)}
  have hD (j : ℕ) : MeasurableSet (D j) := hE.inter (measurableSet_lt measurable_const hLfun)
  have hU : (⋃ j, D j) = {t : V | t ∈ E ∧ 0 < H.real (L t)} := by
    ext t
    simp only [D, mem_iUnion, mem_ofPred_eq]
    exact ⟨fun ⟨j, ht, hj⟩ => ⟨ht, (hq j).trans hj⟩, fun ⟨ht, h⟩ =>
      let ⟨j, hj⟩ := exists_nat_one_div_lt h
      ⟨j, ht, hj⟩⟩
  have hsome : ∃ j, 0 < H (D j) := by
    by_contra! hz
    have hu0 := measure_iUnion_null (fun j => nonpos_iff_eq_zero.mp (hz j))
    rw [hU] at hu0
    exact hDpos.ne' hu0
  obtain ⟨j, hj⟩ := hsome
  let ε := q j / 64
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨P, hPm, hP⟩ := countable_measure_approximants ν
  let X (p : ℕ × ℕ) := D j ∩
    {t : V | ν.real (symmDiff (L t) (P p.1)) < ε ∧ ν.real (symmDiff (R t) (P p.2)) < ε}
  have hXm (p : ℕ × ℕ) : MeasurableSet (X p) := by
    have h₁ : Measurable (fun t => ν.real (symmDiff (L t) (P p.1))) := by
      simp_rw [measureReal_def, ← hsec₁]
      exact (measurable_symmDiff_section ν hS₁ (hPm _)).ennreal_toReal
    have h₂ : Measurable (fun t => ν.real (symmDiff (R t) (P p.2))) := by
      simp_rw [measureReal_def, ← hsec₂]
      exact (measurable_symmDiff_section ν hS₂ (hPm _)).ennreal_toReal
    exact (hD j).inter ((measurableSet_lt h₁ measurable_const).inter (measurableSet_lt h₂ measurable_const))
  have hDX : D j ⊆ ⋃ p, X p := by
    intro t ht
    obtain ⟨a, ha⟩ := hP (L t) (hL t) ε hε
    obtain ⟨b, hb⟩ := hP (R t) (hR t) ε hε
    exact mem_iUnion.mpr ⟨(a,b), ht, ha, hb⟩
  have hsomeX : ∃ p, 0 < H (X p) := by
    by_contra! hz
    exact hj.ne' (measure_mono_null hDX (measure_iUnion_null
      (fun p => nonpos_iff_eq_zero.mp (hz p))))
  obtain ⟨p, hp⟩ := hsomeX
  obtain ⟨t₀, ht₀⟩ : (X p).Nonempty := nonempty_of_measure_ne_zero hp.ne'
  let A := L t₀
  have hA : MeasurableSet A := hL t₀
  have hAfin : H A ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hfin
  have hApos : q j < H.real A := ht₀.1.2
  have hXsub : X p ⊆ E := fun _ h => h.1.1
  have hsmall (t : V) (ht : t ∈ X p) : deficit d A (t - t₀) < H.real A / 4 := by
    have hpair (F : V → Set V) (hFm : ∀ x, MeasurableSet (F x)) (hFE : ∀ x, F x ⊆ E)
        (i : ℕ) (ht' : ν.real (symmDiff (F t) (P i)) < ε)
        (ht₀' : ν.real (symmDiff (F t₀) (P i)) < ε) :
        H.real (symmDiff (F t) (F t₀)) < 2 * ε := by
      rw [← hνr _ ((hFm t).symmDiff (hFm t₀)) (Set.symmDiff_subset_union.trans
        (union_subset (hFE _) (hFE _)))]
      have htri := real_symmDiff_triangle (μ := ν) (F t) (P i) (F t₀)
      rw [symmDiff_comm (P i)] at htri
      linarith
    have hleft := hpair L hL (fun _ => inter_subset_left) p.1 ht.2.1 ht₀.2.1
    have hright := hpair R hR (fun _ => inter_subset_left) p.2 ht.2.2 ht₀.2.2
    have hfins (u : V) : H (R u) ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hfin
    have hfinshift : H (shift t A) ≠ ⊤ := by rwa [hmeasure_shift]
    have hsum : H.real (symmDiff (R t₀) (shift t A)) ≤
        H.real (symmDiff (R t₀) (R t)) + H.real (symmDiff (R t) (shift t A)) :=
      (measureReal_mono (symmDiff_triangle _ _ _)
        (measure_union_ne_top (hmeasure_symmDiff_ne_top (hfins _) (hfins _))
          (hmeasure_symmDiff_ne_top (hfins _) hfinshift))).trans (measureReal_union_le _ _)
    have hmove :
        H.real (symmDiff A (shift (t - t₀) A)) = H.real (symmDiff (R t₀) (shift t A)) := by
      rw [← hmeasure_real_shift d t₀ (symmDiff A (shift (t - t₀) A)), shift_symmDiff,
        ← shift_add, hLR t₀, show t₀ + (t - t₀) = t by abel]
    have hmove' :
        H.real (symmDiff (R t) (shift t A)) = H.real (symmDiff (L t) A) := by
      rw [← hLR t, ← shift_symmDiff, hmeasure_real_shift]
    have hle := deficit_le_symmDiff d hAfin (t - t₀)
    rw [hmove] at hle
    rw [hmove', symmDiff_comm (R t₀) (R t)] at hsum
    change _ < H.real A / 4
    change H.real (symmDiff (L t) A) < 2 * ε at hleft
    dsimp only [ε] at hleft hright
    linarith [hq j]
  let μ' := H.restrict (shift (-t₀) E)
  have hfinE' : H (shift (-t₀) E) ≠ ⊤ := by rwa [hmeasure_shift]
  have : IsFiniteMeasure μ' := ⟨by rw [Measure.restrict_apply_univ]; exact hfinE'.lt_top⟩
  have hsub' := shift_mono (-t₀) hXsub
  have hmeas' := shift_meas (-t₀) (hXm p)
  have hpos' : 0 < μ' (shift (-t₀) (X p)) := by
    rw [Measure.restrict_apply hmeas', inter_eq_left.mpr hsub', hmeasure_shift]
    exact hp
  obtain ⟨C, hCsub, hC, hCpos⟩ := hmeas'.exists_lt_isCompact hpos'
  refine ⟨t₀, A, C, hA, hAfin, (hq j).trans hApos, hC, hCsub.trans hsub',
    hCpos.trans_le ((Measure.le_iff.mp Measure.restrict_le_self) C hC.isClosed.measurableSet), ?_⟩
  intro x hx
  obtain ⟨t, ht, rfl⟩ := hCsub hx
  simpa [sub_eq_add_neg, add_comm] using hsmall t ht

end Initial

end Mo511722

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo511722

section Completion

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]

def differences (B : Set V) : Set V := (fun p : V × V => p.1 - p.2) '' (B ×ˢ B)

/-- Small shifts that preserve most of the larger compact set give differences of the smaller set. -/
theorem small_shift_in_differences (d : ℝ) {B C : Set V}
    (hB : IsCompact B) (hBC : B ⊆ C) (hC : IsCompact C)
    (hBpos : 0 < μH[d] B) (hCfin : μH[d] C ≠ ⊤) :
    ∃ δ > (0 : ℝ), ∀ t : V, ‖t‖ < δ →
      deficit d C t < (μH[d] : Measure V).real B / 4 → t ∈ differences B := by
  let H : Measure V := μH[d]
  let ν := H.restrict C
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hCfin.lt_top⟩
  have hBf : H B ≠ ⊤ := measure_ne_top_of_subset hBC hCfin
  have hBp : 0 < H.real B := ENNReal.toReal_pos hBpos.ne' hBf
  have hνB : ν B = H B := by
    rw [Measure.restrict_apply hB.isClosed.measurableSet, inter_eq_left.mpr hBC]
  have hlt : ν B < ENNReal.ofReal (H.real B + H.real B / 4) := by
    apply (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν B)).mpr
    rw [hνB]
    change H.real B < _
    linarith
  obtain ⟨U, hBU, hU, hUfin⟩ :=
    Measure.OuterRegular.outerRegular hB.isClosed.measurableSet _ hlt
  have hμdiff : H.real ((C ∩ U) \ B) < H.real B / 4 := by
    have heq : ν (U \ B) = H ((C ∩ U) \ B) := by
      rw [Measure.restrict_apply (hU.measurableSet.diff hB.isClosed.measurableSet)]
      congr 1
      ext x
      simp only [mem_inter_iff, Set.mem_sdiff]
      tauto
    have hr := (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top ν U)).mp hUfin
    change ν.real U < _ at hr
    have hi := measureReal_sdiff (μ := ν) hBU hB.isClosed.measurableSet
    have hb : ν.real B = H.real B := congrArg ENNReal.toReal hνB
    change (H ((C ∩ U) \ B)).toReal < _
    rw [← heq, ← measureReal_def, hi, hb]
    linarith
  obtain ⟨δ, hδ, hthick⟩ := hB.exists_thickening_subset_open hU hBU
  refine ⟨δ, hδ, fun t ht hd => ?_⟩
  have hshiftU : shift t B ⊆ U := by
    rintro x ⟨b, hb, rfl⟩
    apply hthick
    apply Metric.mem_thickening_iff.mpr
    refine ⟨b, hb, ?_⟩
    simpa [dist_eq_norm] using ht
  have hsub : shift t B \ B ⊆ (shift t C \ C) ∪ ((C ∩ U) \ B) := by
    intro x hx
    by_cases hxc : x ∈ C
    · exact Or.inr ⟨⟨hxc, hshiftU hx.1⟩, hx.2⟩
    · exact Or.inl ⟨shift_mono _ hBC hx.1, hxc⟩
  have hf1 : H (shift t C \ C) ≠ ⊤ := by
    apply measure_ne_top_of_subset sdiff_subset
    rwa [hmeasure_shift]
  have hf2 : H ((C ∩ U) \ B) ≠ ⊤ :=
    measure_ne_top_of_subset (sdiff_subset.trans inter_subset_left) hCfin
  have hle := (measureReal_mono hsub (measure_union_ne_top hf1 hf2)).trans
    (measureReal_union_le (μ := H) _ _)
  have he : H.real (shift t C \ C) = deficit d C t := by
    rw [← hmeasure_real_shift d (-t) (shift t C \ C), shift_sdiff, ← shift_add,
      neg_add_cancel, shift_zero, ← deficit, deficit_neg d hC.isClosed.measurableSet hCfin]
  rw [he] at hle
  have hdiff : H.real (shift t B \ B) < H.real B := by linarith
  by_contra hnot
  have hall : shift t B \ B = shift t B := by
    apply subset_antisymm sdiff_subset
    intro x hx
    refine ⟨hx, fun hxB => hnot ?_⟩
    obtain ⟨b, hb, rfl⟩ := hx
    exact ⟨(t + b, b), ⟨hxB, hb⟩, by simp⟩
  rw [hall, hmeasure_real_shift] at hdiff
  exact (lt_irrefl _) hdiff

/-- Integrating the overlap along a ball in a subspace bounds its dimension. -/
theorem dimension_bound_of_overlap (k : ℕ) {A : Set V} (hA : MeasurableSet A)
    (hAfin : μH[(k : ℝ)] A ≠ ⊤) (W : Submodule ℝ V) {δ : ℝ} (hδ : 0 < δ)
    {c : ℝ≥0∞} (hc : 0 < c)
    (hvol : ∀ t ∈ W, ‖t‖ < δ → c ≤ μH[(k : ℝ)] (A ∩ shift (-t) A)) :
    Module.finrank ℝ W ≤ k := by
  by_contra! hdim
  let m : ℕ := Module.finrank ℝ W
  let H : Measure V := μH[(k : ℝ)]
  let J : Measure W := μH[(m : ℝ)]
  have : J.IsAddHaarMeasure := isAddHaarMeasure_hausdorffMeasure
  let T : Set W := Metric.ball 0 δ
  have hT : MeasurableSet T := Metric.isOpen_ball.measurableSet
  have hTpos : 0 < J T := Metric.isOpen_ball.measure_pos J ⟨0, by simpa [T] using hδ⟩
  have hTfin : J T < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt measure_closedBall_lt_top
  let τ := J.restrict T
  let σ := τ.map (Subtype.val : W → V)
  let ν := H.restrict A
  have hsubm : Measurable (Subtype.val : W → V) := continuous_subtype_val.measurable
  have : IsFiniteMeasure τ := ⟨by rw [Measure.restrict_apply_univ]; exact hTfin⟩
  have : IsFiniteMeasure σ := Measure.isFiniteMeasure_map τ _
  have : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact hAfin.lt_top⟩
  have hAhigh : μH[(m : ℝ)] A = 0 :=
    ((Measure.hausdorffMeasure_zero_or_top (show (k : ℝ) < (m : ℝ) by exact_mod_cast hdim) A).resolve_right hAfin)
  have hzero (x : V) : σ (shift (-x) A) = 0 := by
    rw [Measure.map_apply hsubm (shift_meas _ hA),
      Measure.restrict_apply ((shift_meas _ hA).preimage hsubm)]
    have himage : μH[(m : ℝ)] ((Subtype.val : W → V) '' ((Subtype.val : W → V) ⁻¹' shift (-x) A)) = 0 :=
      measure_mono_null (image_preimage_subset _ _) ((hmeasure_shift (m : ℝ) (-x) A).trans hAhigh)
    have hiso : Isometry (Subtype.val : W → V) := isometry_subtype_coe
    have hi := hiso.hausdorffMeasure_image (d := (m : ℝ))
      (Or.inl (Nat.cast_nonneg m)) ((Subtype.val : W → V) ⁻¹' shift (-x) A)
    exact measure_mono_null inter_subset_left (hi.symm.trans himage)
  have hlow :
      (∫⁻ _ : V, c ∂σ) ≤ ∫⁻ x, ν (shift (-x) A) ∂σ := by
    have hgood : ∀ᵐ w ∂τ, w ∈ T := ae_restrict_mem hT
    have hσgood : ∀ᵐ x ∂σ, x ∈ W ∧ ‖x‖ < δ := by
      have hclosed : IsClosed (W : Set V) := W.closed_of_finiteDimensional
      have hGoodMeas : MeasurableSet {x : V | x ∈ W ∧ ‖x‖ < δ} :=
        hclosed.measurableSet.inter (measurableSet_lt continuous_norm.measurable measurable_const)
      apply (ae_map_iff (μ := τ) hsubm.aemeasurable hGoodMeas).mpr
      filter_upwards [hgood] with w hw
      exact ⟨w.property, by simpa [T, Metric.mem_ball, dist_zero_right] using hw⟩
    apply lintegral_mono_ae
    filter_upwards [hσgood] with x hx
    rw [Measure.restrict_apply (shift_meas _ hA), inter_comm]
    exact hvol x hx.1 hx.2
  rw [volume_section_swap σ ν hA, lintegral_congr hzero, lintegral_zero,
    lintegral_const, Measure.map_apply hsubm MeasurableSet.univ, preimage_univ,
    Measure.restrict_apply_univ] at hlow
  exact (mul_ne_zero hc.ne' hTpos.ne') (nonpos_iff_eq_zero.mp hlow)

theorem compact_affine_piece (k : ℕ) {A C : Set V}
    (hA : MeasurableSet A) (hAfin : μH[(k : ℝ)] A ≠ ⊤)
    (hApos : 0 < (μH[(k : ℝ)] : Measure V).real A)
    (hC : IsCompact C) (hCpos : 0 < μH[(k : ℝ)] C) (hCfin : μH[(k : ℝ)] C ≠ ⊤)
    (hnear : ∀ t ∈ C, deficit (k : ℝ) A t < (μH[(k : ℝ)] : Measure V).real A / 4) :
    ∃ (z : V) (W : Submodule ℝ V), Module.finrank ℝ W ≤ k ∧
      0 < μH[(k : ℝ)] (C ∩ shift z (W : Set V)) := by
  classical
  let H : Measure V := μH[(k : ℝ)]
  let c := ENNReal.ofReal (H.real A / 2)
  have hc : 0 < c := ENNReal.ofReal_pos.mpr (half_pos hApos)
  have hcap (t : V) (ht : deficit (k : ℝ) A t < H.real A / 2) :
      c ≤ H (A ∩ shift (-t) A) := by
    have he := measureReal_inter_add_sdiff (μ := H) (s := A) (shift_meas (-t) hA) hAfin
    change H.real (A ∩ shift (-t) A) + deficit (k : ℝ) A (-t) = H.real A at he
    rw [deficit_neg (k : ℝ) hA hAfin] at he
    apply (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top_of_subset inter_subset_left hAfin)).mpr
    change H.real A / 2 ≤ H.real (A ∩ shift (-t) A)
    linarith
  have hsupp : ∃ U : Set V, MeasurableSet U ∧ H U ≠ ⊤ ∧
      ∀ t ∈ C, H (shift t C \ U) = 0 := by
    let P (x : C) := shift (x : V) C
    have hPm (x : C) : MeasurableSet (P x) := shift_meas _ hC.isClosed.measurableSet
    let bound := (H A * H A) / c
    have hboundtop : bound ≠ ⊤ := by
      apply ENNReal.div_ne_top
      · exact ENNReal.mul_ne_top hAfin hAfin
      · exact hc.ne'
    have hbound (F : Finset C) : H (⋃ x ∈ F, P x) ≤ bound := by
      let S := ⋃ x ∈ F, P x
      have hSm : MeasurableSet S := F.finite_toSet.measurableSet_biUnion fun x _ => hPm x
      have hSfin : H S ≠ ⊤ := by
        apply ne_top_of_le_ne_top _ (measure_biUnion_finset_le F P)
        apply ENNReal.sum_ne_top.mpr
        intro x hx
        change H (shift (x : V) C) ≠ ⊤
        rwa [hmeasure_shift]
      have hl (t : V) (ht : t ∈ S) : c ≤ H (A ∩ shift (-t) A) := by
        obtain ⟨x, _, hx⟩ := mem_iUnion₂.mp ht
        obtain ⟨y, hy, rfl⟩ := hx
        apply hcap
        have hs := deficit_add_le (k : ℝ) hAfin (x : V) y
        linarith [hnear x x.property, hnear y hy]
      apply (ENNReal.le_div_iff_mul_le (Or.inl hc.ne') (Or.inl ENNReal.ofReal_ne_top)).mpr
      rw [mul_comm]
      exact bounded_overlap_subsets (k : ℝ) hA hAfin hSm hSfin hl
    obtain ⟨U, hU, hUfin, hnull⟩ := finite_common_support H P hPm bound hboundtop hbound
    exact ⟨U, hU, hUfin, fun t ht => hnull ⟨t, ht⟩⟩
  obtain ⟨U, hU, hUfin, hnull⟩ := hsupp
  obtain ⟨B, hBC, hB, hBpos, hBunif⟩ := compact_uniform_deficit (k : ℝ) hC
    hCpos hCfin hU hUfin hnull
  let K := differences B
  have hK : IsCompact K := (hB.prod hB).image (continuous_fst.sub continuous_snd)
  obtain ⟨b, hb⟩ := nonempty_of_measure_ne_zero hBpos.ne'
  have h0 : 0 ∈ K := ⟨(b, b), ⟨hb, hb⟩, sub_self b⟩
  have hneg (t : V) (ht : t ∈ K) : -t ∈ K := by
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := ht
    exact ⟨(y, x), ⟨hxy.2, hxy.1⟩, by simp⟩
  have hBp : 0 < H.real B := ENNReal.toReal_pos hBpos.ne'
    (measure_ne_top_of_subset hBC hCfin)
  obtain ⟨δ₀, hδ₀, hsmall⟩ := small_shift_in_differences (k : ℝ) hB hBC hC hBpos hCfin
  obtain ⟨δ₁, hδ₁, hunif⟩ := hBunif (H.real B / 16) (by positivity)
  let r := min (δ₀ / 2) δ₁
  have hr : 0 < r := lt_min (half_pos hδ₀) hδ₁
  have hadd (x : V) (hx : x ∈ K) (y : V) (hy : y ∈ K) (hxr : ‖x‖ < r) (hyr : ‖y‖ < r) :
      x + y ∈ K := by
    have hsmallunif (t : V) (ht : t ∈ K) (htr : ‖t‖ < r) : deficit (k : ℝ) C t < H.real B / 16 := by
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := ht
      exact hunif u huv.1 v huv.2 (htr.trans_le (min_le_right _ _))
    have hn : ‖x + y‖ < δ₀ := by
      have h₁ := hxr.trans_le (min_le_left (δ₀ / 2) δ₁)
      have h₂ := hyr.trans_le (min_le_left (δ₀ / 2) δ₁)
      exact (norm_add_le _ _).trans_lt (by linarith)
    apply hsmall _ hn
    have hs := deficit_add_le (k : ℝ) hCfin x y
    linarith [hsmallunif x hx hxr, hsmallunif y hy hyr]
  obtain ⟨W, δ, hδ, hWK⟩ := local_subspace hK.isClosed h0 hneg hr hadd
  have hdim : Module.finrank ℝ W ≤ k := by
    apply dimension_bound_of_overlap k hA hAfin W hδ hc
    intro t ht hδt
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := (hWK t hδt).mpr ht
    apply hcap
    have hs := deficit_add_le (k : ℝ) hAfin x (-y)
    rw [deficit_neg (k : ℝ) hA hAfin] at hs
    change deficit (k : ℝ) A (x - y) < H.real A / 2
    rw [sub_eq_add_neg]
    linarith [hnear x (hBC hxy.1), hnear y (hBC hxy.2)]
  have hcover : B ⊆ ⋃ x : B, Metric.ball (x : V) δ := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x, hx⟩, Metric.mem_ball_self hδ⟩
  obtain ⟨F, hF⟩ := hB.elim_finite_subcover (fun x : B => Metric.ball (x : V) δ)
    (fun _ => Metric.isOpen_ball) hcover
  have hposF : ∃ x ∈ F, 0 < H (B ∩ Metric.ball (x : V) δ) := by
    by_contra! hFzero
    have hz : H (⋃ x ∈ F, B ∩ Metric.ball (x : V) δ) = 0 := by
      apply nonpos_iff_eq_zero.mp
      refine (measure_biUnion_finset_le F _).trans ?_
      exact le_of_eq (Finset.sum_eq_zero fun x hx => nonpos_iff_eq_zero.mp (hFzero x hx))
    have hsub : B ⊆ ⋃ x ∈ F, B ∩ Metric.ball (x : V) δ := by
      intro x hx
      obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.mp (hF hx)
      exact mem_iUnion₂.mpr ⟨y, hy, hx, hxy⟩
    exact hBpos.ne' (measure_mono_null hsub hz)
  obtain ⟨z, hzF, hz⟩ := hposF
  refine ⟨z, W, hdim, hz.trans_le (measure_mono fun x hx => ⟨hBC hx.1, mem_shift.mpr ?_⟩)⟩
  exact (hWK (x - z) (by simpa [Metric.mem_ball, dist_eq_norm] using hx.2)).mp
    ⟨(x, (z : V)), ⟨hx.1, z.property⟩, rfl⟩

end Completion

end Mo511722

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace Mo511722

abbrev Euclidean (n : ℕ) := EuclideanSpace ℝ (Fin n)

theorem cover_affine_plane (k n : ℕ) (a : Euclidean n) (W : Submodule ℝ (Euclidean n))
    (hW : Module.finrank ℝ W ≤ k) :
    ∃ g : Euclidean k → Euclidean n, (∃ L : NNReal, LipschitzWith L g) ∧
      shift a (W : Set (Euclidean n)) ⊆ Set.range g := by
  let m := Module.finrank ℝ W
  let e : Euclidean k ≃L[ℝ] (Fin k → ℝ) := ContinuousLinearEquiv.ofFinrankEq
    (by simp [Euclidean])
  let e' : (Fin m → ℝ) ≃L[ℝ] W := ContinuousLinearEquiv.ofFinrankEq
    (Module.finrank_fin_fun ℝ)
  let l : (Fin k → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    LinearMap.pi fun i => LinearMap.proj (Fin.castLE hW i)
  have hl : Function.Surjective l := by
    intro v
    refine ⟨Function.extend (Fin.castLE hW) v (fun _ => 0), ?_⟩
    ext i
    exact (Fin.castLE_injective hW).extend_apply v (fun _ => 0) i
  let p := e'.toContinuousLinearMap.comp (l.toContinuousLinearMap.comp e.toContinuousLinearMap)
  have hp : Function.Surjective p := e'.surjective.comp (hl.comp e.surjective)
  let g : Euclidean k → Euclidean n := fun x => a + (p x : Euclidean n)
  have hgLip : LipschitzWith (1 * (1 * ‖p‖₊)) g :=
    (IsometryEquiv.addLeft a).isometry.lipschitz.comp
      ((isometry_subtype_coe (s := (W : Set (Euclidean n)))).lipschitz.comp p.lipschitz)
  refine ⟨g, ⟨_, hgLip⟩, ?_⟩
  rintro y ⟨w, hw, rfl⟩
  obtain ⟨x, hx⟩ := hp ⟨w, hw⟩
  exact ⟨x, congrArg (fun v : W => a + (v : Euclidean n)) hx⟩

end Mo511722

open Mo511722 in
theorem OMA.solution : type_of% @OMA.S_mo_511722.main := by
  intro k n hk hkn E H μ hE hpos hfin hret
  let E₀ := toMeasurable H E
  have hE₀ : MeasurableSet E₀ := measurableSet_toMeasurable H E
  have hE₀E : E₀ =ᵐ[H] E := hE.toMeasurable_ae_eq
  have hmass : H E₀ = H E := measure_toMeasurable E
  let μ₀ := (H E₀)⁻¹ • H.restrict E₀
  have hμ : μ₀ = μ := by
    change (H E₀)⁻¹ • H.restrict E₀ = (H E)⁻¹ • H.restrict E
    rw [hmass, Measure.restrict_congr_set hE₀E]
  have hret₀ : 0 < ((μ₀.prod μ₀).map (fun p : Euclidean n × Euclidean n => p.1 + p.2)) E₀ := by
    rw [hμ]
    exact hret.trans_le (measure_mono (subset_toMeasurable H E))
  have hpos₀ : 0 < H E₀ := hmass.symm ▸ hpos
  have hfin₀ : H E₀ ≠ ⊤ := hmass.symm ▸ hfin.ne
  obtain ⟨t, A, C, hA, hAfin, hApos, hC, hCE, hCpos, hnear⟩ :=
    initial_near_translations (k : ℝ) hE₀ hpos₀ hfin₀ hret₀
  have hCfin : H C ≠ ⊤ :=
    measure_ne_top_of_subset hCE (by rwa [hmeasure_shift])
  obtain ⟨z, W, hdim, hpiece⟩ :=
    compact_affine_piece k hA hAfin hApos hC hCpos hCfin hnear
  have hsub : shift t (C ∩ shift z (W : Set (Euclidean n))) ⊆
      E₀ ∩ shift (t + z) (W : Set (Euclidean n)) := by
    rw [shift_inter, ← shift_add]
    apply inter_subset_inter_left
    rw [← shift_zero E₀, ← add_neg_cancel t, shift_add]
    exact shift_mono t hCE
  have hp : 0 < H (E₀ ∩ shift (t + z) (W : Set (Euclidean n))) := by
    have hx := measure_mono (μ := H) hsub
    rw [hmeasure_shift] at hx
    exact hpiece.trans_le hx
  obtain ⟨g, ⟨L, hL⟩, hg⟩ := cover_affine_plane k n (t + z) W hdim
  refine ⟨fun _ => g, fun _ => ⟨L, hL⟩, ?_⟩
  have heq : H (E₀ ∩ Set.range g) = H (E ∩ Set.range g) :=
    measure_congr (ae_eq_set_inter hE₀E Filter.EventuallyEq.rfl)
  have hpos' : 0 < H (E ∩ Set.range g) :=
    heq ▸ hp.trans_le (measure_mono (inter_subset_inter_right _ hg))
  exact hpos'.trans_le (measure_mono (inter_subset_inter_right _ (subset_iUnion (fun _ : ℕ => Set.range g) 0)))
