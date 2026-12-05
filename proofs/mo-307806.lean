import OMAStatements.S_mo_307806

/-!
# Counterexample disproving `OMA.S_mo_307806.main`

When `IsCadlag` holds only almost surely (`∀ᵐ ω ∂P, IsCadlag (fun t => X t ω)`), a cadlag
and adapted process with respect to a filtration satisfying the usual conditions need not
be progressively measurable: on a `P`-null point `ω₀`, the path `t ↦ X t ω₀` can be the
indicator of a non-Borel (Vitali) subset of `[0, 1]`.
-/

namespace Counterexample307806

open MeasureTheory Filter Topology NNReal Set

private def qRel (x y : ℝ) : Prop := ∃ q : ℚ, x - y = q

private lemma qRel_equivalence : Equivalence qRel where
  refl x := ⟨0, by simp⟩
  symm := by
    rintro x y ⟨q, hq⟩
    exact ⟨-q, by push_cast; linarith⟩
  trans := by
    rintro x y z ⟨q₁, h₁⟩ ⟨q₂, h₂⟩
    exact ⟨q₁ + q₂, by push_cast; linarith⟩

private def qSetoid : Setoid ℝ := ⟨qRel, qRel_equivalence⟩

private def hasRep (c : Quotient qSetoid) : Prop := ∃ x ∈ Icc (0 : ℝ) 1, ⟦x⟧ = c

private noncomputable def vitaliSet : Set ℝ :=
  {x | ∃ c : Quotient qSetoid, ∃ h : hasRep c, x = Classical.choose h}

private lemma vitaliSet_subset_Icc : vitaliSet ⊆ Icc (0 : ℝ) 1 := by
  rintro x ⟨c, h, rfl⟩
  exact (Classical.choose_spec h).1

private lemma vitaliSet_not_measurable : ¬ MeasurableSet vitaliSet := by
  intro hV
  let Q₁ : Type := {q : ℚ // -1 ≤ q ∧ q ≤ 1}
  let T : Q₁ → Set ℝ := fun q => (fun x : ℝ => x + (-(q.1 : ℝ))) ⁻¹' vitaliSet
  have hT_meas : ∀ q : Q₁, MeasurableSet (T q) := fun q =>
    hV.preimage (measurable_id.add_const _)
  have hT_vol : ∀ q : Q₁, volume (T q) = volume vitaliSet := fun q =>
    measure_preimage_add_right volume (-(q.1 : ℝ)) vitaliSet
  have hT_disj : Pairwise fun q₁ q₂ : Q₁ => Disjoint (T q₁) (T q₂) := by
    intro q₁ q₂ hne
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    rcases hx₁ with ⟨c₁, h₁, hv₁⟩
    rcases hx₂ with ⟨c₂, h₂, hv₂⟩
    have hc₁ : ⟦x + (-(q₁.1 : ℝ))⟧ = c₁ := by
      dsimp only [T] at hv₁
      rw [hv₁]
      exact (Classical.choose_spec h₁).2
    have hc₂ : ⟦x + (-(q₂.1 : ℝ))⟧ = c₂ := by
      dsimp only [T] at hv₂
      rw [hv₂]
      exact (Classical.choose_spec h₂).2
    have hq : (⟦x + (-(q₁.1 : ℝ))⟧ : Quotient qSetoid) = ⟦x + (-(q₂.1 : ℝ))⟧ := by
      apply Quotient.sound
      refine ⟨q₂.1 - q₁.1, ?_⟩
      push_cast
      linarith
    have hc_eq : c₁ = c₂ := hc₁.symm.trans (hq.trans hc₂)
    subst hc_eq
    have hv_eq : x + (-(q₁.1 : ℝ)) = x + (-(q₂.1 : ℝ)) := hv₁.trans hv₂.symm
    have hq_real : (q₁.1 : ℝ) = (q₂.1 : ℝ) := by linarith
    exact hne (Subtype.ext (Rat.cast_injective hq_real))
  have h_cover : Icc (0 : ℝ) 1 ⊆ ⋃ q : Q₁, T q := by
    intro x hx
    have hx_rep : hasRep (⟦x⟧ : Quotient qSetoid) := ⟨x, hx, rfl⟩
    let v : ℝ := Classical.choose hx_rep
    have hv_spec := Classical.choose_spec hx_rep
    have hv_mem : v ∈ vitaliSet := ⟨⟦x⟧, hx_rep, rfl⟩
    have hv_rel : qRel x v := Quotient.exact hv_spec.2.symm
    rcases hv_rel with ⟨q, hq⟩
    have hq_bounds : -1 ≤ q ∧ q ≤ 1 := by
      have hq1 : (-1 : ℝ) ≤ (q : ℝ) := by linarith [hx.1, hv_spec.1.2]
      have hq2 : (q : ℝ) ≤ 1 := by linarith [hx.2, hv_spec.1.1]
      exact ⟨by exact_mod_cast hq1, by exact_mod_cast hq2⟩
    refine mem_iUnion.mpr ⟨⟨q, hq_bounds⟩, ?_⟩
    change x + (-(q : ℝ)) ∈ vitaliSet
    have heq : x + (-(q : ℝ)) = v := by linarith
    rwa [heq]
  have h_upper : (⋃ q : Q₁, T q) ⊆ Icc (-1 : ℝ) 2 := by
    intro x hx
    rcases mem_iUnion.mp hx with ⟨q, hxq⟩
    have hvb := vitaliSet_subset_Icc hxq
    have hq1 : (-1 : ℝ) ≤ (q.1 : ℝ) := by exact_mod_cast q.2.1
    have hq2 : (q.1 : ℝ) ≤ 1 := by exact_mod_cast q.2.2
    exact ⟨by linarith [hvb.1], by linarith [hvb.2]⟩
  have h_union_vol : volume (⋃ q : Q₁, T q) = ∑' _ : Q₁, volume vitaliSet := by
    rw [measure_iUnion hT_disj hT_meas]
    simp_rw [hT_vol]
  have h_low : (1 : ENNReal) ≤ ∑' _ : Q₁, volume vitaliSet := by
    calc
      (1 : ENNReal) = volume (Icc (0 : ℝ) 1) := by simp
      _ ≤ volume (⋃ q : Q₁, T q) := measure_mono h_cover
      _ = ∑' _ : Q₁, volume vitaliSet := h_union_vol
  have h_high : (∑' _ : Q₁, volume vitaliSet) ≤ 3 := by
    calc
      (∑' _ : Q₁, volume vitaliSet) = volume (⋃ q : Q₁, T q) := h_union_vol.symm
      _ ≤ volume (Icc (-1 : ℝ) 2) := measure_mono h_upper
      _ = 3 := by simp; norm_num
  by_cases hv0 : volume vitaliSet = 0
  · simp [hv0] at h_low
  · let qSeq : ℕ → Q₁ := fun n => ⟨1 / ((n : ℚ) + 2), by
      constructor
      · have : (0 : ℚ) < 1 / ((n : ℚ) + 2) := by positivity
        linarith
      · rw [div_le_one (by positivity)]
        linarith⟩
    have h_inj : Function.Injective qSeq := by
      intro m n hmn
      have h1 : (1 : ℚ) / ((m : ℚ) + 2) = 1 / ((n : ℚ) + 2) := congrArg Subtype.val hmn
      have h2 : (m : ℚ) + 2 = (n : ℚ) + 2 := by
        have hm : (m : ℚ) + 2 ≠ 0 := by positivity
        have hn : (n : ℚ) + 2 ≠ 0 := by positivity
        exact inv_injective (by simpa [one_div] using h1)
      exact Nat.cast_injective (by linarith : (m : ℚ) = (n : ℚ))
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_mul_gt hv0 (by norm_num : (3 : ENNReal) ≠ ⊤)
    let F : Finset Q₁ := (Finset.range N).image qSeq
    have hF_card : F.card = N := by
      rw [Finset.card_image_of_injective _ h_inj, Finset.card_range]
    have hF_sum : (N : ENNReal) * volume vitaliSet ≤ ∑' _ : Q₁, volume vitaliSet := by
      calc
        (N : ENNReal) * volume vitaliSet = ∑ _ ∈ F, volume vitaliSet := by
          rw [Finset.sum_const, hF_card, nsmul_eq_mul]
        _ ≤ ∑' _ : Q₁, volume vitaliSet := ENNReal.sum_le_tsum F
    exact not_le_of_gt hN (hF_sum.trans h_high)

private noncomputable def S_nn : Set ℝ≥0 := {t : ℝ≥0 | (t : ℝ) ∈ vitaliSet}

private lemma S_nn_subset_Iic : S_nn ⊆ Iic (1 : ℝ≥0) := by
  intro t ht
  exact show (t : ℝ) ≤ 1 from (vitaliSet_subset_Icc ht).2

private lemma S_nn_not_measurable : ¬ MeasurableSet S_nn := by
  intro hS
  have hemb : MeasurableEmbedding (Subtype.val : ℝ≥0 → ℝ) :=
    MeasurableEmbedding.subtype_coe measurableSet_Ici
  have himg : ((Subtype.val : ℝ≥0 → ℝ) '' S_nn) = vitaliSet := by
    ext x
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact ht
    · intro hx
      have hx0 : 0 ≤ x := (vitaliSet_subset_Icc hx).1
      exact ⟨⟨x, hx0⟩, hx, rfl⟩
  have hmV : MeasurableSet vitaliSet := himg ▸ hemb.measurableSet_image.mpr hS
  exact vitaliSet_not_measurable hmV

open Classical in
lemma disproof :
    ¬ (∀ (Ω : Type) (m : MeasurableSpace Ω) (P : Measure Ω) [IsProbabilityMeasure P]
      (ℱ : Filtration ℝ≥0 m) (X : ℝ≥0 → Ω → ℝ),
      OMA.S_mo_307806.UsualConditions P ℱ → Adapted ℱ X →
      (∀ᵐ ω ∂P, OMA.S_mo_307806.IsCadlag (fun t => X t ω)) →
      IsProgressive ℱ X) := by
  intro h
  let m : MeasurableSpace Bool := ⊤
  let P : @Measure Bool m := @Measure.dirac Bool m true
  let ℱ : Filtration ℝ≥0 m :=
    { seq := fun _ => ⊤
      mono' := fun _ _ _ => le_rfl
      le' := fun _ => le_rfl }
  let X : ℝ≥0 → Bool → ℝ := fun t b => if b then 0 else if t ∈ S_nn then 1 else 0
  have h_usual : OMA.S_mo_307806.UsualConditions P ℱ :=
    ⟨fun _ _ => trivial, ⟨fun i => (Filtration.rightCont ℱ).le' i⟩⟩
  have h_adapted : Adapted ℱ X := fun _ => fun _ _ => trivial
  have h_ae : ∀ᵐ ω ∂P, OMA.S_mo_307806.IsCadlag (fun t => X t ω) := by
    rw [ae_iff]
    refine measure_mono_null (fun ω hω => ?_) (t := {false}) ?_
    · cases ω with
      | false => rfl
      | true =>
        exfalso
        apply hω
        intro t
        exact ⟨continuousWithinAt_const, ⟨0, tendsto_const_nhds⟩⟩
    · change (@Measure.dirac Bool m true) {false} = 0
      rw [@Measure.dirac_apply' Bool m (a := true) (s := {false}) trivial]
      simp
  have h_prog : IsProgressive ℱ X :=
    @h Bool m P (@Measure.dirac.isProbabilityMeasure Bool m true) ℱ X h_usual h_adapted h_ae
  have hp1 : @Measurable (Set.Iic (1 : ℝ≥0) × Bool) ℝ
      (Subtype.instMeasurableSpace.prod (ℱ 1)) _ (fun p => X p.1 p.2) := h_prog 1
  have hg : @Measurable (Set.Iic (1 : ℝ≥0)) (Set.Iic (1 : ℝ≥0) × Bool)
      Subtype.instMeasurableSpace (Subtype.instMeasurableSpace.prod (ℱ 1))
      (fun t => (t, false)) :=
    measurable_id.prodMk measurable_const
  have h_line : Measurable (fun t : Set.Iic (1 : ℝ≥0) => X t.1 false) := hp1.comp hg
  have h_pre : MeasurableSet ((fun t : Set.Iic (1 : ℝ≥0) => X t.1 false) ⁻¹' {1}) :=
    h_line (measurableSet_singleton 1)
  have h_sub_eq : (fun t : Set.Iic (1 : ℝ≥0) => X t.1 false) ⁻¹' {1} =
      {t : Set.Iic (1 : ℝ≥0) | t.1 ∈ S_nn} := by
    ext t
    simp [X]
  rw [h_sub_eq] at h_pre
  have hemb : MeasurableEmbedding (Subtype.val : Set.Iic (1 : ℝ≥0) → ℝ≥0) :=
    MeasurableEmbedding.subtype_coe measurableSet_Iic
  have himg : (Subtype.val : Set.Iic (1 : ℝ≥0) → ℝ≥0) ''
      {t : Set.Iic (1 : ℝ≥0) | t.1 ∈ S_nn} = S_nn := by
    ext t
    constructor
    · rintro ⟨s, hs, rfl⟩
      exact hs
    · intro ht
      exact ⟨⟨t, S_nn_subset_Iic ht⟩, ht, rfl⟩
  have hS : MeasurableSet S_nn := himg ▸ hemb.measurableSet_image.mpr h_pre
  exact S_nn_not_measurable hS

end Counterexample307806

theorem OMA.solution : type_of% @OMA.S_mo_307806.main :=
  Counterexample307806.disproof
