import OMAStatements.S_arxiv_2103_15003
import Mathlib

open MeasureTheory

namespace OMA.S_arxiv_2103_15003

open Classical in
private lemma part1 :
    ∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (C₀ : ENNReal),
      (∀ j, MeasurableSet (I j)) →
      (∀ x ∈ ⋃ j, I j, ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) ≤ C₀) →
      C₀⁻¹ * ∑ j, volume (I j) ≤ volume (⋃ j, I j) := by
  intro m ι _ I C₀ hmeas hov
  set U := ⋃ j, I j
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hmeas
  have hsum_eq : ∑ j : ι, volume (I j) =
      ∫⁻ x, ∑ j : ι, (I j).indicator (1 : (Fin m → ℝ) → ENNReal) x ∂volume := by
    rw [lintegral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [lintegral_indicator (hmeas j), Pi.one_def, lintegral_const, one_mul,
        Measure.restrict_apply_univ]
    · intro j _
      exact measurable_const.indicator (hmeas j)
  have hle_lint : ∑ j : ι, volume (I j) ≤ C₀ * volume U := by
    rw [hsum_eq]
    have hrhs : C₀ * volume U = ∫⁻ x, U.indicator (fun _ => C₀) x ∂volume := by
      rw [lintegral_indicator hU_meas, lintegral_const, Measure.restrict_apply_univ]
    rw [hrhs]
    refine lintegral_mono fun x => ?_
    by_cases hx : x ∈ U
    · rw [Set.indicator_of_mem hx]
      have hcard : (∑ j : ι, (I j).indicator (1 : (Fin m → ℝ) → ENNReal) x) =
          ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) := by
        rw [Finset.card_filter]
        push_cast
        refine Finset.sum_congr rfl fun j _ => ?_
        by_cases hj : x ∈ I j <;> simp [hj]
      rw [hcard]
      exact hov x hx
    · rw [Set.indicator_of_notMem hx]
      have h0 : ∀ j : ι, x ∉ I j := fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
      simp [h0]
  by_cases hC0 : C₀ = 0
  · subst hC0
    have hsum0 : ∑ j : ι, volume (I j) = 0 := by
      simpa using hle_lint
    rw [hsum0, mul_zero]
    exact bot_le
  · by_cases hCtop : C₀ = ⊤
    · subst hCtop
      simp
    · calc C₀⁻¹ * ∑ j, volume (I j)
          ≤ C₀⁻¹ * (C₀ * volume U) := by gcongr
        _ = (C₀⁻¹ * C₀) * volume U := by rw [mul_assoc]
        _ = volume U := by rw [ENNReal.inv_mul_cancel hC0 hCtop, one_mul]

open Classical in
private lemma part2 :
    ∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (B₀ B₁ C₁ : ℝ),
      (∀ j, MeasurableSet (I j)) →
      (∀ j, B₀ ≤ volume.real (I j) ∧ volume.real (I j) ≤ B₁) →
      ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) ≤
        C₁ * Fintype.card ι →
      B₀ / (B₁ * C₁) * ∑ j, volume.real (I j) ≤ volume.real (⋃ j, I j) := by
  intro m ι _ I B₀ B₁ C₁ hmeas hB hC
  set U := ⋃ j, I j
  have hU_meas : MeasurableSet U := MeasurableSet.iUnion hmeas
  have hU_nn : 0 ≤ volume.real U := ENNReal.toReal_nonneg
  have hsum_nn : 0 ≤ ∑ j : ι, volume.real (I j) :=
    Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
  by_cases hemp : IsEmpty ι
  · simp [hU_nn]
  · rw [not_isEmpty_iff] at hemp
    obtain ⟨j0⟩ := hemp
    have : Nonempty ι := ⟨j0⟩
    have hB1_nn : 0 ≤ B₁ := le_trans ENNReal.toReal_nonneg (hB j0).2
    have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by
      exact_mod_cast Fintype.card_pos
    have hC1_nn : 0 ≤ C₁ := by
      have h0 : (0 : ℝ) ≤ ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) :=
        Nat.cast_nonneg _
      nlinarith
    by_cases hB0 : B₀ ≤ 0
    · have hfrac : B₀ / (B₁ * C₁) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hB0 (mul_nonneg hB1_nn hC1_nn)
      exact le_trans (mul_nonpos_of_nonpos_of_nonneg hfrac hsum_nn) hU_nn
    push Not at hB0
    have hB1_pos : 0 < B₁ := lt_of_lt_of_le hB0 (le_trans (hB j0).1 (hB j0).2)
    have hfin : ∀ j : ι, volume (I j) ≠ ⊤ := by
      intro j htop
      have h0 : volume.real (I j) = 0 := by simp [Measure.real, htop]
      linarith [(hB j).1]
    have hU_fin : volume U ≠ ⊤ := by
      have hle : volume U ≤ ∑ j : ι, volume (I j) := measure_iUnion_fintype_le volume I
      have hsum_lt : ∑ j : ι, volume (I j) < ⊤ :=
        ENNReal.sum_lt_top.mpr fun j _ => lt_top_iff_ne_top.mpr (hfin j)
      exact (lt_of_le_of_lt hle hsum_lt).ne
    have hC1_pos : 0 < C₁ := by
      have hne : (I j0 ∩ I j0).Nonempty := by
        rw [Set.inter_self]
        by_contra he
        rw [Set.not_nonempty_iff_eq_empty] at he
        have : volume.real (I j0) = 0 := by simp [he]
        linarith [(hB j0).1]
      have h1 : 1 ≤ (Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card :=
        Finset.card_pos.mpr ⟨(j0, j0), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩⟩
      have h1r : (1 : ℝ) ≤ ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) := by
        exact_mod_cast h1
      nlinarith
    let f : (Fin m → ℝ) → ℝ := fun x => ∑ j : ι, (I j).indicator (1 : (Fin m → ℝ) → ℝ) x
    have hint_ind : ∀ j : ι, Integrable ((I j).indicator (1 : (Fin m → ℝ) → ℝ)) volume := fun j =>
      (integrableOn_const (hs := hfin j)).integrable_indicator (hmeas j)
    have hint_f : Integrable f volume := integrable_finsetSum _ fun j _ => hint_ind j
    have hint_f2 : Integrable (fun x => f x ^ 2) volume := by
      have hsq_eq : (fun x => f x ^ 2) =
          fun x => ∑ j : ι, ∑ j' : ι, (I j ∩ I j').indicator (1 : (Fin m → ℝ) → ℝ) x := by
        ext x
        simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        by_cases hj : x ∈ I j <;> by_cases hj' : x ∈ I j' <;> simp [hj, hj']
      rw [hsq_eq]
      refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => ?_
      have hfin_inter : volume (I j ∩ I j') ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lt_top_iff_ne_top.mpr (hfin j))).ne
      exact (integrableOn_const (hs := hfin_inter)).integrable_indicator ((hmeas j).inter (hmeas j'))
    have hint_f_eq : ∫ x, f x ∂volume = ∑ j : ι, volume.real (I j) := by
      simp only [f]
      rw [integral_finsetSum _ fun j _ => hint_ind j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [integral_indicator_one (hmeas j)]
    have hint_f2_eq : ∫ x, f x ^ 2 ∂volume = ∑ j : ι, ∑ j' : ι, volume.real (I j ∩ I j') := by
      have hsq_eq : (fun x => f x ^ 2) =
          fun x => ∑ j : ι, ∑ j' : ι, (I j ∩ I j').indicator (1 : (Fin m → ℝ) → ℝ) x := by
        ext x
        simp only [f, sq, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => ?_
        by_cases hj : x ∈ I j <;> by_cases hj' : x ∈ I j' <;> simp [hj, hj']
      rw [hsq_eq, integral_finsetSum]
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_finsetSum]
        · refine Finset.sum_congr rfl fun j' _ => ?_
          rw [integral_indicator_one ((hmeas j).inter (hmeas j'))]
        · intro j' _
          have hfin_inter : volume (I j ∩ I j') ≠ ⊤ :=
            (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lt_top_iff_ne_top.mpr (hfin j))).ne
          exact (integrableOn_const (hs := hfin_inter)).integrable_indicator ((hmeas j).inter (hmeas j'))
      · intro j _
        refine integrable_finsetSum _ fun j' _ => ?_
        have hfin_inter : volume (I j ∩ I j') ≠ ⊤ :=
          (lt_of_le_of_lt (measure_mono Set.inter_subset_left) (lt_top_iff_ne_top.mpr (hfin j))).ne
        exact (integrableOn_const (hs := hfin_inter)).integrable_indicator ((hmeas j).inter (hmeas j'))
    have hf2_le : ∫ x, f x ^ 2 ∂volume ≤ B₁ * C₁ * Fintype.card ι := by
      rw [hint_f2_eq, ← Fintype.sum_prod_type']
      calc ∑ p : ι × ι, volume.real (I p.1 ∩ I p.2)
          ≤ ∑ p : ι × ι, if (I p.1 ∩ I p.2).Nonempty then B₁ else 0 := by
            refine Finset.sum_le_sum fun p _ => ?_
            split_ifs with hne
            · have hle : volume.real (I p.1 ∩ I p.2) ≤ volume.real (I p.1) :=
                ENNReal.toReal_mono (hfin p.1) (measure_mono Set.inter_subset_left)
              exact le_trans hle (hB p.1).2
            · rw [Set.not_nonempty_iff_eq_empty] at hne
              simp [hne]
        _ = ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) * B₁ := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ ≤ (C₁ * Fintype.card ι) * B₁ := mul_le_mul_of_nonneg_right hC hB1_nn
        _ = B₁ * C₁ * Fintype.card ι := by ring
    have hU_f : ∫ x in U, f x ∂volume = ∫ x, f x ∂volume := by
      rw [← integral_indicator hU_meas]
      congr 1
      ext x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ j : ι, x ∉ I j := fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
        simp [f, h0]
    have hU_f2 : ∫ x in U, f x ^ 2 ∂volume = ∫ x, f x ^ 2 ∂volume := by
      rw [← integral_indicator hU_meas]
      congr 1
      ext x
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        have h0 : ∀ j : ι, x ∉ I j := fun j hj => hx (Set.mem_iUnion.mpr ⟨j, hj⟩)
        simp [f, h0]
    have hCS : (∫ x, f x ∂volume) ^ 2 ≤ (∫ x, f x ^ 2 ∂volume) * volume.real U := by
      set a := volume.real U
      set b := ∫ x, f x ∂volume
      have hquad : 0 ≤ ∫ x in U, (a * f x - b) ^ 2 ∂volume :=
        integral_nonneg fun x => sq_nonneg _
      have hexp : (fun x => (a * f x - b) ^ 2) =
          fun x => (a ^ 2 * f x ^ 2 - 2 * a * b * f x) + b ^ 2 := by
        ext x; ring
      have hint1 : IntegrableOn (fun x => a ^ 2 * f x ^ 2) U volume :=
        (hint_f2.const_mul (a ^ 2)).integrableOn
      have hint2 : IntegrableOn (fun x => 2 * a * b * f x) U volume :=
        (hint_f.const_mul (2 * a * b)).integrableOn
      have hint12 : IntegrableOn (fun x => a ^ 2 * f x ^ 2 - 2 * a * b * f x) U volume :=
        hint1.sub hint2
      have hint3 : IntegrableOn (fun _ => b ^ 2) U volume := integrableOn_const (hs := hU_fin)
      rw [hexp, integral_add hint12 hint3, integral_sub hint1 hint2,
        integral_const_mul, integral_const_mul, hU_f2, hU_f, setIntegral_const, smul_eq_mul] at hquad
      have ha_pos : 0 < a := by
        have hle : volume.real (I j0) ≤ a :=
          ENNReal.toReal_mono hU_fin (measure_mono (Set.subset_iUnion I j0))
        linarith [(hB j0).1]
      nlinarith
    have hsum_ge : B₀ * Fintype.card ι ≤ ∑ j : ι, volume.real (I j) := by
      calc B₀ * Fintype.card ι = ∑ _j : ι, B₀ := by simp [mul_comm]
        _ ≤ ∑ j : ι, volume.real (I j) := Finset.sum_le_sum fun j _ => (hB j).1
    rw [hint_f_eq] at hCS
    have hdenom_pos : 0 < B₁ * C₁ * Fintype.card ι := by positivity
    have hmul : (B₀ * Fintype.card ι) * (∑ j : ι, volume.real (I j)) ≤
        (B₁ * C₁ * Fintype.card ι) * volume.real U := by
      have h1 : (B₀ * Fintype.card ι) * (∑ j : ι, volume.real (I j)) ≤
          (∑ j : ι, volume.real (I j)) ^ 2 := by
        rw [sq]
        exact mul_le_mul_of_nonneg_right hsum_ge hsum_nn
      have h2 : (∫ x, f x ^ 2 ∂volume) * volume.real U ≤
          (B₁ * C₁ * Fintype.card ι) * volume.real U :=
        mul_le_mul_of_nonneg_right hf2_le hU_nn
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul hdenom_pos.le
    have hL : (B₀ * Fintype.card ι) * (∑ j : ι, volume.real (I j)) / (B₁ * C₁ * Fintype.card ι) =
        B₀ / (B₁ * C₁) * ∑ j : ι, volume.real (I j) := by
      field_simp [hB1_pos.ne', hC1_pos.ne', hcard_pos.ne']
    have hR : (B₁ * C₁ * Fintype.card ι) * volume.real U / (B₁ * C₁ * Fintype.card ι) =
        volume.real U := by
      field_simp [hB1_pos.ne', hC1_pos.ne', hcard_pos.ne']
    linarith

open Classical in
private lemma main_proof :
    (∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (C₀ : ENNReal),
      (∀ j, MeasurableSet (I j)) →
      (∀ x ∈ ⋃ j, I j, ((Finset.univ.filter (fun j => x ∈ I j)).card : ENNReal) ≤ C₀) →
      C₀⁻¹ * ∑ j, volume (I j) ≤ volume (⋃ j, I j)) ∧
    (∀ (m : ℕ) (ι : Type) [Fintype ι] (I : ι → Set (Fin m → ℝ)) (B₀ B₁ C₁ : ℝ),
      (∀ j, MeasurableSet (I j)) →
      (∀ j, B₀ ≤ volume.real (I j) ∧ volume.real (I j) ≤ B₁) →
      ((Finset.univ.filter (fun p : ι × ι => (I p.1 ∩ I p.2).Nonempty)).card : ℝ) ≤
        C₁ * Fintype.card ι →
      B₀ / (B₁ * C₁) * ∑ j, volume.real (I j) ≤ volume.real (⋃ j, I j)) :=
  ⟨part1, part2⟩

end OMA.S_arxiv_2103_15003

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_15003.main := OMA.S_arxiv_2103_15003.main_proof
