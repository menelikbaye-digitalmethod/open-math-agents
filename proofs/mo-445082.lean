import OMAStatements.S_mo_445082

namespace OMA.P_mo_445082

open MeasureTheory Set ProbabilityTheory Filter Topology
open scoped ENNReal
open OMA.S_mo_445082

/-! Part 1: Finite-cell characterization via Levy upward theorem -/

private noncomputable def partFiltration (f : I × I → I) (hf : Measurable f) :
    Filtration ℕ (inferInstance : MeasurableSpace (I × I)) where
  seq n := MeasurableSpace.comap f
    (MeasurableSpace.generateFrom (MeasurableSpace.countablePartition I n))
  mono' := monotone_nat_of_le_succ fun n =>
    MeasurableSpace.comap_mono (MeasurableSpace.generateFrom_countablePartition_le_succ I n)
  le' n := (MeasurableSpace.comap_mono (MeasurableSpace.generateFrom_countablePartition_le I n)).trans
    hf.comap_le

private lemma iSup_partFiltration (f : I × I → I) (hf : Measurable f) :
    (⨆ n, partFiltration f hf n) = MeasurableSpace.comap f inferInstance := by
  change (⨆ n, MeasurableSpace.comap f
    (MeasurableSpace.generateFrom (MeasurableSpace.countablePartition I n))) = _
  rw [← MeasurableSpace.comap_iSup, MeasurableSpace.iSup_generateFrom,
    MeasurableSpace.generateFrom_iUnion_countablePartition]

private lemma cellMass_eq_sum (P : Measure (I × I)) (f : I × I → I) (E : Set (I × I))
    (n : ℕ) (ω : I × I) :
    cellMass P f E n ω =
      ∑ S ∈ (MeasurableSpace.finite_countablePartition I n).toFinset,
        (f ⁻¹' S).indicator (fun _ => P.real (f ⁻¹' S ∩ E) / P.real (f ⁻¹' S)) ω := by
  classical
  let S₀ := MeasurableSpace.countablePartitionSet n (f ω)
  have hS₀_mem : S₀ ∈ (MeasurableSpace.finite_countablePartition I n).toFinset :=
    (MeasurableSpace.finite_countablePartition I n).mem_toFinset.mpr
      (MeasurableSpace.countablePartitionSet_mem n (f ω))
  have hω_mem : ω ∈ f ⁻¹' S₀ := MeasurableSpace.mem_countablePartitionSet n (f ω)
  rw [Finset.sum_eq_single S₀]
  · simp only [Set.indicator_of_mem hω_mem, cellMass, S₀]
  · intro S hS hne
    have hS_part : S ∈ MeasurableSpace.countablePartition I n :=
      (MeasurableSpace.finite_countablePartition I n).mem_toFinset.mp hS
    have hdisj : Disjoint S S₀ :=
      MeasurableSpace.disjoint_countablePartition hS_part
        (MeasurableSpace.countablePartitionSet_mem n (f ω)) hne
    have hnot : ω ∉ f ⁻¹' S := fun h =>
      Set.disjoint_left.mp hdisj h (MeasurableSpace.mem_countablePartitionSet n (f ω))
    simp [Set.indicator_of_notMem hnot]
  · intro hnot
    exact absurd hS₀_mem hnot

private lemma setIntegral_cellMass_atom (P : Measure (I × I)) [IsFiniteMeasure P]
    (f : I × I → I) (hf : Measurable f) (E : Set (I × I)) (hE : MeasurableSet E)
    (n : ℕ) {S : Set I} (hS : S ∈ MeasurableSpace.countablePartition I n) :
    ∫ ω in f ⁻¹' S, cellMass P f E n ω ∂P =
      ∫ ω in f ⁻¹' S, E.indicator (fun _ => (1 : ℝ)) ω ∂P := by
  have hS_meas : MeasurableSet (f ⁻¹' S) := hf (MeasurableSpace.measurableSet_countablePartition n hS)
  have hcongr : EqOn (cellMass P f E n) (fun _ => P.real (f ⁻¹' S ∩ E) / P.real (f ⁻¹' S))
      (f ⁻¹' S) := by
    intro ω hω
    have hset : MeasurableSpace.countablePartitionSet n (f ω) = S :=
      MeasurableSpace.countablePartitionSet_of_mem hS hω
    simp only [cellMass, hset]
  rw [setIntegral_congr_fun hS_meas hcongr, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  by_cases h0 : P.real (f ⁻¹' S) = 0
  · have hP0 : P (f ⁻¹' S) = 0 := by
      have hne : P (f ⁻¹' S) ≠ ∞ := measure_ne_top P _
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hne] using h0
    have hPE0 : P (f ⁻¹' S ∩ E) = 0 := measure_mono_null Set.inter_subset_left hP0
    have hPEr : P.real (f ⁻¹' S ∩ E) = 0 := by simp [Measure.real, hPE0]
    simp [h0, hPEr]
  · exact mul_div_cancel₀ _ h0

private lemma cellMass_ae_eq_condExp (P : Measure (I × I)) [IsFiniteMeasure P]
    (f : I × I → I) (hf : Measurable f) (E : Set (I × I)) (hE : MeasurableSet E) (n : ℕ) :
    cellMass P f E n =ᵐ[P] P⟦E | partFiltration f hf n⟧ := by
  have hE_int : Integrable (E.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE
  have hcm_meas : Measurable[partFiltration f hf n] (cellMass P f E n) := by
    have heq : cellMass P f E n =
        fun ω => ∑ S ∈ (MeasurableSpace.finite_countablePartition I n).toFinset,
          (f ⁻¹' S).indicator (fun _ => P.real (f ⁻¹' S ∩ E) / P.real (f ⁻¹' S)) ω :=
      funext (cellMass_eq_sum P f E n)
    rw [heq]
    refine Finset.measurable_sum _ fun S hS => ?_
    have hS_part : S ∈ MeasurableSpace.countablePartition I n :=
      (MeasurableSpace.finite_countablePartition I n).mem_toFinset.mp hS
    have hS_meas : MeasurableSet[partFiltration f hf n] (f ⁻¹' S) :=
      ⟨S, MeasurableSpace.measurableSet_generateFrom hS_part, rfl⟩
    exact measurable_const.indicator hS_meas
  have hcm_int : Integrable (cellMass P f E n) P := by
    have heq : cellMass P f E n =
        fun ω => ∑ S ∈ (MeasurableSpace.finite_countablePartition I n).toFinset,
          (f ⁻¹' S).indicator (fun _ => P.real (f ⁻¹' S ∩ E) / P.real (f ⁻¹' S)) ω :=
      funext (cellMass_eq_sum P f E n)
    rw [heq]
    refine integrable_finsetSum _ fun S hS => ?_
    have hS_part : S ∈ MeasurableSpace.countablePartition I n :=
      (MeasurableSpace.finite_countablePartition I n).mem_toFinset.mp hS
    exact (integrable_const _).indicator (hf (MeasurableSpace.measurableSet_countablePartition n hS_part))
  refine ae_eq_condExp_of_forall_setIntegral_eq ((partFiltration f hf).le n) hE_int
    (fun _ _ _ => hcm_int.integrableOn) (fun T hT _ => ?_)
    hcm_meas.stronglyMeasurable.aestronglyMeasurable
  rcases hT with ⟨U, hU, rfl⟩
  obtain ⟨K, hKsub, rfl⟩ := (MeasurableSpace.measurableSet_generateFrom_countablePartition_iff n U).mp hU
  have hpre : f ⁻¹' (⋃₀ (↑K : Set (Set I))) = ⋃ S ∈ K, f ⁻¹' S := by
    ext ω
    simp
  rw [hpre]
  have hmeas_K : ∀ S ∈ K, MeasurableSet (f ⁻¹' S) := fun S hS =>
    hf (MeasurableSpace.measurableSet_countablePartition n (hKsub hS))
  have hdisj_K : Set.Pairwise (↑K : Set (Set I)) (Function.onFun Disjoint fun S => f ⁻¹' S) := by
    intro S₁ hS₁ S₂ hS₂ hne
    exact (MeasurableSpace.disjoint_countablePartition (hKsub hS₁) (hKsub hS₂) hne).preimage f
  rw [integral_biUnion_finset K hmeas_K hdisj_K (fun S _ => hcm_int.integrableOn),
    integral_biUnion_finset K hmeas_K hdisj_K (fun S _ => hE_int.integrableOn)]
  refine Finset.sum_congr rfl fun S hS => ?_
  exact setIntegral_cellMass_atom P f hf E hE n (hKsub hS)

private lemma tendsto_ae_cellMass (P : Measure (I × I)) [IsFiniteMeasure P]
    (f : I × I → I) (hf : Measurable f) (E : Set (I × I)) (hE : MeasurableSet E) :
    ∀ᵐ ω ∂P, Tendsto (fun n => cellMass P f E n ω) atTop
      (𝓝 ((P⟦E | MeasurableSpace.comap f inferInstance⟧) ω)) := by
  have heq : ∀ᵐ ω ∂P, ∀ n, cellMass P f E n ω = (P⟦E | partFiltration f hf n⟧) ω :=
    ae_all_iff.mpr fun n => cellMass_ae_eq_condExp P f hf E hE n
  have hlevy := MeasureTheory.tendsto_ae_condExp (ℱ := partFiltration f hf) (μ := P)
    (E.indicator fun _ => (1 : ℝ))
  rw [iSup_partFiltration f hf] at hlevy
  filter_upwards [heq, hlevy] with ω hω ht
  exact ht.congr fun n => (hω n).symm

theorem condIndepFun_iff_cellTest (f : I × I → I) (hf : Measurable f)
    (μ ν : Measure I) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    CondIndepFun (MeasurableSpace.comap f inferInstance) hf.comap_le
      (Prod.fst : I × I → I) Prod.snd (μ.prod ν) ↔ cellTest μ ν f := by
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd]
  constructor
  · intro h A B hA hB
    have hAB := h A B hA hB
    have hprod : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := by ext ⟨x, y⟩; rfl
    rw [hprod] at hAB
    have h1 := tendsto_ae_cellMass (μ.prod ν) f hf (A ×ˢ B) (hA.prod hB)
    have h2 := tendsto_ae_cellMass (μ.prod ν) f hf (Prod.fst ⁻¹' A) (measurable_fst hA)
    have h3 := tendsto_ae_cellMass (μ.prod ν) f hf (Prod.snd ⁻¹' B) (measurable_snd hB)
    filter_upwards [hAB, h1, h2, h3] with ω hω ht1 ht2 ht3
    have hsub := ht1.sub (ht2.mul ht3)
    simpa [hω] using hsub
  · intro h A B hA hB
    have htest := h A B hA hB
    have h1 := tendsto_ae_cellMass (μ.prod ν) f hf (A ×ˢ B) (hA.prod hB)
    have h2 := tendsto_ae_cellMass (μ.prod ν) f hf (Prod.fst ⁻¹' A) (measurable_fst hA)
    have h3 := tendsto_ae_cellMass (μ.prod ν) f hf (Prod.snd ⁻¹' B) (measurable_snd hB)
    have hprod : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := by ext ⟨x, y⟩; rfl
    rw [hprod]
    filter_upwards [htest, h1, h2, h3] with ω ht0 ht1 ht2 ht3
    have hsub := ht1.sub (ht2.mul ht3)
    have hzero : ((μ.prod ν)⟦A ×ˢ B | MeasurableSpace.comap f inferInstance⟧) ω -
        ((μ.prod ν)⟦Prod.fst ⁻¹' A | MeasurableSpace.comap f inferInstance⟧) ω *
        ((μ.prod ν)⟦Prod.snd ⁻¹' B | MeasurableSpace.comap f inferInstance⟧) ω = 0 :=
      tendsto_nhds_unique hsub ht0
    exact sub_eq_zero.mp hzero

/-! Part 2: Necessity of rectangular Borel fibres -/

private lemma stronglyMeasurable_comap_eq_of_eq {α β : Type*}
    [MeasurableSpace α] [MeasurableSpace β] {f : α → β} {g : α → ℝ}
    (hg : StronglyMeasurable[MeasurableSpace.comap f inferInstance] g)
    {x y : α} (hxy : f x = f y) : g x = g y := by
  have hpre : MeasurableSet[MeasurableSpace.comap f inferInstance] (g ⁻¹' {g x}) :=
    hg.measurable (measurableSet_singleton (g x))
  rcases hpre with ⟨S, _, hS⟩
  have hx : f x ∈ S := by
    have : x ∈ f ⁻¹' S := by rw [hS]; exact rfl
    exact this
  have hy : y ∈ g ⁻¹' {g x} := by
    rw [← hS]
    show f y ∈ S
    rwa [← hxy]
  exact hy.symm

private lemma fiber_rect_mem (f : I × I → I) (hf : Measurable f)
    (hpres : preserves f hf) {z : I} {x₁ y₁ x₂ y₂ : I}
    (h₁ : f (x₁, y₁) = z) (h₂ : f (x₂, y₂) = z) : f (x₁, y₂) = z := by
  let μ : Measure I := (2⁻¹ : ℝ≥0∞) • Measure.dirac x₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac x₂
  let ν : Measure I := (2⁻¹ : ℝ≥0∞) • Measure.dirac y₁ + (2⁻¹ : ℝ≥0∞) • Measure.dirac y₂
  have : IsProbabilityMeasure μ := ⟨by simp [μ, ENNReal.inv_two_add_inv_two]⟩
  have : IsProbabilityMeasure ν := ⟨by simp [ν, ENNReal.inv_two_add_inv_two]⟩
  let P := μ.prod ν
  let F : Set (I × I) := f ⁻¹' {z}
  have hF_mF : MeasurableSet[MeasurableSpace.comap f inferInstance] F :=
    ⟨{z}, measurableSet_singleton z, rfl⟩
  have hF_meas : MeasurableSet F := hf.comap_le _ hF_mF
  have hμx₁ : (2⁻¹ : ℝ≥0∞) ≤ μ {x₁} := by
    calc (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * Measure.dirac x₁ {x₁} := by simp
      _ ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac x₁ {x₁} + (2⁻¹ : ℝ≥0∞) * Measure.dirac x₂ {x₁} := le_self_add
      _ = μ {x₁} := by simp [μ]
  have hνy₁ : (2⁻¹ : ℝ≥0∞) ≤ ν {y₁} := by
    calc (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * Measure.dirac y₁ {y₁} := by simp
      _ ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac y₁ {y₁} + (2⁻¹ : ℝ≥0∞) * Measure.dirac y₂ {y₁} := le_self_add
      _ = ν {y₁} := by simp [ν]
  have hμx₂ : (2⁻¹ : ℝ≥0∞) ≤ μ {x₂} := by
    calc (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * Measure.dirac x₂ {x₂} := by simp
      _ ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac x₁ {x₂} + (2⁻¹ : ℝ≥0∞) * Measure.dirac x₂ {x₂} := le_add_self
      _ = μ {x₂} := by simp [μ]
  have hνy₂ : (2⁻¹ : ℝ≥0∞) ≤ ν {y₂} := by
    calc (2⁻¹ : ℝ≥0∞) = (2⁻¹ : ℝ≥0∞) * Measure.dirac y₂ {y₂} := by simp
      _ ≤ (2⁻¹ : ℝ≥0∞) * Measure.dirac y₁ {y₂} + (2⁻¹ : ℝ≥0∞) * Measure.dirac y₂ {y₂} := le_add_self
      _ = ν {y₂} := by simp [ν]
  have hP_pos : ∀ {a b : I}, (2⁻¹ : ℝ≥0∞) ≤ μ {a} → (2⁻¹ : ℝ≥0∞) ≤ ν {b} →
      0 < P {(a, b)} := by
    intro a b ha hb
    have hs : ({(a, b)} : Set (I × I)) = {a} ×ˢ {b} := by ext p; simp [Prod.ext_iff]
    rw [hs, Measure.prod_prod]
    have hmul : (2⁻¹ : ℝ≥0∞) * 2⁻¹ ≤ μ {a} * ν {b} := mul_le_mul' ha hb
    have hpos : (0 : ℝ≥0∞) < 2⁻¹ * 2⁻¹ :=
      ENNReal.mul_pos (ENNReal.inv_ne_zero.mpr (by norm_num))
        (ENNReal.inv_ne_zero.mpr (by norm_num))
    exact hpos.trans_le hmul
  have hP11 : 0 < P {(x₁, y₁)} := hP_pos hμx₁ hνy₁
  have hP22 : 0 < P {(x₂, y₂)} := hP_pos hμx₂ hνy₂
  have hci := (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd).mp
    (hpres μ ν) {x₁} {y₂} (measurableSet_singleton x₁) (measurableSet_singleton y₂)
  have hpt : (P⟦Prod.fst ⁻¹' {x₁} ∩ Prod.snd ⁻¹' {y₂} | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁) =
      (P⟦Prod.fst ⁻¹' {x₁} | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁) *
      (P⟦Prod.snd ⁻¹' {y₂} | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁) := by
    by_contra hne
    have hsub : ({(x₁, y₁)} : Set (I × I)) ⊆
        {ω | (P⟦Prod.fst ⁻¹' {x₁} ∩ Prod.snd ⁻¹' {y₂} | MeasurableSpace.comap f inferInstance⟧) ω ≠
          (P⟦Prod.fst ⁻¹' {x₁} | MeasurableSpace.comap f inferInstance⟧) ω *
          (P⟦Prod.snd ⁻¹' {y₂} | MeasurableSpace.comap f inferInstance⟧) ω} := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      simpa [hω] using hne
    have hzero : P {(x₁, y₁)} = 0 := measure_mono_null hsub (ae_iff.mp hci)
    exact hP11.ne' hzero
  have hfiber_int : ∀ (E : Set (I × I)), MeasurableSet E →
      P.real F * (P⟦E | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁) = P.real (F ∩ E) := by
    intro E hE
    have hconst : EqOn (P⟦E | MeasurableSpace.comap f inferInstance⟧)
        (fun _ => (P⟦E | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁)) F := by
      intro ω hω
      exact stronglyMeasurable_comap_eq_of_eq stronglyMeasurable_condExp
        ((Set.mem_preimage.mp hω).trans h₁.symm)
    have hint1 : ∫ ω in F, (P⟦E | MeasurableSpace.comap f inferInstance⟧) ω ∂P =
        P.real F * (P⟦E | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁) := by
      rw [setIntegral_congr_fun hF_meas hconst, setIntegral_const, smul_eq_mul]
    have hint2 : ∫ ω in F, (P⟦E | MeasurableSpace.comap f inferInstance⟧) ω ∂P =
        P.real (F ∩ E) := by
      rw [setIntegral_condExp hf.comap_le ((integrable_const (1 : ℝ)).indicator hE) hF_mF,
        setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
    exact hint1.symm.trans hint2
  have hPF_pos : 0 < P.real F := by
    have hsub : ({(x₁, y₁)} : Set (I × I)) ⊆ F := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      simpa [F, hω] using h₁
    have hgt : 0 < P F := hP11.trans_le (measure_mono hsub)
    exact ENNReal.toReal_pos hgt.ne' (measure_ne_top P F)
  have h1_eq := hfiber_int (Prod.fst ⁻¹' {x₁}) (measurable_fst (measurableSet_singleton x₁))
  have h2_eq := hfiber_int (Prod.snd ⁻¹' {y₂}) (measurable_snd (measurableSet_singleton y₂))
  have h12_eq := hfiber_int (Prod.fst ⁻¹' {x₁} ∩ Prod.snd ⁻¹' {y₂})
    ((measurable_fst (measurableSet_singleton x₁)).inter (measurable_snd (measurableSet_singleton y₂)))
  have h1_pos : 0 < (P⟦Prod.fst ⁻¹' {x₁} | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁) := by
    have hsub : ({(x₁, y₁)} : Set (I × I)) ⊆ F ∩ Prod.fst ⁻¹' {x₁} := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      exact ⟨h₁, rfl⟩
    have hgt : 0 < P.real (F ∩ Prod.fst ⁻¹' {x₁}) :=
      ENNReal.toReal_pos (hP11.trans_le (measure_mono hsub)).ne' (measure_ne_top P _)
    nlinarith
  have h2_pos : 0 < (P⟦Prod.snd ⁻¹' {y₂} | MeasurableSpace.comap f inferInstance⟧) (x₁, y₁) := by
    have hsub : ({(x₂, y₂)} : Set (I × I)) ⊆ F ∩ Prod.snd ⁻¹' {y₂} := by
      intro ω hω
      simp only [Set.mem_singleton_iff] at hω
      subst hω
      exact ⟨h₂, rfl⟩
    have hgt : 0 < P.real (F ∩ Prod.snd ⁻¹' {y₂}) :=
      ENNReal.toReal_pos (hP22.trans_le (measure_mono hsub)).ne' (measure_ne_top P _)
    nlinarith
  have h12_pos : 0 < P.real (F ∩ (Prod.fst ⁻¹' {x₁} ∩ Prod.snd ⁻¹' {y₂})) := by
    rw [← h12_eq, hpt]
    exact mul_pos hPF_pos (mul_pos h1_pos h2_pos)
  have hne_empty : (F ∩ (Prod.fst ⁻¹' {x₁} ∩ Prod.snd ⁻¹' {y₂})).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at h12_pos
  rcases hne_empty with ⟨⟨a, b⟩, hF_ab, ha, hb⟩
  simp only [F, Set.mem_preimage, Set.mem_singleton_iff] at hF_ab ha hb
  simpa [ha, hb] using hF_ab

theorem rectangular_of_preserves (f : I × I → I) (hf : Measurable f)
    (hpres : preserves f hf) : rectangular f := by
  intro z
  rcases (f ⁻¹' {z}).eq_empty_or_nonempty with hempty | ⟨⟨x₀, y₀⟩, h₀⟩
  · exact ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, by simp [hempty]⟩
  · have h₀' : f (x₀, y₀) = z := h₀
    refine ⟨(fun x => (x, y₀)) ⁻¹' (f ⁻¹' {z}), (fun y => (x₀, y)) ⁻¹' (f ⁻¹' {z}),
      ?_, ?_, ?_⟩
    · exact (measurable_id.prodMk measurable_const) (hf (measurableSet_singleton z))
    · exact (measurable_const.prodMk measurable_id) (hf (measurableSet_singleton z))
    · ext ⟨x, y⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      constructor
      · intro hxy
        exact ⟨fiber_rect_mem f hf hpres hxy h₀', fiber_rect_mem f hf hpres h₀' hxy⟩
      · rintro ⟨hx, hy⟩
        exact fiber_rect_mem f hf hpres hx hy

/-! Part 3: Characterization for maps of countable image -/

private lemma measurable_of_support_subset_countable {α : Type*}
    [MeasurableSpace α] [MeasurableSingletonClass α] {h : α → ℝ} {R : Set α}
    (hR : R.Countable) (hsupp : ∀ x, x ∉ R → h x = 0) : Measurable h := by
  intro s _
  by_cases h0 : (0 : ℝ) ∈ s
  · have hsub : (h ⁻¹' s)ᶜ ⊆ R := by
      intro x hx
      by_contra hxR
      exact hx (by simp [hsupp x hxR, h0])
    have hc : MeasurableSet (h ⁻¹' s)ᶜ := (hR.mono hsub).measurableSet
    simpa using hc.compl
  · have hsub : h ⁻¹' s ⊆ R := by
      intro x hx
      by_contra hxR
      exact h0 (by simpa [hsupp x hxR] using hx)
    exact (hR.mono hsub).measurableSet

private lemma fiberMass_ae_eq_condExp (P : Measure (I × I)) [IsFiniteMeasure P]
    (f : I × I → I) (hf : Measurable f) (hrc : (range f).Countable)
    (E : Set (I × I)) (hE : MeasurableSet E) :
    (fun ω => P.real (f ⁻¹' {f ω} ∩ E) / P.real (f ⁻¹' {f ω})) =ᵐ[P]
      P⟦E | MeasurableSpace.comap f inferInstance⟧ := by
  let hfun : I → ℝ := fun z => P.real (f ⁻¹' {z} ∩ E) / P.real (f ⁻¹' {z})
  have hsupp : ∀ z, z ∉ range f → hfun z = 0 := by
    intro z hz
    have hempty : f ⁻¹' {z} = ∅ := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_empty_iff_false, iff_false]
      exact fun h => hz ⟨ω, h⟩
    simp [hfun, hempty]
  have hh_meas : Measurable hfun := measurable_of_support_subset_countable hrc hsupp
  have hg_meas : Measurable[MeasurableSpace.comap f inferInstance] (hfun ∘ f) := by
    intro s hs
    exact ⟨hfun ⁻¹' s, hh_meas hs, rfl⟩
  have hbound : ∀ ω, ‖(hfun ∘ f) ω‖ ≤ 1 := by
    intro ω
    have hnn : 0 ≤ P.real (f ⁻¹' {f ω} ∩ E) / P.real (f ⁻¹' {f ω}) :=
      div_nonneg measureReal_nonneg measureReal_nonneg
    have hle : P.real (f ⁻¹' {f ω} ∩ E) / P.real (f ⁻¹' {f ω}) ≤ 1 := by
      by_cases h0 : P.real (f ⁻¹' {f ω}) = 0
      · simp [h0]
      · rw [div_le_one (lt_of_le_of_ne measureReal_nonneg (Ne.symm h0))]
        exact measureReal_mono Set.inter_subset_left
    rw [Function.comp_apply, Real.norm_of_nonneg hnn]
    exact hle
  have hg_int : Integrable (hfun ∘ f) P :=
    Integrable.of_bound (hg_meas.mono hf.comap_le le_rfl).aestronglyMeasurable 1
      (Filter.Eventually.of_forall hbound)
  have hE_int : Integrable (E.indicator fun _ => (1 : ℝ)) P :=
    (integrable_const (1 : ℝ)).indicator hE
  refine ae_eq_condExp_of_forall_setIntegral_eq hf.comap_le hE_int
    (fun _ _ _ => hg_int.integrableOn) (fun T hT _ => ?_)
    hg_meas.stronglyMeasurable.aestronglyMeasurable
  rcases hT with ⟨U, _, rfl⟩
  let ι := ↥(U ∩ range f)
  have : Countable ι := (hrc.mono Set.inter_subset_right).to_subtype
  have hunion : f ⁻¹' U = ⋃ z : ι, f ⁻¹' {z.1} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff, ι]
    constructor
    · intro hω
      exact ⟨⟨f ω, hω, ω, rfl⟩, rfl⟩
    · rintro ⟨⟨z, hzU, _⟩, rfl⟩
      exact hzU
  have hmeas_z : ∀ z : ι, MeasurableSet (f ⁻¹' {z.1}) := fun z =>
    hf (measurableSet_singleton z.1)
  have hdisj_z : Pairwise (Function.onFun Disjoint fun z : ι => f ⁻¹' {z.1}) := by
    intro z₁ z₂ hne
    refine Set.disjoint_left.mpr fun ω h₁ h₂ => hne ?_
    exact Subtype.ext ((Set.mem_singleton_iff.mp h₁).symm.trans (Set.mem_singleton_iff.mp h₂))
  rw [hunion]
  change ∫ x in ⋃ z : ι, f ⁻¹' {z.1}, (hfun ∘ f) x ∂P = _
  rw [integral_iUnion hmeas_z hdisj_z hg_int.integrableOn,
    integral_iUnion hmeas_z hdisj_z hE_int.integrableOn]
  refine tsum_congr fun z => ?_
  have hcongr : EqOn (hfun ∘ f) (fun _ => hfun z.1) (f ⁻¹' {z.1}) := by
    intro ω hω
    simp only [Function.comp_apply, Set.mem_preimage, Set.mem_singleton_iff] at hω ⊢
    rw [hω]
  rw [setIntegral_congr_fun (hmeas_z z) hcongr, setIntegral_const, smul_eq_mul,
    setIntegral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  by_cases h0 : P.real (f ⁻¹' {z.1}) = 0
  · have hP0 : P (f ⁻¹' {z.1}) = 0 := by
      have hne : P (f ⁻¹' {z.1}) ≠ ∞ := measure_ne_top P _
      simpa [Measure.real, ENNReal.toReal_eq_zero_iff, hne] using h0
    have hPE0 : P (f ⁻¹' {z.1} ∩ E) = 0 := measure_mono_null Set.inter_subset_left hP0
    have hPEr : P.real (f ⁻¹' {z.1} ∩ E) = 0 := by simp [Measure.real, hPE0]
    simp [hfun, h0, hPEr]
  · exact mul_div_cancel₀ _ h0

theorem rectangular_iff_preserves_of_countable (f : I × I → I) (hf : Measurable f)
    (hrc : (range f).Countable) : rectangular f ↔ preserves f hf := by
  refine ⟨fun hrect μ ν _ _ => ?_, rectangular_of_preserves f hf⟩
  rw [condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd]
  intro A B hA hB
  let P := μ.prod ν
  have hprod : Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' B = A ×ˢ B := by ext ⟨x, y⟩; rfl
  rw [hprod]
  have h1 := fiberMass_ae_eq_condExp P f hf hrc (A ×ˢ B) (hA.prod hB)
  have h2 := fiberMass_ae_eq_condExp P f hf hrc (Prod.fst ⁻¹' A) (measurable_fst hA)
  have h3 := fiberMass_ae_eq_condExp P f hf hrc (Prod.snd ⁻¹' B) (measurable_snd hB)
  filter_upwards [h1, h2, h3] with ω hω1 hω2 hω3
  rw [← hω1, ← hω2, ← hω3]
  obtain ⟨Az, Bz, _, _, hF⟩ := hrect (f ω)
  have hF_AB : f ⁻¹' {f ω} ∩ (A ×ˢ B) = (Az ∩ A) ×ˢ (Bz ∩ B) := by
    rw [hF, Set.prod_inter_prod]
  have hF_A : f ⁻¹' {f ω} ∩ (Prod.fst ⁻¹' A) = (Az ∩ A) ×ˢ Bz := by
    rw [hF]
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage]
    tauto
  have hF_B : f ⁻¹' {f ω} ∩ (Prod.snd ⁻¹' B) = Az ×ˢ (Bz ∩ B) := by
    rw [hF]
    ext ⟨x, y⟩
    simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_preimage]
    tauto
  have hreal_prod : ∀ (X Y : Set I), P.real (X ×ˢ Y) = μ.real X * ν.real Y := by
    intro X Y
    simp [P, Measure.real, Measure.prod_prod, ENNReal.toReal_mul]
  rw [hF_AB, hF_A, hF_B, hF, hreal_prod, hreal_prod, hreal_prod, hreal_prod]
  by_cases hμ0 : μ.real Az = 0
  · simp [hμ0]
  by_cases hν0 : ν.real Bz = 0
  · simp [hν0]
  field_simp [hμ0, hν0]

/-! Part 4: Counterexample with rectangular Borel fibres under uniform inputs -/

private noncomputable def ceSquash (t : ℝ) : ℝ := t / (4 * (1 + |t|))

private lemma ceSquash_abs_lt (t : ℝ) : |ceSquash t| < 1 / 4 := by
  have hden : 0 < 4 * (1 + |t|) := by positivity
  have hnum : |t| < 1 + |t| := by linarith
  rw [ceSquash, abs_div, abs_of_pos hden, div_lt_iff₀ hden]
  linarith

private lemma ceSquash_bounds (t : ℝ) : -(1 / 4 : ℝ) < ceSquash t ∧ ceSquash t < 1 / 4 :=
  abs_lt.mp (ceSquash_abs_lt t)

private lemma ceSquash_injective : Function.Injective ceSquash := by
  intro t₁ t₂ h
  have hd1 : (0 : ℝ) < 4 * (1 + |t₁|) := by positivity
  have hd2 : (0 : ℝ) < 4 * (1 + |t₂|) := by positivity
  have hmul : t₁ * (4 * (1 + |t₂|)) = t₂ * (4 * (1 + |t₁|)) := by
    have := congrArg (fun x => x * (4 * (1 + |t₁|)) * (4 * (1 + |t₂|))) h
    dsimp [ceSquash] at this
    field_simp [hd1.ne', hd2.ne'] at this
    linarith
  have hmul' : t₁ * (1 + |t₂|) = t₂ * (1 + |t₁|) := by linarith
  rcases le_or_gt 0 t₁ with h1 | h1 <;> rcases le_or_gt 0 t₂ with h2 | h2
  · rw [abs_of_nonneg h1, abs_of_nonneg h2] at hmul'
    linarith
  · have hl : 0 ≤ t₁ * (1 + |t₂|) := by positivity
    have hr : t₂ * (1 + |t₁|) < 0 := mul_neg_of_neg_of_pos h2 (by positivity)
    linarith
  · have hl : t₁ * (1 + |t₂|) < 0 := mul_neg_of_neg_of_pos h1 (by positivity)
    have hr : 0 ≤ t₂ * (1 + |t₁|) := by positivity
    linarith
  · rw [abs_of_neg h1, abs_of_neg h2] at hmul'
    linarith

private lemma ceSquash_measurable : Measurable ceSquash :=
  measurable_id.div ((measurable_const.add continuous_abs.measurable).const_mul 4)

private lemma not_countable_real_type : ¬ Countable ℝ := fun _ =>
  Cardinal.not_countable_real (Set.to_countable _)

private lemma not_countable_real_prod_real : ¬ Countable (ℝ × ℝ) := fun _ =>
  not_countable_real_type (Function.Injective.countable (f := fun x : ℝ => (x, x))
    (fun _ _ hxy => (Prod.mk.inj hxy).1))

private lemma not_countable_I_prod_I : ¬ Countable (I × I) := by
  intro _
  have hcI : Countable I := Function.Injective.countable (f := fun x : I => (x, x))
    (fun _ _ hxy => (Prod.mk.inj hxy).1)
  have hinj : Function.Injective (fun t : ℝ =>
      (⟨1 / 4 + ceSquash t, ⟨by linarith [(ceSquash_bounds t).1],
        by linarith [(ceSquash_bounds t).2]⟩⟩ : I)) := by
    intro t₁ t₂ h
    have hval : 1 / 4 + ceSquash t₁ = 1 / 4 + ceSquash t₂ := congrArg Subtype.val h
    exact ceSquash_injective (by linarith)
  exact not_countable_real_type (Function.Injective.countable hinj)

private noncomputable def ceEmbLeft : ℝ × ℝ → I := fun p =>
  let t := PolishSpace.measurableEquivOfNotCountable not_countable_real_prod_real
    not_countable_real_type p
  ⟨1 / 4 + ceSquash t, ⟨by linarith [(ceSquash_bounds t).1],
    by linarith [(ceSquash_bounds t).2]⟩⟩

private noncomputable def ceEmbRight : I × I → I := fun p =>
  let t := PolishSpace.measurableEquivOfNotCountable not_countable_I_prod_I
    not_countable_real_type p
  ⟨3 / 4 + ceSquash t, ⟨by linarith [(ceSquash_bounds t).1],
    by linarith [(ceSquash_bounds t).2]⟩⟩

private lemma ceEmbLeft_lt_half (p : ℝ × ℝ) : (ceEmbLeft p : ℝ) < 1 / 2 := by
  dsimp [ceEmbLeft]
  linarith [(ceSquash_bounds
    (PolishSpace.measurableEquivOfNotCountable not_countable_real_prod_real
      not_countable_real_type p)).2]

private lemma half_lt_ceEmbRight (p : I × I) : (1 / 2 : ℝ) < (ceEmbRight p : ℝ) := by
  dsimp [ceEmbRight]
  linarith [(ceSquash_bounds
    (PolishSpace.measurableEquivOfNotCountable not_countable_I_prod_I
      not_countable_real_type p)).1]

private lemma ceEmbLeft_injective : Function.Injective ceEmbLeft := by
  intro p₁ p₂ h
  have hval : 1 / 4 + ceSquash (PolishSpace.measurableEquivOfNotCountable
      not_countable_real_prod_real not_countable_real_type p₁) =
    1 / 4 + ceSquash (PolishSpace.measurableEquivOfNotCountable
      not_countable_real_prod_real not_countable_real_type p₂) := congrArg Subtype.val h
  exact (PolishSpace.measurableEquivOfNotCountable not_countable_real_prod_real
    not_countable_real_type).injective (ceSquash_injective (by linarith))

private lemma ceEmbRight_injective : Function.Injective ceEmbRight := by
  intro p₁ p₂ h
  have hval : 3 / 4 + ceSquash (PolishSpace.measurableEquivOfNotCountable
      not_countable_I_prod_I not_countable_real_type p₁) =
    3 / 4 + ceSquash (PolishSpace.measurableEquivOfNotCountable
      not_countable_I_prod_I not_countable_real_type p₂) := congrArg Subtype.val h
  exact (PolishSpace.measurableEquivOfNotCountable not_countable_I_prod_I
    not_countable_real_type).injective (ceSquash_injective (by linarith))

private lemma ceEmbLeft_measurable : Measurable ceEmbLeft := by
  refine Measurable.subtype_mk ?_
  exact measurable_const.add (ceSquash_measurable.comp
    (PolishSpace.measurableEquivOfNotCountable not_countable_real_prod_real
      not_countable_real_type).measurable)

private lemma ceEmbRight_measurable : Measurable ceEmbRight := by
  refine Measurable.subtype_mk ?_
  exact measurable_const.add (ceSquash_measurable.comp
    (PolishSpace.measurableEquivOfNotCountable not_countable_I_prod_I
      not_countable_real_type).measurable)

private def ceU : Set (ℝ × ℝ) := Set.Ioo (0 : ℝ) (1 / 8) ×ˢ Set.Ioo (0 : ℝ) (1 / 8)

private def ceG00 (p : I × I) : ℝ × ℝ := (p.1.1, p.2.1)
private noncomputable def ceG01 (p : I × I) : ℝ × ℝ := (p.1.1, (p.2.1 - 1 / 2 - p.1.1) / 2)
private noncomputable def ceG10 (p : I × I) : ℝ × ℝ := (p.1.1 - 1 / 2 - p.2.1, p.2.1)
private noncomputable def ceG11 (p : I × I) : ℝ × ℝ := (2 * p.1.1 - p.2.1 - 1 / 2, p.2.1 - p.1.1)

private def ceT00 (q : ℝ × ℝ) : ℝ × ℝ := (q.1, q.2)
private noncomputable def ceT01 (q : ℝ × ℝ) : ℝ × ℝ := (q.1, 1 / 2 + q.1 + 2 * q.2)
private noncomputable def ceT10 (q : ℝ × ℝ) : ℝ × ℝ := (1 / 2 + q.1 + q.2, q.2)
private noncomputable def ceT11 (q : ℝ × ℝ) : ℝ × ℝ := (1 / 2 + q.1 + q.2, 1 / 2 + q.1 + 2 * q.2)

private def ceR00 : Set (I × I) := {p | p.1.1 < 1 / 2 ∧ p.2.1 < 1 / 2 ∧ ceG00 p ∈ ceU}
private def ceR01 : Set (I × I) := {p | p.1.1 < 1 / 2 ∧ 1 / 2 ≤ p.2.1 ∧ ceG01 p ∈ ceU}
private def ceR10 : Set (I × I) := {p | 1 / 2 ≤ p.1.1 ∧ p.2.1 < 1 / 2 ∧ ceG10 p ∈ ceU}
private def ceR11 : Set (I × I) := {p | 1 / 2 ≤ p.1.1 ∧ 1 / 2 ≤ p.2.1 ∧ ceG11 p ∈ ceU}

private def ceS : Set (I × I) := ceR00 ∪ ceR01 ∪ ceR10 ∪ ceR11

private lemma ceU_measurable : MeasurableSet ceU :=
  measurableSet_Ioo.prod measurableSet_Ioo

private lemma ceG00_measurable : Measurable ceG00 :=
  (measurable_subtype_coe.comp measurable_fst).prodMk (measurable_subtype_coe.comp measurable_snd)

private lemma ceG01_measurable : Measurable ceG01 := by
  have hx : Measurable fun p : I × I => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable fun p : I × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  exact hx.prodMk (((hy.sub measurable_const).sub hx).div_const 2)

private lemma ceG10_measurable : Measurable ceG10 := by
  have hx : Measurable fun p : I × I => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable fun p : I × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  exact ((hx.sub measurable_const).sub hy).prodMk hy

private lemma ceG11_measurable : Measurable ceG11 := by
  have hx : Measurable fun p : I × I => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable fun p : I × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  exact (((hx.const_mul 2).sub hy).sub measurable_const).prodMk (hy.sub hx)

private lemma ceR00_measurable : MeasurableSet ceR00 := by
  have hx : Measurable fun p : I × I => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable fun p : I × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  exact (hx measurableSet_Iio).inter ((hy measurableSet_Iio).inter (ceG00_measurable ceU_measurable))

private lemma ceR01_measurable : MeasurableSet ceR01 := by
  have hx : Measurable fun p : I × I => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable fun p : I × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  exact (hx measurableSet_Iio).inter ((hy measurableSet_Ici).inter (ceG01_measurable ceU_measurable))

private lemma ceR10_measurable : MeasurableSet ceR10 := by
  have hx : Measurable fun p : I × I => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable fun p : I × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  exact (hx measurableSet_Ici).inter ((hy measurableSet_Iio).inter (ceG10_measurable ceU_measurable))

private lemma ceR11_measurable : MeasurableSet ceR11 := by
  have hx : Measurable fun p : I × I => (p.1 : ℝ) := measurable_subtype_coe.comp measurable_fst
  have hy : Measurable fun p : I × I => (p.2 : ℝ) := measurable_subtype_coe.comp measurable_snd
  exact (hx measurableSet_Ici).inter ((hy measurableSet_Ici).inter (ceG11_measurable ceU_measurable))

private noncomputable def ceF (p : I × I) : I := by
  classical
  exact if p ∈ ceR00 then ceEmbLeft (ceG00 p)
    else if p ∈ ceR01 then ceEmbLeft (ceG01 p)
    else if p ∈ ceR10 then ceEmbLeft (ceG10 p)
    else if p ∈ ceR11 then ceEmbLeft (ceG11 p)
    else ceEmbRight p

private lemma ceF_measurable : Measurable ceF := by
  classical
  unfold ceF
  exact (ceEmbLeft_measurable.comp ceG00_measurable).ite ceR00_measurable
    ((ceEmbLeft_measurable.comp ceG01_measurable).ite ceR01_measurable
      ((ceEmbLeft_measurable.comp ceG10_measurable).ite ceR10_measurable
        ((ceEmbLeft_measurable.comp ceG11_measurable).ite ceR11_measurable ceEmbRight_measurable)))

private lemma ceR_disj00_01 : Disjoint ceR00 ceR01 :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2.1 h1.2.1

private lemma ceR_disj00_10 : Disjoint ceR00 ceR10 :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.1

private lemma ceR_disj00_11 : Disjoint ceR00 ceR11 :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.1

private lemma ceR_disj01_10 : Disjoint ceR01 ceR10 :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.1

private lemma ceR_disj01_11 : Disjoint ceR01 ceR11 :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.1 h1.1

private lemma ceR_disj10_11 : Disjoint ceR10 ceR11 :=
  Set.disjoint_left.mpr fun _ h1 h2 => not_lt_of_ge h2.2.1 h1.2.1

private lemma ceF_on_R00 {p : I × I} (hp : p ∈ ceR00) : ceF p = ceEmbLeft (ceG00 p) := by
  classical simp [ceF, hp]

private lemma ceF_on_R01 {p : I × I} (hp : p ∈ ceR01) : ceF p = ceEmbLeft (ceG01 p) := by
  classical
  have h00 : p ∉ ceR00 := Set.disjoint_right.mp ceR_disj00_01 hp
  simp [ceF, h00, hp]

private lemma ceF_on_R10 {p : I × I} (hp : p ∈ ceR10) : ceF p = ceEmbLeft (ceG10 p) := by
  classical
  have h00 : p ∉ ceR00 := Set.disjoint_right.mp ceR_disj00_10 hp
  have h01 : p ∉ ceR01 := Set.disjoint_right.mp ceR_disj01_10 hp
  simp [ceF, h00, h01, hp]

private lemma ceF_on_R11 {p : I × I} (hp : p ∈ ceR11) : ceF p = ceEmbLeft (ceG11 p) := by
  classical
  have h00 : p ∉ ceR00 := Set.disjoint_right.mp ceR_disj00_11 hp
  have h01 : p ∉ ceR01 := Set.disjoint_right.mp ceR_disj01_11 hp
  have h10 : p ∉ ceR10 := Set.disjoint_right.mp ceR_disj10_11 hp
  simp [ceF, h00, h01, h10, hp]

private lemma ceF_not_S {p : I × I} (hp : p ∉ ceS) : ceF p = ceEmbRight p := by
  classical
  simp only [ceS, Set.mem_union, not_or] at hp
  simp [ceF, hp.1.1.1, hp.1.1.2, hp.1.2, hp.2]

private lemma ceS_eq_preimage : ceS = ceF ⁻¹' {z : I | (z : ℝ) < 1 / 2} := by
  ext p
  simp only [Set.mem_preimage, Set.mem_ofPred_eq]
  by_cases hp : p ∈ ceS
  · refine ⟨fun _ => ?_, fun _ => hp⟩
    rcases hp with ((h | h) | h) | h
    · rw [ceF_on_R00 h]; exact ceEmbLeft_lt_half _
    · rw [ceF_on_R01 h]; exact ceEmbLeft_lt_half _
    · rw [ceF_on_R10 h]; exact ceEmbLeft_lt_half _
    · rw [ceF_on_R11 h]; exact ceEmbLeft_lt_half _
  · refine ⟨fun h => absurd h hp, fun hlt => ?_⟩
    rw [ceF_not_S hp] at hlt
    exact absurd hlt (not_lt_of_gt (half_lt_ceEmbRight p))

private lemma ceF_rectangular : rectangular ceF := by
  intro z
  by_cases hz : (z : ℝ) < 1 / 2
  · by_cases hex : ∃ q ∈ ceU, ceEmbLeft q = z
    · rcases hex with ⟨⟨u, v⟩, ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩, hqz⟩
      let x₀ : I := ⟨u, ⟨hu0.le, by linarith⟩⟩
      let x₁ : I := ⟨1 / 2 + u + v, ⟨by linarith, by linarith⟩⟩
      let y₀ : I := ⟨v, ⟨hv0.le, by linarith⟩⟩
      let y₁ : I := ⟨1 / 2 + u + 2 * v, ⟨by linarith, by linarith⟩⟩
      refine ⟨{x₀, x₁}, {y₀, y₁}, ?_, ?_, ?_⟩
      · exact (measurableSet_singleton x₀).union (measurableSet_singleton x₁)
      · exact (measurableSet_singleton y₀).union (measurableSet_singleton y₁)
      · ext p
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod,
          Set.mem_insert_iff]
        constructor
        · intro hpz
          have hpS : p ∈ ceS := by
            rw [ceS_eq_preimage]
            simpa [hpz] using hz
          rcases hpS with ((h | h) | h) | h
          · rw [ceF_on_R00 h, ← hqz] at hpz
            have hg := ceEmbLeft_injective hpz
            have hx : p.1 = x₀ := Subtype.ext (congrArg Prod.fst hg)
            have hy : p.2 = y₀ := Subtype.ext (congrArg Prod.snd hg)
            exact ⟨Or.inl hx, Or.inl hy⟩
          · rw [ceF_on_R01 h, ← hqz] at hpz
            have hg := ceEmbLeft_injective hpz
            have hg1 : p.1.1 = u := congrArg Prod.fst hg
            have hg2 : (p.2.1 - 1 / 2 - p.1.1) / 2 = v := congrArg Prod.snd hg
            have hx : p.1 = x₀ := Subtype.ext hg1
            have hy : p.2 = y₁ := Subtype.ext (by show p.2.1 = 1 / 2 + u + 2 * v; linarith)
            exact ⟨Or.inl hx, Or.inr hy⟩
          · rw [ceF_on_R10 h, ← hqz] at hpz
            have hg := ceEmbLeft_injective hpz
            have hg1 : p.1.1 - 1 / 2 - p.2.1 = u := congrArg Prod.fst hg
            have hg2 : p.2.1 = v := congrArg Prod.snd hg
            have hx : p.1 = x₁ := Subtype.ext (by show p.1.1 = 1 / 2 + u + v; linarith)
            have hy : p.2 = y₀ := Subtype.ext hg2
            exact ⟨Or.inr hx, Or.inl hy⟩
          · rw [ceF_on_R11 h, ← hqz] at hpz
            have hg := ceEmbLeft_injective hpz
            have hg1 : 2 * p.1.1 - p.2.1 - 1 / 2 = u := congrArg Prod.fst hg
            have hg2 : p.2.1 - p.1.1 = v := congrArg Prod.snd hg
            have hx : p.1 = x₁ := Subtype.ext (by show p.1.1 = 1 / 2 + u + v; linarith)
            have hy : p.2 = y₁ := Subtype.ext (by show p.2.1 = 1 / 2 + u + 2 * v; linarith)
            exact ⟨Or.inr hx, Or.inr hy⟩
        · rintro ⟨hx | hx, hy | hy⟩
          · have hp : p = (x₀, y₀) := Prod.ext hx hy
            subst hp
            have hR : (x₀, y₀) ∈ ceR00 := by
              refine ⟨by show u < 1 / 2; linarith, by show v < 1 / 2; linarith, ?_⟩
              exact ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩
            rw [ceF_on_R00 hR]
            exact hqz
          · have hp : p = (x₀, y₁) := Prod.ext hx hy
            subst hp
            have hval : ceG01 (x₀, y₁) = (u, v) := by
              apply Prod.ext
              · dsimp [ceG01, x₀, y₁]
              · dsimp [ceG01, x₀, y₁]; ring
            have hR : (x₀, y₁) ∈ ceR01 := by
              refine ⟨by show u < 1 / 2; linarith, by show 1 / 2 ≤ 1 / 2 + u + 2 * v; linarith, ?_⟩
              rw [hval]
              exact ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩
            rw [ceF_on_R01 hR, hval]
            exact hqz
          · have hp : p = (x₁, y₀) := Prod.ext hx hy
            subst hp
            have hval : ceG10 (x₁, y₀) = (u, v) := by
              apply Prod.ext
              · dsimp [ceG10, x₁, y₀]; ring
              · dsimp [ceG10, x₁, y₀]
            have hR : (x₁, y₀) ∈ ceR10 := by
              refine ⟨by show 1 / 2 ≤ 1 / 2 + u + v; linarith, by show v < 1 / 2; linarith, ?_⟩
              rw [hval]
              exact ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩
            rw [ceF_on_R10 hR, hval]
            exact hqz
          · have hp : p = (x₁, y₁) := Prod.ext hx hy
            subst hp
            have hval : ceG11 (x₁, y₁) = (u, v) := by
              apply Prod.ext <;> (dsimp [ceG11, x₁, y₁]; ring)
            have hR : (x₁, y₁) ∈ ceR11 := by
              refine ⟨by show 1 / 2 ≤ 1 / 2 + u + v; linarith,
                by show 1 / 2 ≤ 1 / 2 + u + 2 * v; linarith, ?_⟩
              rw [hval]
              exact ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩
            rw [ceF_on_R11 hR, hval]
            exact hqz
    · refine ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, ?_⟩
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.empty_prod,
        Set.mem_empty_iff_false, iff_false]
      intro hpz
      have hpS : p ∈ ceS := by
        rw [ceS_eq_preimage]
        simpa [hpz] using hz
      rcases hpS with ((h | h) | h) | h
      · exact hex ⟨ceG00 p, h.2.2, (ceF_on_R00 h).symm.trans hpz⟩
      · exact hex ⟨ceG01 p, h.2.2, (ceF_on_R01 h).symm.trans hpz⟩
      · exact hex ⟨ceG10 p, h.2.2, (ceF_on_R10 h).symm.trans hpz⟩
      · exact hex ⟨ceG11 p, h.2.2, (ceF_on_R11 h).symm.trans hpz⟩
  · rcases (ceF ⁻¹' {z}).eq_empty_or_nonempty with hempty | ⟨⟨x₀, y₀⟩, h₀⟩
    · exact ⟨∅, ∅, MeasurableSet.empty, MeasurableSet.empty, by simp [hempty]⟩
    · refine ⟨{x₀}, {y₀}, measurableSet_singleton x₀, measurableSet_singleton y₀, ?_⟩
      ext p
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_prod]
      have h₀notS : (x₀, y₀) ∉ ceS := by
        intro hS
        rw [ceS_eq_preimage] at hS
        exact hz (by simpa [show ceF (x₀, y₀) = z from h₀] using hS)
      constructor
      · intro hpz
        have hpnotS : p ∉ ceS := by
          intro hS
          rw [ceS_eq_preimage] at hS
          exact hz (by simpa [hpz] using hS)
        have heq : ceEmbRight p = ceEmbRight (x₀, y₀) := by
          rw [← ceF_not_S hpnotS, ← ceF_not_S h₀notS, hpz, show ceF (x₀, y₀) = z from h₀]
        have hp := ceEmbRight_injective heq
        exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
      · rintro ⟨hx, hy⟩
        have hp : p = (x₀, y₀) := Prod.ext hx hy
        simpa [hp] using h₀

private lemma volume_image_affine_prod (a b c d e₁ e₂ : ℝ) (W : Set (ℝ × ℝ)) :
    volume ((fun p : ℝ × ℝ => (a * p.1 + b * p.2 + e₁, c * p.1 + d * p.2 + e₂)) '' W) =
      ENNReal.ofReal |a * d - b * c| * volume W := by
  let φ : (Fin 2 → ℝ) ≃ᵐ ℝ × ℝ := MeasurableEquiv.finTwoArrow
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![a, b; c, d]
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) := Matrix.toLin' M
  let t : Fin 2 → ℝ := ![e₁, e₂]
  have hcomp : (fun p : ℝ × ℝ => (a * p.1 + b * p.2 + e₁, c * p.1 + d * p.2 + e₂)) =
      φ ∘ (fun x => L x + t) ∘ φ.symm := by
    ext ⟨u, v⟩
    · simp [φ, L, M, t, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
    · simp [φ, L, M, t, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
  have hmp : MeasurePreserving φ volume volume := volume_preserving_finTwoArrow ℝ
  have hmp_symm : MeasurePreserving φ.symm volume volume := hmp.symm
  have hvol_img : ∀ s : Set (Fin 2 → ℝ), volume (φ '' s) = volume s := by
    intro s
    have hpre : φ.symm ⁻¹' s = φ '' s := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨φ.symm y, h, φ.apply_symm_apply y⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [← hpre, hmp_symm.measure_preimage_emb φ.symm.measurableEmbedding]
  have hvol_symm : ∀ s : Set (ℝ × ℝ), volume (φ.symm '' s) = volume s := by
    intro s
    have hpre : φ ⁻¹' s = φ.symm '' s := by
      ext y
      simp only [Set.mem_preimage, Set.mem_image]
      exact ⟨fun h => ⟨φ y, h, φ.symm_apply_apply y⟩,
        by rintro ⟨x, hx, rfl⟩; simpa using hx⟩
    rw [← hpre, hmp.measure_preimage_emb φ.measurableEmbedding]
  rw [hcomp, Set.image_comp, Set.image_comp, hvol_img]
  have htrans : volume ((fun x => L x + t) '' (φ.symm '' W)) = volume (L '' (φ.symm '' W)) := by
    have hcomp2 : (fun x => L x + t) = (fun y => y + t) ∘ L := rfl
    rw [hcomp2, Set.image_comp]
    simp only [Set.image_add_right, measure_preimage_add_right]
  rw [htrans, Measure.addHaar_image_linearMap, LinearMap.det_toLin', Matrix.det_fin_two_of, hvol_symm]

private def coeProd : I × I → ℝ × ℝ := fun p => (p.1.1, p.2.1)

private lemma prod_volume_I_eq (K : Set (I × I)) :
    ((volume : Measure I).prod volume) K = volume (coeProd '' K) := by
  have hemb : MeasurableEmbedding coeProd :=
    unitInterval.measurableEmbedding_coe.prodMap unitInterval.measurableEmbedding_coe
  have hmp : MeasurePreserving coeProd ((volume : Measure I).prod volume)
      ((volume.restrict I).prod (volume.restrict I)) :=
    unitInterval.measurePreserving_coe.prod unitInterval.measurePreserving_coe
  have hpre : coeProd ⁻¹' (coeProd '' K) = K := hemb.injective.preimage_image K
  have h1 : ((volume : Measure I).prod volume) K =
      ((volume.restrict I).prod (volume.restrict I)) (coeProd '' K) := by
    rw [← hmp.measure_preimage_emb hemb (coeProd '' K), hpre]
  rw [h1, Measure.prod_restrict]
  have hsub : coeProd '' K ⊆ I ×ˢ I := by
    rintro _ ⟨p, _, rfl⟩
    exact ⟨p.1.2, p.2.2⟩
  rw [Measure.restrict_apply' (measurableSet_Icc.prod measurableSet_Icc),
    Set.inter_eq_left.mpr hsub]
  rfl

private lemma ce_image_inter (V : Set I) :
    let W := (ceEmbLeft ⁻¹' V) ∩ ceU
    coeProd '' (ceF ⁻¹' V ∩ ceR00) = ceT00 '' W ∧
    coeProd '' (ceF ⁻¹' V ∩ ceR01) = ceT01 '' W ∧
    coeProd '' (ceF ⁻¹' V ∩ ceR10) = ceT10 '' W ∧
    coeProd '' (ceF ⁻¹' V ∩ ceR11) = ceT11 '' W := by
  intro W
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, coeProd, ceT00, W]
    constructor
    · rintro ⟨p, ⟨hpV, hpR⟩, hpxy⟩
      have hfp : ceF p = ceEmbLeft (ceG00 p) := ceF_on_R00 hpR
      refine ⟨ceG00 p, ⟨by simpa [hfp] using hpV, hpR.2.2⟩, ?_⟩
      simpa [ceG00] using hpxy
    · rintro ⟨⟨u, v⟩, ⟨huvV, ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      let p : I × I := (⟨u, ⟨hu0.le, by linarith⟩⟩, ⟨v, ⟨hv0.le, by linarith⟩⟩)
      have hpR : p ∈ ceR00 := ⟨by show u < 1 / 2; linarith, by show v < 1 / 2; linarith,
        ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩
      refine ⟨p, ⟨?_, hpR⟩, rfl⟩
      rw [ceF_on_R00 hpR]
      exact huvV
  · ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, coeProd, ceT01, W]
    constructor
    · rintro ⟨p, ⟨hpV, hpR⟩, hpxy⟩
      have hfp : ceF p = ceEmbLeft (ceG01 p) := ceF_on_R01 hpR
      refine ⟨ceG01 p, ⟨by simpa [hfp] using hpV, hpR.2.2⟩, ?_⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj hpxy
      apply Prod.ext <;> (dsimp [ceG01]; linarith)
    · rintro ⟨⟨u, v⟩, ⟨huvV, ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      let p : I × I := (⟨u, ⟨hu0.le, by linarith⟩⟩,
        ⟨1 / 2 + u + 2 * v, ⟨by linarith, by linarith⟩⟩)
      have hg : ceG01 p = (u, v) := by
        apply Prod.ext
        · dsimp [ceG01, p]
        · dsimp [ceG01, p]; ring
      have hpR : p ∈ ceR01 := ⟨by show u < 1 / 2; linarith,
        by show 1 / 2 ≤ 1 / 2 + u + 2 * v; linarith, by rw [hg]; exact ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩
      refine ⟨p, ⟨?_, hpR⟩, rfl⟩
      rw [ceF_on_R01 hpR, hg]
      exact huvV
  · ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, coeProd, ceT10, W]
    constructor
    · rintro ⟨p, ⟨hpV, hpR⟩, hpxy⟩
      have hfp : ceF p = ceEmbLeft (ceG10 p) := ceF_on_R10 hpR
      refine ⟨ceG10 p, ⟨by simpa [hfp] using hpV, hpR.2.2⟩, ?_⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj hpxy
      apply Prod.ext <;> (dsimp [ceG10]; linarith)
    · rintro ⟨⟨u, v⟩, ⟨huvV, ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      let p : I × I := (⟨1 / 2 + u + v, ⟨by linarith, by linarith⟩⟩,
        ⟨v, ⟨hv0.le, by linarith⟩⟩)
      have hg : ceG10 p = (u, v) := by
        apply Prod.ext
        · dsimp [ceG10, p]; ring
        · dsimp [ceG10, p]
      have hpR : p ∈ ceR10 := ⟨by show 1 / 2 ≤ 1 / 2 + u + v; linarith,
        by show v < 1 / 2; linarith, by rw [hg]; exact ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩
      refine ⟨p, ⟨?_, hpR⟩, rfl⟩
      rw [ceF_on_R10 hpR, hg]
      exact huvV
  · ext ⟨x, y⟩
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage, coeProd, ceT11, W]
    constructor
    · rintro ⟨p, ⟨hpV, hpR⟩, hpxy⟩
      have hfp : ceF p = ceEmbLeft (ceG11 p) := ceF_on_R11 hpR
      refine ⟨ceG11 p, ⟨by simpa [hfp] using hpV, hpR.2.2⟩, ?_⟩
      obtain ⟨hx, hy⟩ := Prod.mk.inj hpxy
      apply Prod.ext <;> (dsimp [ceG11]; linarith)
    · rintro ⟨⟨u, v⟩, ⟨huvV, ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩, hxy⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      let p : I × I := (⟨1 / 2 + u + v, ⟨by linarith, by linarith⟩⟩,
        ⟨1 / 2 + u + 2 * v, ⟨by linarith, by linarith⟩⟩)
      have hg : ceG11 p = (u, v) := by
        apply Prod.ext <;> (dsimp [ceG11, p]; ring)
      have hpR : p ∈ ceR11 := ⟨by show 1 / 2 ≤ 1 / 2 + u + v; linarith,
        by show 1 / 2 ≤ 1 / 2 + u + 2 * v; linarith, by rw [hg]; exact ⟨⟨hu0, hu8⟩, ⟨hv0, hv8⟩⟩⟩
      refine ⟨p, ⟨?_, hpR⟩, rfl⟩
      rw [ceF_on_R11 hpR, hg]
      exact huvV

private lemma ce_measure_ratios (V : Set I) :
    let P := (volume : Measure I).prod volume
    let W := (ceEmbLeft ⁻¹' V) ∩ ceU
    P (ceF ⁻¹' V ∩ ceR00) = volume W ∧
    P (ceF ⁻¹' V ∩ ceR01) = 2 * volume W ∧
    P (ceF ⁻¹' V ∩ ceR10) = volume W ∧
    P (ceF ⁻¹' V ∩ ceR11) = volume W := by
  intro P W
  obtain ⟨h00, h01, h10, h11⟩ := ce_image_inter V
  have hT00 : ceT00 = fun p : ℝ × ℝ => (1 * p.1 + 0 * p.2 + 0, 0 * p.1 + 1 * p.2 + 0) := by
    ext ⟨u, v⟩ <;> dsimp [ceT00] <;> ring
  have hT01 : ceT01 = fun p : ℝ × ℝ => (1 * p.1 + 0 * p.2 + 0, 1 * p.1 + 2 * p.2 + 1 / 2) := by
    ext ⟨u, v⟩ <;> dsimp [ceT01] <;> ring
  have hT10 : ceT10 = fun p : ℝ × ℝ => (1 * p.1 + 1 * p.2 + 1 / 2, 0 * p.1 + 1 * p.2 + 0) := by
    ext ⟨u, v⟩ <;> dsimp [ceT10] <;> ring
  have hT11 : ceT11 = fun p : ℝ × ℝ => (1 * p.1 + 1 * p.2 + 1 / 2, 1 * p.1 + 2 * p.2 + 1 / 2) := by
    ext ⟨u, v⟩ <;> dsimp [ceT11] <;> ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [prod_volume_I_eq, h00, hT00, volume_image_affine_prod]; norm_num; rfl
  · rw [prod_volume_I_eq, h01, hT01, volume_image_affine_prod]; norm_num; rfl
  · rw [prod_volume_I_eq, h10, hT10, volume_image_affine_prod]; norm_num; rfl
  · rw [prod_volume_I_eq, h11, hT11, volume_image_affine_prod]; norm_num; rfl

theorem exists_rectangular_not_condIndepFun :
    ∃ (f : I × I → I) (hf : Measurable f), rectangular f ∧
      ¬CondIndepFun (MeasurableSpace.comap f inferInstance) hf.comap_le
        (Prod.fst : I × I → I) Prod.snd ((volume : Measure I).prod volume) := by
  refine ⟨ceF, ceF_measurable, ceF_rectangular, ?_⟩
  intro hci
  let P : Measure (I × I) := (volume : Measure I).prod volume
  have : IsProbabilityMeasure (volume : Measure I) :=
    inferInstanceAs (IsProbabilityMeasure (volume : Measure unitInterval))
  have : IsProbabilityMeasure P := inferInstance
  let A : Set I := {x : I | (x : ℝ) < 1 / 2}
  have hA : MeasurableSet A := measurable_subtype_coe measurableSet_Iio
  have hS_mF : MeasurableSet[MeasurableSpace.comap ceF inferInstance] ceS := by
    rw [ceS_eq_preimage]
    exact ⟨A, hA, rfl⟩
  have hS_meas : MeasurableSet ceS := ceF_measurable.comap_le _ hS_mF
  have hciAB := (condIndepFun_iff_condExp_inter_preimage_eq_mul measurable_fst measurable_snd).mp
    hci A A hA hA
  have h_const_condExp : ∀ (E : Set (I × I)) (c : ℝ), MeasurableSet E →
      (∀ V : Set I, MeasurableSet V → P.real (ceF ⁻¹' V ∩ (ceS ∩ E)) = c * P.real (ceF ⁻¹' V ∩ ceS)) →
      ceS.indicator (fun _ => c) =ᵐ[P] ceS.indicator (P⟦E | MeasurableSpace.comap ceF inferInstance⟧) := by
    intro E c hE hratio
    have hc_meas : Measurable[MeasurableSpace.comap ceF inferInstance] (ceS.indicator fun _ => c) :=
      measurable_const.indicator hS_mF
    have hc_int : Integrable (ceS.indicator fun _ => c) P := (integrable_const c).indicator hS_meas
    have hSE_int : Integrable ((ceS ∩ E).indicator fun _ => (1 : ℝ)) P :=
      (integrable_const (1 : ℝ)).indicator (hS_meas.inter hE)
    have h1 : ceS.indicator (fun _ => c) =ᵐ[P] P⟦ceS ∩ E | MeasurableSpace.comap ceF inferInstance⟧ := by
      refine ae_eq_condExp_of_forall_setIntegral_eq ceF_measurable.comap_le hSE_int
        (fun _ _ _ => hc_int.integrableOn) (fun T hT _ => ?_)
        hc_meas.stronglyMeasurable.aestronglyMeasurable
      rcases hT with ⟨V, hV, rfl⟩
      rw [setIntegral_indicator hS_meas, setIntegral_const, smul_eq_mul,
        setIntegral_indicator (hS_meas.inter hE), setIntegral_const, smul_eq_mul, mul_one,
        mul_comm, hratio V hV]
    have h2 : P⟦ceS ∩ E | MeasurableSpace.comap ceF inferInstance⟧ =ᵐ[P]
        ceS.indicator (P⟦E | MeasurableSpace.comap ceF inferInstance⟧) := by
      have hind : (ceS ∩ E).indicator (fun _ => (1 : ℝ)) =
          ceS.indicator (E.indicator fun _ => (1 : ℝ)) := by
        ext ω
        by_cases h1 : ω ∈ ceS <;> by_cases h2 : ω ∈ E <;> simp [h1, h2]
      rw [hind]
      exact condExp_indicator ((integrable_const (1 : ℝ)).indicator hE) hS_mF
    exact h1.trans h2
  have hS_union : ∀ V : Set I, MeasurableSet V →
      P (ceF ⁻¹' V ∩ ceS) = 5 * volume ((ceEmbLeft ⁻¹' V) ∩ ceU) := by
    intro V hV
    obtain ⟨h00, h01, h10, h11⟩ := ce_measure_ratios V
    have hsp : ceF ⁻¹' V ∩ ceS =
        ((ceF ⁻¹' V ∩ ceR00) ∪ (ceF ⁻¹' V ∩ ceR01)) ∪
        ((ceF ⁻¹' V ∩ ceR10) ∪ (ceF ⁻¹' V ∩ ceR11)) := by
      ext p; simp only [ceS, Set.mem_inter_iff, Set.mem_union]; tauto
    have hd1 : Disjoint (ceF ⁻¹' V ∩ ceR00) (ceF ⁻¹' V ∩ ceR01) :=
      ceR_disj00_01.mono Set.inter_subset_right Set.inter_subset_right
    have hd2 : Disjoint (ceF ⁻¹' V ∩ ceR10) (ceF ⁻¹' V ∩ ceR11) :=
      ceR_disj10_11.mono Set.inter_subset_right Set.inter_subset_right
    have hd3 : Disjoint ((ceF ⁻¹' V ∩ ceR00) ∪ (ceF ⁻¹' V ∩ ceR01))
        ((ceF ⁻¹' V ∩ ceR10) ∪ (ceF ⁻¹' V ∩ ceR11)) := by
      refine Set.disjoint_union_left.mpr ⟨Set.disjoint_union_right.mpr
        ⟨ceR_disj00_10.mono Set.inter_subset_right Set.inter_subset_right,
         ceR_disj00_11.mono Set.inter_subset_right Set.inter_subset_right⟩,
        Set.disjoint_union_right.mpr
        ⟨ceR_disj01_10.mono Set.inter_subset_right Set.inter_subset_right,
         ceR_disj01_11.mono Set.inter_subset_right Set.inter_subset_right⟩⟩
    have hm01 : MeasurableSet (ceF ⁻¹' V ∩ ceR01) := (ceF_measurable hV).inter ceR01_measurable
    have hm10 : MeasurableSet (ceF ⁻¹' V ∩ ceR10) := (ceF_measurable hV).inter ceR10_measurable
    have hm11 : MeasurableSet (ceF ⁻¹' V ∩ ceR11) := (ceF_measurable hV).inter ceR11_measurable
    rw [hsp, measure_union hd3 (hm10.union hm11), measure_union hd1 hm01, measure_union hd2 hm11,
      h00, h01, h10, h11]
    ring
  have hS_inter_AB : ceS ∩ (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' A) = ceR00 := by
    ext p
    simp only [ceS, A, ceR00, ceR01, ceR10, ceR11, Set.mem_inter_iff, Set.mem_union,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨((h | h) | h) | h, h1, h2⟩
      · exact h
      · exact absurd h.2.1 (not_le_of_gt h2)
      · exact absurd h.1 (not_le_of_gt h1)
      · exact absurd h.1 (not_le_of_gt h1)
    · intro h
      exact ⟨Or.inl (Or.inl (Or.inl h)), h.1, h.2.1⟩
  have hS_inter_A : ceS ∩ Prod.fst ⁻¹' A = ceR00 ∪ ceR01 := by
    ext p
    simp only [ceS, A, ceR00, ceR01, ceR10, ceR11, Set.mem_inter_iff, Set.mem_union,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨((h | h) | h) | h, h1⟩
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h.1 (not_le_of_gt h1)
      · exact absurd h.1 (not_le_of_gt h1)
    · rintro (h | h)
      · exact ⟨Or.inl (Or.inl (Or.inl h)), h.1⟩
      · exact ⟨Or.inl (Or.inl (Or.inr h)), h.1⟩
  have hS_inter_B : ceS ∩ Prod.snd ⁻¹' A = ceR00 ∪ ceR10 := by
    ext p
    simp only [ceS, A, ceR00, ceR01, ceR10, ceR11, Set.mem_inter_iff, Set.mem_union,
      Set.mem_preimage, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨((h | h) | h) | h, h2⟩
      · exact Or.inl h
      · exact absurd h.2.1 (not_le_of_gt h2)
      · exact Or.inr h
      · exact absurd h.2.1 (not_le_of_gt h2)
    · rintro (h | h)
      · exact ⟨Or.inl (Or.inl (Or.inl h)), h.2.1⟩
      · exact ⟨Or.inl (Or.inr h), h.2.1⟩
  have hceAB : ceS.indicator (fun _ => (1 / 5 : ℝ)) =ᵐ[P]
      ceS.indicator (P⟦Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' A | MeasurableSpace.comap ceF inferInstance⟧) := by
    refine h_const_condExp (Prod.fst ⁻¹' A ∩ Prod.snd ⁻¹' A) (1 / 5)
      ((measurable_fst hA).inter (measurable_snd hA)) fun V hV => ?_
    obtain ⟨h00, _, _, _⟩ := ce_measure_ratios V
    rw [hS_inter_AB, Measure.real, Measure.real, h00, hS_union V hV, ENNReal.toReal_mul]
    norm_num
    ring
  have hceA : ceS.indicator (fun _ => (3 / 5 : ℝ)) =ᵐ[P]
      ceS.indicator (P⟦Prod.fst ⁻¹' A | MeasurableSpace.comap ceF inferInstance⟧) := by
    refine h_const_condExp (Prod.fst ⁻¹' A) (3 / 5) (measurable_fst hA) fun V hV => ?_
    obtain ⟨h00, h01, _, _⟩ := ce_measure_ratios V
    have hsp : ceF ⁻¹' V ∩ (ceR00 ∪ ceR01) = (ceF ⁻¹' V ∩ ceR00) ∪ (ceF ⁻¹' V ∩ ceR01) :=
      Set.inter_union_distrib_left _ _ _
    have hd : Disjoint (ceF ⁻¹' V ∩ ceR00) (ceF ⁻¹' V ∩ ceR01) :=
      ceR_disj00_01.mono Set.inter_subset_right Set.inter_subset_right
    have hm01 : MeasurableSet (ceF ⁻¹' V ∩ ceR01) := (ceF_measurable hV).inter ceR01_measurable
    have hmeas : P (ceF ⁻¹' V ∩ (ceR00 ∪ ceR01)) = 3 * volume ((ceEmbLeft ⁻¹' V) ∩ ceU) := by
      rw [hsp, measure_union hd hm01, h00, h01]
      ring
    rw [hS_inter_A, Measure.real, Measure.real, hmeas, hS_union V hV,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
    ring
  have hceB : ceS.indicator (fun _ => (2 / 5 : ℝ)) =ᵐ[P]
      ceS.indicator (P⟦Prod.snd ⁻¹' A | MeasurableSpace.comap ceF inferInstance⟧) := by
    refine h_const_condExp (Prod.snd ⁻¹' A) (2 / 5) (measurable_snd hA) fun V hV => ?_
    obtain ⟨h00, _, h10, _⟩ := ce_measure_ratios V
    have hsp : ceF ⁻¹' V ∩ (ceR00 ∪ ceR10) = (ceF ⁻¹' V ∩ ceR00) ∪ (ceF ⁻¹' V ∩ ceR10) :=
      Set.inter_union_distrib_left _ _ _
    have hd : Disjoint (ceF ⁻¹' V ∩ ceR00) (ceF ⁻¹' V ∩ ceR10) :=
      ceR_disj00_10.mono Set.inter_subset_right Set.inter_subset_right
    have hm10 : MeasurableSet (ceF ⁻¹' V ∩ ceR10) := (ceF_measurable hV).inter ceR10_measurable
    have hmeas : P (ceF ⁻¹' V ∩ (ceR00 ∪ ceR10)) = 2 * volume ((ceEmbLeft ⁻¹' V) ∩ ceU) := by
      rw [hsp, measure_union hd hm10, h00, h10]
      ring
    rw [hS_inter_B, Measure.real, Measure.real, hmeas, hS_union V hV,
      ENNReal.toReal_mul, ENNReal.toReal_mul]
    norm_num
    ring
  have hS_zero : P ceS = 0 := by
    have hae : ∀ᵐ ω ∂P, ω ∉ ceS := by
      filter_upwards [hciAB, hceAB, hceA, hceB] with ω hω h1 h2 h3 hSω
      simp only [Set.indicator_of_mem hSω] at h1 h2 h3
      rw [← h1, ← h2, ← h3] at hω
      norm_num at hω
    exact measure_mono_null (fun ω hω => by simpa using hω) (ae_iff.mp hae)
  have hS_pos : 0 < P ceS := by
    have huniv := hS_union Set.univ MeasurableSet.univ
    simp only [Set.preimage_univ, Set.univ_inter] at huniv
    rw [huniv]
    have hU : volume ceU = ENNReal.ofReal (1 / 8) * ENNReal.ofReal (1 / 8) := by
      change (volume.prod volume) (Set.Ioo (0 : ℝ) (1 / 8) ×ˢ Set.Ioo (0 : ℝ) (1 / 8)) = _
      rw [Measure.prod_prod, Real.volume_Ioo, sub_zero]
    rw [hU]
    positivity
  exact hS_pos.ne' hS_zero

end OMA.P_mo_445082

theorem OMA.solution : type_of% @OMA.S_mo_445082.main :=
  ⟨OMA.P_mo_445082.condIndepFun_iff_cellTest,
   OMA.P_mo_445082.rectangular_of_preserves,
   OMA.P_mo_445082.rectangular_iff_preserves_of_countable,
   OMA.P_mo_445082.exists_rectangular_not_condIndepFun⟩
