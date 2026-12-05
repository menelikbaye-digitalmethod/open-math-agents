import OMAStatements.S_mo_263026

open MeasureTheory Filter OMA.S_mo_263026

namespace OMA.P_mo_263026

/-! ### Section 0: Basic utilities for measure-preserving group actions -/

private lemma act_inv_act {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act) (g : G) (x : X) :
    act g⁻¹ (act g x) = x := by
  rw [← hact.mul_act, inv_mul_cancel, hact.one_act]

private lemma act_act_inv {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act) (g : G) (x : X) :
    act g (act g⁻¹ x) = x := by
  rw [← hact.mul_act, mul_inv_cancel, hact.one_act]

private lemma lintegral_comp_act {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act) (g : G)
    {f : X → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f (act g x) ∂μ = ∫⁻ x, f x ∂μ := by
  rw [← lintegral_map hf (hact.measurePreserving g).measurable,
      (hact.measurePreserving g).map_eq]

/-! ### Section 1: Exact Voronoi Kac's Lemma & Layer-Sum Identity -/

private lemma mem_reachSet_iff {G X : Type} {act : G → X → X} {F : ℕ → Finset G} {A : Set X}
    {x : X} : x ∈ reachSet act F A ↔ ∃ n, ∃ g ∈ F n, act g x ∈ A := by
  simp [reachSet]

private lemma hitLevel_spec {G X : Type} {act : G → X → X} {F : ℕ → Finset G} {A : Set X}
    {x : X} (hx : x ∈ reachSet act F A) :
    ∃ g ∈ F (hitLevel act F A x), act g x ∈ A := by
  classical
  have h : ∃ n, ∃ g ∈ F n, act g x ∈ A := mem_reachSet_iff.mp hx
  unfold hitLevel
  rw [dif_pos h]
  exact Nat.find_spec h

private lemma hitLevel_min {G X : Type} {act : G → X → X} {F : ℕ → Finset G} {A : Set X}
    {x : X} (hx : x ∈ reachSet act F A) {m : ℕ} (hm : m < hitLevel act F A x) :
    ∀ g ∈ F m, act g x ∉ A := by
  classical
  have h : ∃ n, ∃ g ∈ F n, act g x ∈ A := mem_reachSet_iff.mp hx
  unfold hitLevel at hm
  rw [dif_pos h] at hm
  have hmin := Nat.find_min h hm
  push Not at hmin
  exact hmin

private lemma hitLevel_le {G X : Type} {act : G → X → X} {F : ℕ → Finset G} {A : Set X}
    {x : X} {n : ℕ} {g : G} (hg : g ∈ F n) (hA : act g x ∈ A) :
    hitLevel act F A x ≤ n := by
  classical
  have h : ∃ n, ∃ g ∈ F n, act g x ∈ A := ⟨n, g, hg, hA⟩
  unfold hitLevel
  rw [dif_pos h]
  exact Nat.find_min' h ⟨g, hg, hA⟩

private lemma nearestHits_eq_empty_of_not_mem {G X : Type} {act : G → X → X}
    {F : ℕ → Finset G} {A : Set X} {x : X} (hx : x ∉ reachSet act F A) :
    nearestHits act F A x = ∅ := by
  classical
  have h : ¬ ∃ n, ∃ g ∈ F n, act g x ∈ A := mt mem_reachSet_iff.mpr hx
  unfold nearestHits
  exact if_neg h

private lemma mem_nearestHits_iff {G X : Type} {act : G → X → X}
    {F : ℕ → Finset G} {A : Set X} {x : X} {g : G} :
    g ∈ nearestHits act F A x ↔
      x ∈ reachSet act F A ∧ g ∈ F (hitLevel act F A x) ∧ act g x ∈ A := by
  classical
  by_cases hx : x ∈ reachSet act F A
  · have h : ∃ n, ∃ g ∈ F n, act g x ∈ A := mem_reachSet_iff.mp hx
    unfold nearestHits
    rw [if_pos h, Finset.mem_filter]
    simp [hx]
  · rw [nearestHits_eq_empty_of_not_mem hx]
    simp [hx]

private lemma nearestHits_nonempty {G X : Type} {act : G → X → X}
    {F : ℕ → Finset G} {A : Set X} {x : X} (hx : x ∈ reachSet act F A) :
    (nearestHits act F A x).Nonempty := by
  obtain ⟨g, hgF, hgA⟩ := hitLevel_spec hx
  exact ⟨g, mem_nearestHits_iff.mpr ⟨hx, hgF, hgA⟩⟩

private lemma nearestHits_subset {G X : Type} {act : G → X → X}
    {F : ℕ → Finset G} {A : Set X} {x : X} :
    nearestHits act F A x ⊆ F (hitLevel act F A x) := by
  intro g hg
  exact (mem_nearestHits_iff.mp hg).2.1

private noncomputable def voronoiKernel {G X : Type} (act : G → X → X)
    (F : ℕ → Finset G) (A : Set X) (g : G) (x : X) : ENNReal :=
  open Classical in
  if g ∈ nearestHits act F A x then ((nearestHits act F A x).card : ENNReal)⁻¹ else 0

private noncomputable def voronoiLayerKernel {G X : Type} (act : G → X → X)
    (F : ℕ → Finset G) (A : Set X) (n : ℕ) (g : G) (x : X) : ENNReal :=
  open Classical in
  if hitLevel act F A x = n ∧ g ∈ nearestHits act F A x then
    ((nearestHits act F A x).card : ENNReal)⁻¹
  else 0

private def hitLevelEq {G X : Type} (act : G → X → X) (F : ℕ → Finset G) (A : Set X)
    (n : ℕ) : Set X :=
  {x | x ∈ reachSet act F A ∧ hitLevel act F A x = n}

private def hitCell {G X : Type} (act : G → X → X) (F : ℕ → Finset G) (A : Set X)
    (n : ℕ) (S : Finset G) : Set X :=
  {x | x ∈ reachSet act F A ∧ hitLevel act F A x = n ∧ nearestHits act F A x = S}

private lemma measurableSet_hitLevelEq {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (F : ℕ → Finset G) {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    MeasurableSet (hitLevelEq act F A n) := by
  have heq : hitLevelEq act F A n =
      (⋃ h ∈ F n, act h ⁻¹' A) ∩
      (⋂ m ∈ Finset.range n, ⋂ h ∈ F m, (act h ⁻¹' A)ᶜ) := by
    ext x
    simp only [hitLevelEq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iUnion, Set.mem_iInter,
      Finset.mem_range, Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · rintro ⟨hx, rfl⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨g, hgF, hgA⟩ := hitLevel_spec hx
        exact ⟨g, hgF, hgA⟩
      · intro m hm h hh
        exact hitLevel_min hx hm h hh
    · rintro ⟨⟨h, hhF, hhA⟩, hmin⟩
      have hx : x ∈ reachSet act F A := mem_reachSet_iff.mpr ⟨n, h, hhF, hhA⟩
      refine ⟨hx, le_antisymm (hitLevel_le hhF hhA) ?_⟩
      by_contra hlt
      push Not at hlt
      obtain ⟨h', hh'F, hh'A⟩ := hitLevel_spec hx
      exact hmin (hitLevel act F A x) hlt h' hh'F hh'A
  rw [heq]
  refine MeasurableSet.inter ?_ ?_
  · exact Finset.measurableSet_biUnion _ fun h _ => (hact.measurePreserving h).measurable hA
  · exact Finset.measurableSet_biInter _ fun m _ =>
      Finset.measurableSet_biInter _ fun h _ => ((hact.measurePreserving h).measurable hA).compl

private lemma measurableSet_hitCell {G X : Type} [Group G] [DecidableEq G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (F : ℕ → Finset G) {A : Set X} (hA : MeasurableSet A) (n : ℕ) (S : Finset G) :
    MeasurableSet (hitCell act F A n S) := by
  by_cases hsub : S ⊆ F n
  · have heq : hitCell act F A n S =
        hitLevelEq act F A n ∩
        (⋂ h ∈ F n, if h ∈ S then act h ⁻¹' A else (act h ⁻¹' A)ᶜ) := by
      ext x
      simp only [hitCell, hitLevelEq, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter]
      constructor
      · rintro ⟨hx, hn, hS⟩
        refine ⟨⟨hx, hn⟩, fun h hh => ?_⟩
        split_ifs with hhS
        · have : h ∈ nearestHits act F A x := hS.symm ▸ hhS
          exact (mem_nearestHits_iff.mp this).2.2
        · intro hmem
          have : h ∈ nearestHits act F A x :=
            mem_nearestHits_iff.mpr ⟨hx, hn.symm ▸ hh, hmem⟩
          exact hhS (hS ▸ this)
      · rintro ⟨⟨hx, hn⟩, hcond⟩
        refine ⟨hx, hn, ?_⟩
        ext h
        rw [mem_nearestHits_iff, hn]
        constructor
        · rintro ⟨_, hhF, hhA⟩
          by_contra hhS
          have hc := hcond h hhF
          rw [if_neg hhS] at hc
          exact hc hhA
        · intro hhS
          have hhF := hsub hhS
          have hc := hcond h hhF
          rw [if_pos hhS] at hc
          exact ⟨hx, hhF, hc⟩
    rw [heq]
    refine (measurableSet_hitLevelEq hact F hA n).inter ?_
    refine Finset.measurableSet_biInter _ fun h _ => ?_
    split_ifs
    · exact (hact.measurePreserving h).measurable hA
    · exact ((hact.measurePreserving h).measurable hA).compl
  · have hempty : hitCell act F A n S = ∅ := by
      ext x
      simp only [hitCell, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨_, hn, hS⟩
      apply hsub
      rw [← hS, ← hn]
      exact nearestHits_subset
    rw [hempty]
    exact MeasurableSet.empty

private lemma voronoiLayerKernel_eq_sum {G X : Type} [DecidableEq G]
    (act : G → X → X) (F : ℕ → Finset G) (A : Set X) (n : ℕ) (g : G) (x : X) :
    voronoiLayerKernel act F A n g x =
      ∑ S ∈ (F n).powerset,
        (hitCell act F A n S).indicator
          (fun _ => if g ∈ S then (S.card : ENNReal)⁻¹ else 0) x := by
  classical
  by_cases hx : x ∈ reachSet act F A ∧ hitLevel act F A x = n
  · rcases hx with ⟨hxR, hxn⟩
    have hS_mem : nearestHits act F A x ∈ (F n).powerset := by
      rw [Finset.mem_powerset, ← hxn]
      exact nearestHits_subset
    rw [Finset.sum_eq_single (nearestHits act F A x)]
    · have hcell : x ∈ hitCell act F A n (nearestHits act F A x) := ⟨hxR, hxn, rfl⟩
      rw [Set.indicator_of_mem hcell]
      unfold voronoiLayerKernel
      simp [hxn]
    · intro S _ hSne
      have hncell : x ∉ hitCell act F A n S := fun h => hSne h.2.2.symm
      rw [Set.indicator_of_notMem hncell]
    · intro hnot
      exact (hnot hS_mem).elim
  · have hzero : voronoiLayerKernel act F A n g x = 0 := by
      unfold voronoiLayerKernel
      rw [if_neg]
      rintro ⟨hxn, hg⟩
      exact hx ⟨(mem_nearestHits_iff.mp hg).1, hxn⟩
    rw [hzero, eq_comm]
    refine Finset.sum_eq_zero fun S _ => ?_
    have hncell : x ∉ hitCell act F A n S := fun h => hx ⟨h.1, h.2.1⟩
    rw [Set.indicator_of_notMem hncell]

private lemma voronoiKernel_eq_tsum_layer {G X : Type}
    (act : G → X → X) (F : ℕ → Finset G) (A : Set X) (g : G) (x : X) :
    voronoiKernel act F A g x = ∑' n : ℕ, voronoiLayerKernel act F A n g x := by
  classical
  rw [tsum_eq_single (hitLevel act F A x)]
  · unfold voronoiKernel voronoiLayerKernel
    simp
  · intro n hn
    unfold voronoiLayerKernel
    rw [if_neg]
    intro h
    exact hn h.1.symm

private lemma measurable_voronoiLayerKernel {G X : Type} [Group G] [DecidableEq G]
    [MeasurableSpace X] {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (F : ℕ → Finset G) {A : Set X} (hA : MeasurableSet A) (n : ℕ) (g : G) :
    Measurable (voronoiLayerKernel act F A n g) := by
  have heq : voronoiLayerKernel act F A n g = fun x =>
      ∑ S ∈ (F n).powerset,
        (hitCell act F A n S).indicator
          (fun _ => if g ∈ S then (S.card : ENNReal)⁻¹ else 0) x := by
    ext x
    exact voronoiLayerKernel_eq_sum act F A n g x
  rw [heq]
  exact Finset.measurable_sum _ fun S _ =>
    measurable_const.indicator (measurableSet_hitCell hact F hA n S)

private lemma measurable_voronoiKernel {G X : Type} [Group G] [DecidableEq G]
    [MeasurableSpace X] {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (F : ℕ → Finset G) {A : Set X} (hA : MeasurableSet A) (g : G) :
    Measurable (voronoiKernel act F A g) := by
  have heq : voronoiKernel act F A g = fun x =>
      ∑' n : ℕ, voronoiLayerKernel act F A n g x := by
    ext x
    exact voronoiKernel_eq_tsum_layer act F A g x
  rw [heq]
  exact Measurable.tsum fun n => measurable_voronoiLayerKernel hact F hA n g

private lemma tsum_voronoiKernel_eq_indicator {G X : Type}
    (act : G → X → X) (F : ℕ → Finset G) (A : Set X) (x : X) :
    ∑' g : G, voronoiKernel act F A g x =
      (reachSet act F A).indicator (fun _ => (1 : ENNReal)) x := by
  classical
  by_cases hx : x ∈ reachSet act F A
  · rw [Set.indicator_of_mem hx]
    have hne : (nearestHits act F A x).Nonempty := nearestHits_nonempty hx
    have hcard0 : ((nearestHits act F A x).card : ENNReal) ≠ 0 := by
      simp [hne.card_pos.ne']
    have hcardTop : ((nearestHits act F A x).card : ENNReal) ≠ ⊤ :=
      ENNReal.natCast_ne_top _
    rw [tsum_eq_sum (s := nearestHits act F A x)]
    · calc ∑ g ∈ nearestHits act F A x, voronoiKernel act F A g x
          = ∑ g ∈ nearestHits act F A x, ((nearestHits act F A x).card : ENNReal)⁻¹ := by
              refine Finset.sum_congr rfl fun g hg => ?_
              unfold voronoiKernel
              exact if_pos hg
        _ = ((nearestHits act F A x).card : ENNReal) *
              ((nearestHits act F A x).card : ENNReal)⁻¹ := by
              rw [Finset.sum_const, nsmul_eq_mul]
        _ = 1 := ENNReal.mul_inv_cancel hcard0 hcardTop
    · intro g hg
      unfold voronoiKernel
      exact if_neg hg
  · rw [Set.indicator_of_notMem hx]
    refine ENNReal.tsum_eq_zero.mpr fun g => ?_
    unfold voronoiKernel
    rw [nearestHits_eq_empty_of_not_mem hx]
    simp

private lemma voronoiWeight_eq_zero_of_notMem {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (F : ℕ → Finset G) (A : Set X) {a : X} (ha : a ∉ A) :
    voronoiWeight act F A a = 0 := by
  classical
  unfold voronoiWeight
  refine ENNReal.tsum_eq_zero.mpr fun g => ?_
  rw [if_neg]
  intro hg
  have hmem := (mem_nearestHits_iff.mp hg).2.2
  rw [act_act_inv hact] at hmem
  exact ha hmem

private lemma voronoiLayer_eq_zero_of_notMem {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (F : ℕ → Finset G) (A : Set X) (n : ℕ) {a : X} (ha : a ∉ A) :
    voronoiLayer act F A n a = 0 := by
  classical
  unfold voronoiLayer
  refine ENNReal.tsum_eq_zero.mpr fun g => ?_
  rw [if_neg]
  rintro ⟨_, hg⟩
  have hmem := (mem_nearestHits_iff.mp hg).2.2
  rw [act_act_inv hact] at hmem
  exact ha hmem

private lemma lintegral_voronoiWeight_eq_reachSet {G X : Type} [Group G] [Countable G]
    [DecidableEq G] [MeasurableSpace X] {μ : Measure X} {act : G → X → X}
    (hact : IsMPAction μ act) (F : ℕ → Finset G) {A : Set X} (hA : MeasurableSet A) :
    ∫⁻ a in A, voronoiWeight act F A a ∂μ = μ (reachSet act F A) := by
  have hmeas_reach : MeasurableSet (reachSet act F A) :=
    MeasurableSet.iUnion fun n =>
      Finset.measurableSet_biUnion _ fun g _ => (hact.measurePreserving g).measurable hA
  have hind : A.indicator (voronoiWeight act F A) = voronoiWeight act F A := by
    ext a
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha, voronoiWeight_eq_zero_of_notMem hact F A ha]
  have hmeas_k : ∀ g : G, Measurable (fun a => voronoiKernel act F A g (act g⁻¹ a)) :=
    fun g => (measurable_voronoiKernel hact F hA g).comp (hact.measurePreserving g⁻¹).measurable
  calc ∫⁻ a in A, voronoiWeight act F A a ∂μ
      = ∫⁻ a, A.indicator (voronoiWeight act F A) a ∂μ := (lintegral_indicator hA _).symm
    _ = ∫⁻ a, voronoiWeight act F A a ∂μ := by rw [hind]
    _ = ∫⁻ a, ∑' g : G, voronoiKernel act F A g (act g⁻¹ a) ∂μ := rfl
    _ = ∑' g : G, ∫⁻ a, voronoiKernel act F A g (act g⁻¹ a) ∂μ :=
          lintegral_tsum fun g => (hmeas_k g).aemeasurable
    _ = ∑' g : G, ∫⁻ x, voronoiKernel act F A g x ∂μ := by
          refine tsum_congr fun g => ?_
          exact lintegral_comp_act hact g⁻¹ (measurable_voronoiKernel hact F hA g)
    _ = ∫⁻ x, ∑' g : G, voronoiKernel act F A g x ∂μ :=
          (lintegral_tsum fun g => (measurable_voronoiKernel hact F hA g).aemeasurable).symm
    _ = ∫⁻ x, (reachSet act F A).indicator (fun _ => (1 : ENNReal)) x ∂μ := by
          refine lintegral_congr fun x => tsum_voronoiKernel_eq_indicator act F A x
    _ = μ (reachSet act F A) := by
          rw [lintegral_indicator_const hmeas_reach, one_mul]

private lemma voronoiWeight_eq_tsum_layer {G X : Type} [Group G]
    (act : G → X → X) (F : ℕ → Finset G) (A : Set X) (a : X) :
    voronoiWeight act F A a = ∑' n : ℕ, voronoiLayer act F A n a := by
  calc voronoiWeight act F A a
      = ∑' g : G, voronoiKernel act F A g (act g⁻¹ a) := rfl
    _ = ∑' g : G, ∑' n : ℕ, voronoiLayerKernel act F A n g (act g⁻¹ a) := by
          refine tsum_congr fun g => voronoiKernel_eq_tsum_layer act F A g (act g⁻¹ a)
    _ = ∑' n : ℕ, ∑' g : G, voronoiLayerKernel act F A n g (act g⁻¹ a) :=
          ENNReal.tsum_comm
    _ = ∑' n : ℕ, voronoiLayer act F A n a := rfl

private lemma measurable_voronoiLayer {G X : Type} [Group G] [Countable G] [DecidableEq G]
    [MeasurableSpace X] {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (F : ℕ → Finset G) {A : Set X} (hA : MeasurableSet A) (n : ℕ) :
    Measurable (voronoiLayer act F A n) := by
  change Measurable (fun a => ∑' g : G, voronoiLayerKernel act F A n g (act g⁻¹ a))
  exact Measurable.tsum fun g =>
    (measurable_voronoiLayerKernel hact F hA n g).comp (hact.measurePreserving g⁻¹).measurable

private lemma reachSet_eq_orbitSat {G X : Type} [Group G] {act : G → X → X}
    {F : ℕ → Finset G} (hF : IsExhausting F) (A : Set X) :
    reachSet act F A = orbitSat act A := by
  ext x
  simp only [reachSet, orbitSat, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨_, g, _, hgA⟩
    exact ⟨g, hgA⟩
  · rintro ⟨g, hgA⟩
    obtain ⟨n, hn⟩ := hF.cover g
    exact ⟨n, g, hn, hgA⟩

private lemma part1 :
    ∀ (G : Type) [Group G] [Countable G] [DecidableEq G]
      (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (act : G → X → X), IsMPAction μ act →
      ∀ (F : ℕ → Finset G), IsExhausting F →
      ∀ (A : Set X), MeasurableSet A →
        (∫⁻ a in A, voronoiWeight act F A a ∂μ = μ (orbitSat act A)) ∧
        (∫⁻ a in A, voronoiWeight act F A a ∂μ ≤ 1) ∧
        (∑' n : ℕ, ∫⁻ a in A, voronoiLayer act F A n a ∂μ = μ (orbitSat act A)) ∧
        (IsErgodicAction μ act → 0 < μ A →
          ∫⁻ a in A, voronoiWeight act F A a ∂μ = 1) := by
  intro G _ _ _ X _ μ _ act hact F hF A hA
  have h1 : ∫⁻ a in A, voronoiWeight act F A a ∂μ = μ (orbitSat act A) := by
    rw [lintegral_voronoiWeight_eq_reachSet hact F hA, reachSet_eq_orbitSat hF A]
  have h2 : ∫⁻ a in A, voronoiWeight act F A a ∂μ ≤ 1 := by
    rw [h1]
    exact prob_le_one
  have h3 : ∑' n : ℕ, ∫⁻ a in A, voronoiLayer act F A n a ∂μ = μ (orbitSat act A) := by
    rw [← lintegral_tsum (fun n => (measurable_voronoiLayer hact F hA n).aemeasurable)]
    have heq : (fun a => ∑' n : ℕ, voronoiLayer act F A n a) = voronoiWeight act F A := by
      ext a
      exact (voronoiWeight_eq_tsum_layer act F A a).symm
    rw [heq, h1]
  have h4 : IsErgodicAction μ act → 0 < μ A → ∫⁻ a in A, voronoiWeight act F A a ∂μ = 1 := by
    intro herg hpos
    rw [h1]
    have hmeas_sat : MeasurableSet (orbitSat act A) :=
      MeasurableSet.iUnion fun g => (hact.measurePreserving g).measurable hA
    have hinv_sat : ∀ g : G, act g ⁻¹' orbitSat act A = orbitSat act A := by
      intro g
      ext x
      simp only [orbitSat, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        exact ⟨k * g, by rwa [hact.mul_act]⟩
      · rintro ⟨k, hk⟩
        refine ⟨k * g⁻¹, ?_⟩
        rw [hact.mul_act, act_inv_act hact]
        exact hk
    have hsub : A ⊆ orbitSat act A := by
      intro x hx
      exact Set.mem_iUnion.mpr ⟨(1 : G), by simpa [hact.one_act] using hx⟩
    have hne0 : μ (orbitSat act A) ≠ 0 :=
      (lt_of_lt_of_le hpos (measure_mono hsub)).ne'
    rcases herg (orbitSat act A) hmeas_sat hinv_sat with h0 | h1'
    · exact (hne0 h0).elim
    · exact h1'
  exact ⟨h1, h2, h3, h4⟩

/-! ### Section 2: Exact Recovery of Classical ℤ-Kac's Lemma -/

private lemma measurePreserving_symm {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) : MeasurePreserving T.symm μ μ := by
  refine ⟨T.symm.measurable, ?_⟩
  calc Measure.map T.symm μ
      = Measure.map T.symm (Measure.map T μ) := by rw [hT.map_eq]
    _ = Measure.map (T.symm ∘ T) μ := Measure.map_map T.symm.measurable T.measurable
    _ = Measure.map id μ := by
          congr 1
          ext x
          simp
    _ = μ := Measure.map_id

private lemma measurePreserving_iterate {X : Type} [MeasurableSpace X] {μ : Measure X}
    {f : X → X} (hf : MeasurePreserving f μ μ) (n : ℕ) : MeasurePreserving (f^[n]) μ μ := by
  induction n with
  | zero => exact MeasurePreserving.id μ
  | succ n ih =>
      rw [Function.iterate_succ]
      exact ih.comp hf

private lemma zAction_ofAdd_nat {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    zAction T (Multiplicative.ofAdd (n : ℤ)) x = (T^[n]) x := by
  unfold zAction
  simp only [toAdd_ofAdd, zpow_natCast]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ih]
      rfl

private lemma zAction_ofAdd_neg_nat {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (n : ℕ) (x : X) :
    zAction T (Multiplicative.ofAdd (-(n : ℤ))) x = (T.symm^[n]) x := by
  unfold zAction
  simp only [toAdd_ofAdd, zpow_neg, zpow_natCast]
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
      rw [pow_succ', mul_inv_rev, Equiv.Perm.mul_apply, Function.iterate_succ_apply, ih]
      rfl

private lemma zAction_isMPAction {X : Type} [MeasurableSpace X] {μ : Measure X}
    {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ) : IsMPAction μ (zAction T) where
  one_act x := by
    unfold zAction
    simp
  mul_act g h x := by
    unfold zAction
    rw [toAdd_mul, zpow_add, Equiv.Perm.mul_apply]
  measurePreserving g := by
    have hg : g = Multiplicative.ofAdd (Multiplicative.toAdd g) := rfl
    rw [hg]
    rcases Int.eq_nat_or_neg (Multiplicative.toAdd g) with ⟨n, h | h⟩
    · rw [h]
      have heq : zAction T (Multiplicative.ofAdd (n : ℤ)) = (T^[n]) := by
        ext x
        exact zAction_ofAdd_nat T n x
      rw [heq]
      exact measurePreserving_iterate hT n
    · rw [h]
      have heq : zAction T (Multiplicative.ofAdd (-(n : ℤ))) = (T.symm^[n]) := by
        ext x
        exact zAction_ofAdd_neg_nat T n x
      rw [heq]
      exact measurePreserving_iterate (measurePreserving_symm hT) n

private lemma mem_oneSidedBalls_iff {n : ℕ} {g : Multiplicative ℤ} :
    g ∈ oneSidedBalls n ↔ ∃ k : ℕ, k ≤ n ∧ g = Multiplicative.ofAdd (k : ℤ) := by
  simp only [oneSidedBalls, Finset.mem_image, Finset.mem_range, Nat.lt_succ_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨k, hk, rfl⟩

private lemma reachSet_oneSidedBalls {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (A : Set X) :
    reachSet (zAction T) oneSidedBalls A = ⋃ n : ℕ, (T^[n]) ⁻¹' A := by
  ext x
  simp only [reachSet, Set.mem_iUnion, Set.mem_preimage]
  constructor
  · rintro ⟨n, g, hg, hgA⟩
    obtain ⟨k, _, rfl⟩ := mem_oneSidedBalls_iff.mp hg
    rw [zAction_ofAdd_nat] at hgA
    exact ⟨k, hgA⟩
  · rintro ⟨k, hkA⟩
    refine ⟨k, Multiplicative.ofAdd (k : ℤ), mem_oneSidedBalls_iff.mpr ⟨k, le_rfl, rfl⟩, ?_⟩
    rwa [zAction_ofAdd_nat]

private lemma nearestHits_oneSidedBalls_eq_singleton {X : Type} [MeasurableSpace X]
    (T : X ≃ᵐ X) (A : Set X) {x : X} (hx : x ∈ reachSet (zAction T) oneSidedBalls A) :
    nearestHits (zAction T) oneSidedBalls A x =
      {Multiplicative.ofAdd (hitLevel (zAction T) oneSidedBalls A x : ℤ)} := by
  set n := hitLevel (zAction T) oneSidedBalls A x
  have hsub : nearestHits (zAction T) oneSidedBalls A x ⊆ {Multiplicative.ofAdd (n : ℤ)} := by
    intro g hg
    rw [Finset.mem_singleton]
    have ⟨_, hgF, hgA⟩ := mem_nearestHits_iff.mp hg
    obtain ⟨k, hkle, rfl⟩ := mem_oneSidedBalls_iff.mp hgF
    have hkeq : k = n := by
      by_contra hne
      have hklt : k < n := lt_of_le_of_ne hkle hne
      exact hitLevel_min hx hklt (Multiplicative.ofAdd (k : ℤ))
        (mem_oneSidedBalls_iff.mpr ⟨k, le_rfl, rfl⟩) hgA
    rw [hkeq]
  obtain ⟨g₀, hg₀⟩ := nearestHits_nonempty hx
  have hg₀eq : g₀ = Multiplicative.ofAdd (n : ℤ) := Finset.mem_singleton.mp (hsub hg₀)
  refine Finset.Subset.antisymm hsub ?_
  intro g hg
  rw [Finset.mem_singleton.mp hg, ← hg₀eq]
  exact hg₀

private lemma iterate_apply_symm {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (j : ℕ) (a : X) :
    (T^[j]) ((T.symm^[j]) a) = a := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.apply_symm_apply, ih]

private lemma iterate_symm_apply {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X) (j : ℕ) (a : X) :
    (T.symm^[j]) ((T^[j]) a) = a := by
  induction j generalizing a with
  | zero => simp
  | succ j ih =>
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply', T.symm_apply_apply, ih]

private lemma iterate_symm_sub {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X)
    {j k : ℕ} (hjk : j ≤ k) (a : X) :
    (T^[j]) ((T.symm^[k]) a) = (T.symm^[k - j]) a := by
  have hk : k = j + (k - j) := (Nat.add_sub_of_le hjk).symm
  conv_lhs => rw [hk, Function.iterate_add_apply]
  exact iterate_apply_symm T j _

private lemma iterate_apply_symm_sub {X : Type} [MeasurableSpace X] (T : X ≃ᵐ X)
    {j k : ℕ} (hjk : j ≤ k) (a : X) :
    (T.symm^[j]) ((T^[k]) a) = (T^[k - j]) a := by
  have hk : k = j + (k - j) := (Nat.add_sub_of_le hjk).symm
  conv_lhs => rw [hk, Function.iterate_add_apply]
  exact iterate_symm_apply T j _

private lemma mem_nearestHits_oneSided_inv_iff {X : Type} [MeasurableSpace X]
    (T : X ≃ᵐ X) (A : Set X) {a : X} (ha : a ∈ A) (g : Multiplicative ℤ) :
    g ∈ nearestHits (zAction T) oneSidedBalls A (zAction T g⁻¹ a) ↔
      ∃ k : ℕ, g = Multiplicative.ofAdd (k : ℤ) ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ k → (T.symm^[i]) a ∉ A := by
  have hact := fun (g' : Multiplicative ℤ) =>
    zAction_ofAdd_nat T
  constructor
  · intro hg
    have ⟨hxR, hgF, _⟩ := mem_nearestHits_iff.mp hg
    have hsing := nearestHits_oneSidedBalls_eq_singleton T A hxR
    rw [hsing, Finset.mem_singleton] at hg
    set k := hitLevel (zAction T) oneSidedBalls A (zAction T g⁻¹ a)
    refine ⟨k, hg, fun i hi1 hik => ?_⟩
    have hjlt : k - i < k := Nat.sub_lt (lt_of_lt_of_le Nat.zero_lt_one (le_trans hi1 hik))
      (lt_of_lt_of_le Nat.zero_lt_one hi1)
    have hmin := hitLevel_min hxR hjlt (Multiplicative.ofAdd ((k - i : ℕ) : ℤ))
      (mem_oneSidedBalls_iff.mpr ⟨k - i, le_rfl, rfl⟩)
    rw [zAction_ofAdd_nat, hg] at hmin
    have hinv : (Multiplicative.ofAdd (k : ℤ))⁻¹ = Multiplicative.ofAdd (-(k : ℤ)) := rfl
    rw [hinv, zAction_ofAdd_neg_nat, iterate_symm_sub T (Nat.sub_le k i),
        Nat.sub_sub_self hik] at hmin
    exact hmin
  · rintro ⟨k, rfl, hno⟩
    have hinv : (Multiplicative.ofAdd (k : ℤ))⁻¹ = Multiplicative.ofAdd (-(k : ℤ)) := rfl
    set x := zAction T (Multiplicative.ofAdd (k : ℤ))⁻¹ a
    have hx_eq : x = (T.symm^[k]) a := by
      change zAction T (Multiplicative.ofAdd (-(k : ℤ))) a = (T.symm^[k]) a
      exact zAction_ofAdd_neg_nat T k a
    have hact_k : zAction T (Multiplicative.ofAdd (k : ℤ)) x ∈ A := by
      rw [zAction_ofAdd_nat, hx_eq, iterate_symm_sub T le_rfl, Nat.sub_self]
      simpa using ha
    have hxR : x ∈ reachSet (zAction T) oneSidedBalls A :=
      mem_reachSet_iff.mpr ⟨k, Multiplicative.ofAdd (k : ℤ),
        mem_oneSidedBalls_iff.mpr ⟨k, le_rfl, rfl⟩, hact_k⟩
    have hlev : hitLevel (zAction T) oneSidedBalls A x = k := by
      refine le_antisymm (hitLevel_le (mem_oneSidedBalls_iff.mpr ⟨k, le_rfl, rfl⟩) hact_k) ?_
      by_contra hlt
      push Not at hlt
      obtain ⟨g', hg'F, hg'A⟩ := hitLevel_spec hxR
      obtain ⟨j, hjle, rfl⟩ := mem_oneSidedBalls_iff.mp hg'F
      have hjlt : j < k := lt_of_le_of_lt hjle hlt
      rw [zAction_ofAdd_nat, hx_eq, iterate_symm_sub T (le_of_lt hjlt)] at hg'A
      exact hno (k - j) (Nat.sub_pos_of_lt hjlt) (Nat.sub_le k j) hg'A
    rw [nearestHits_oneSidedBalls_eq_singleton T A hxR, hlev, Finset.mem_singleton]

private lemma voronoiWeight_oneSided_eq_of_firstReturn {X : Type} [MeasurableSpace X]
    (T : X ≃ᵐ X) (A : Set X) {k : ℕ} (hk : 1 ≤ k) {a : X}
    (ha : a ∈ firstReturnSet T.symm A k) :
    voronoiWeight (zAction T) oneSidedBalls A a = (k : ENNReal) := by
  classical
  have hk0 : k ≠ 0 := Nat.pos_iff_ne_zero.mp hk
  simp only [firstReturnSet, if_neg hk0, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨haA, hret, hno⟩
  let S : Finset (Multiplicative ℤ) :=
    (Finset.range k).image (fun m : ℕ => Multiplicative.ofAdd (m : ℤ))
  have hmemS : ∀ g : Multiplicative ℤ,
      g ∈ nearestHits (zAction T) oneSidedBalls A (zAction T g⁻¹ a) ↔ g ∈ S := by
    intro g
    rw [mem_nearestHits_oneSided_inv_iff T A haA]
    simp only [S, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨m, rfl, hm⟩
      refine ⟨m, ?_, rfl⟩
      by_contra hge
      push Not at hge
      exact hm k hk hge hret
    · rintro ⟨m, hmlt, rfl⟩
      exact ⟨m, rfl, fun i hi1 him => hno i hi1 (lt_of_le_of_lt him hmlt)⟩
  unfold voronoiWeight
  rw [tsum_eq_sum (s := S)]
  · trans (∑ _g ∈ S, (1 : ENNReal))
    · refine Finset.sum_congr rfl fun g hg => ?_
      have hg' := (hmemS g).mpr hg
      rw [if_pos hg']
      have hcard : (nearestHits (zAction T) oneSidedBalls A (zAction T g⁻¹ a)).card = 1 := by
        rw [nearestHits_oneSidedBalls_eq_singleton T A (mem_nearestHits_iff.mp hg').1]
        simp
      rw [hcard]
      simp
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      have hScard : S.card = k := by
        rw [Finset.card_image_of_injective]
        · exact Finset.card_range k
        · intro m₁ m₂ h
          exact Nat.cast_injective (Multiplicative.ofAdd.injective h)
      rw [hScard]
  · intro g hg
    rw [if_neg (mt (hmemS g).mp hg)]

private lemma measurableSet_firstReturnSet {X : Type} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) {A : Set X} (hA : MeasurableSet A) (k : ℕ) :
    MeasurableSet (firstReturnSet f A k) := by
  unfold firstReturnSet
  split_ifs
  · exact MeasurableSet.empty
  · have heq : {a ∈ A | (f^[k]) a ∈ A ∧ ∀ j : ℕ, 1 ≤ j → j < k → (f^[j]) a ∉ A} =
        A ∩ ((f^[k]) ⁻¹' A) ∩ ⋂ j ∈ Finset.Ico 1 k, ((f^[j]) ⁻¹' A)ᶜ := by
      ext a
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter,
        Finset.mem_Ico, Set.mem_compl_iff]
      tauto
    rw [heq]
    refine (hA.inter (hf.iterate k hA)).inter ?_
    exact Finset.measurableSet_biInter _ fun j _ => (hf.iterate j hA).compl

private lemma pairwiseDisjoint_firstReturnSet {X : Type} (f : X → X) (A : Set X) :
    Pairwise (fun k₁ k₂ => Disjoint (firstReturnSet f A k₁) (firstReturnSet f A k₂)) := by
  intro k₁ k₂ hne
  rw [Set.disjoint_left]
  intro a h1 h2
  by_cases hk1 : k₁ = 0
  · simp [firstReturnSet, hk1] at h1
  by_cases hk2 : k₂ = 0
  · simp [firstReturnSet, hk2] at h2
  simp only [firstReturnSet, if_neg hk1, if_neg hk2, Set.mem_ofPred_eq] at h1 h2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact h2.2.2 k₁ (Nat.pos_of_ne_zero hk1) hlt h1.2.1
  · exact h1.2.2 k₂ (Nat.pos_of_ne_zero hk2) hgt h2.2.1

private lemma measure_nonRecurrent_iterate_eq_zero {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {f : X → X} (hf : MeasurePreserving f μ μ)
    {A : Set X} (hA : MeasurableSet A) :
    μ {a ∈ A | ∀ k : ℕ, 1 ≤ k → (f^[k]) a ∉ A} = 0 := by
  set N := {a ∈ A | ∀ k : ℕ, 1 ≤ k → (f^[k]) a ∉ A}
  have hN_meas : MeasurableSet N := by
    have heq : N = A ∩ ⋂ k : ℕ, ((f^[k + 1]) ⁻¹' A)ᶜ := by
      ext a
      simp only [N, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
        Set.mem_preimage]
      constructor
      · rintro ⟨ha, h⟩
        exact ⟨ha, fun k => h (k + 1) (Nat.succ_pos k)⟩
      · rintro ⟨ha, h⟩
        refine ⟨ha, fun k hk => ?_⟩
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
        exact h m
    rw [heq]
    exact hA.inter (MeasurableSet.iInter fun k => (hf.measurable.iterate (k + 1) hA).compl)
  have hdisj : Pairwise (fun i j : ℕ => Disjoint ((f^[i]) ⁻¹' N) ((f^[j]) ⁻¹' N)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    wlog hlt : i < j generalizing i j
    · exact this hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hstep : (f^[j - i]) ((f^[i]) x) = (f^[j]) x := by
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (le_of_lt hlt)]
    have hmem : (f^[j]) x ∈ A := hj.1
    rw [← hstep] at hmem
    exact hi.2 (j - i) (Nat.sub_pos_of_lt hlt) hmem
  have hmeas_pre : ∀ n : ℕ, MeasurableSet ((f^[n]) ⁻¹' N) :=
    fun n => (hf.measurable.iterate n) hN_meas
  have hbound : ∀ m : ℕ, (m : ENNReal) * μ N ≤ 1 := by
    intro m
    have hsum : ∑ n ∈ Finset.range m, μ ((f^[n]) ⁻¹' N) =
        μ (⋃ n ∈ Finset.range m, (f^[n]) ⁻¹' N) := by
      rw [measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun n _ => hmeas_pre n)]
    have hconst : ∑ n ∈ Finset.range m, μ ((f^[n]) ⁻¹' N) = (m : ENNReal) * μ N := by
      calc ∑ n ∈ Finset.range m, μ ((f^[n]) ⁻¹' N)
          = ∑ _n ∈ Finset.range m, μ N := by
              refine Finset.sum_congr rfl fun n _ => ?_
              exact (measurePreserving_iterate hf n).measure_preimage hN_meas.nullMeasurableSet
        _ = (m : ENNReal) * μ N := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hconst, hsum]
    exact prob_le_one
  by_contra hne0
  have hpos : 0 < μ N := pos_iff_ne_zero.mpr hne0
  have htop : μ N ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hreal_pos : 0 < (μ N).toReal := ENNReal.toReal_pos hne0 htop
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (μ N).toReal)
  have h1 : (1 : ℝ) < (m : ℝ) * (μ N).toReal := by
    rwa [div_lt_iff₀ hreal_pos] at hm
  have hle : ((m : ENNReal) * μ N).toReal ≤ (1 : ENNReal).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top (hbound m)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hle
  linarith

private lemma measure_firstReturnSet_symm_eq {X : Type} [MeasurableSpace X]
    {μ : Measure X} {T : X ≃ᵐ X} (hT : MeasurePreserving T μ μ)
    {A : Set X} (hA : MeasurableSet A) (k : ℕ) :
    μ (firstReturnSet T.symm A k) = μ (firstReturnSet T A k) := by
  by_cases hk0 : k = 0
  · simp [firstReturnSet, hk0]
  have hpre : (T^[k]) ⁻¹' (firstReturnSet T.symm A k) = firstReturnSet T A k := by
    ext a
    simp only [Set.mem_preimage, firstReturnSet, if_neg hk0, Set.mem_ofPred_eq]
    rw [iterate_apply_symm_sub T le_rfl, Nat.sub_self, Function.iterate_zero_apply]
    constructor
    · rintro ⟨hTk, haA, hno⟩
      refine ⟨haA, hTk, fun j hj1 hjk => ?_⟩
      have h1 : 1 ≤ k - j := Nat.sub_pos_of_lt hjk
      have h2 : k - j < k := Nat.sub_lt (Nat.pos_of_ne_zero hk0) (lt_of_lt_of_le Nat.zero_lt_one hj1)
      have h3 := hno (k - j) h1 h2
      rw [iterate_apply_symm_sub T (Nat.sub_le k j), Nat.sub_sub_self (le_of_lt hjk)] at h3
      exact h3
    · rintro ⟨haA, hTk, hno⟩
      refine ⟨hTk, haA, fun j hj1 hjk => ?_⟩
      rw [iterate_apply_symm_sub T (le_of_lt hjk)]
      exact hno (k - j) (Nat.sub_pos_of_lt hjk)
        (Nat.sub_lt (Nat.pos_of_ne_zero hk0) (lt_of_lt_of_le Nat.zero_lt_one hj1))
  rw [← hpre]
  exact ((measurePreserving_iterate hT k).measure_preimage
    (measurableSet_firstReturnSet T.symm.measurable hA k).nullMeasurableSet).symm

private lemma part2 :
    ∀ (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (T : X ≃ᵐ X), MeasurePreserving T μ μ →
      ∀ (A : Set X), MeasurableSet A →
        (∀ x ∈ reachSet (zAction T) oneSidedBalls A,
          (nearestHits (zAction T) oneSidedBalls A x).card = 1) ∧
        (∀ k : ℕ, 1 ≤ k → ∀ a ∈ firstReturnSet T.symm A k,
          voronoiWeight (zAction T) oneSidedBalls A a = (k : ENNReal)) ∧
        (∫⁻ a in A, voronoiWeight (zAction T) oneSidedBalls A a ∂μ =
          ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k)) ∧
        (∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) =
          μ (⋃ n : ℕ, (T^[n]) ⁻¹' A)) ∧
        ((∀ E : Set X, MeasurableSet E → T ⁻¹' E = E → μ E = 0 ∨ μ E = 1) →
          0 < μ A →
          ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) = 1) := by
  intro X _ μ _ T hT A hA
  have hact := zAction_isMPAction hT
  have h1 : ∀ x ∈ reachSet (zAction T) oneSidedBalls A,
      (nearestHits (zAction T) oneSidedBalls A x).card = 1 := by
    intro x hx
    rw [nearestHits_oneSidedBalls_eq_singleton T A hx, Finset.card_singleton]
  have h2 : ∀ k : ℕ, 1 ≤ k → ∀ a ∈ firstReturnSet T.symm A k,
      voronoiWeight (zAction T) oneSidedBalls A a = (k : ENNReal) :=
    fun k hk a ha => voronoiWeight_oneSided_eq_of_firstReturn T A hk ha
  have h3 : ∫⁻ a in A, voronoiWeight (zAction T) oneSidedBalls A a ∂μ =
      ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) := by
    set R := ⋃ k : ℕ, firstReturnSet T.symm A k
    set N := {a ∈ A | ∀ k : ℕ, 1 ≤ k → (T.symm^[k]) a ∉ A}
    have hR_sub : R ⊆ A := by
      refine Set.iUnion_subset fun k a ha => ?_
      by_cases hk0 : k = 0
      · simp [firstReturnSet, hk0] at ha
      · simp only [firstReturnSet, if_neg hk0, Set.mem_ofPred_eq] at ha
        exact ha.1
    have hdiff_eq : A \ R = N := by
      ext a
      simp only [Set.mem_sdiff, R, N, Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
      constructor
      · rintro ⟨haA, hnot⟩
        refine ⟨haA, fun k hk hret => ?_⟩
        classical
        have hex : ∃ m : ℕ, 1 ≤ m ∧ (T.symm^[m]) a ∈ A := ⟨k, hk, hret⟩
        set m₀ := Nat.find hex
        have hm₀ : 1 ≤ m₀ ∧ (T.symm^[m₀]) a ∈ A := Nat.find_spec hex
        have hm₀0 : m₀ ≠ 0 := Nat.pos_iff_ne_zero.mp hm₀.1
        apply hnot m₀
        simp only [firstReturnSet, if_neg hm₀0, Set.mem_ofPred_eq]
        refine ⟨haA, hm₀.2, fun j hj1 hjm => ?_⟩
        intro hjA
        exact Nat.find_min hex hjm ⟨hj1, hjA⟩
      · rintro ⟨haA, hno⟩
        refine ⟨haA, fun k hk => ?_⟩
        by_cases hk0 : k = 0
        · simp [firstReturnSet, hk0] at hk
        · simp only [firstReturnSet, if_neg hk0, Set.mem_ofPred_eq] at hk
          exact hno k (Nat.pos_of_ne_zero hk0) hk.2.1
    have hN0 : μ N = 0 :=
      measure_nonRecurrent_iterate_eq_zero (measurePreserving_symm hT) hA
    have hR_meas : MeasurableSet R :=
      MeasurableSet.iUnion fun k => measurableSet_firstReturnSet T.symm.measurable hA k
    have hsplit : ∫⁻ a in A, voronoiWeight (zAction T) oneSidedBalls A a ∂μ =
        ∫⁻ a in R, voronoiWeight (zAction T) oneSidedBalls A a ∂μ := by
      have hunion : R ∪ N = A := by
        rw [← hdiff_eq, Set.union_sdiff_cancel hR_sub]
      have hN_meas : MeasurableSet N := hdiff_eq ▸ hA.diff hR_meas
      have hRN_disj : Disjoint R N := hdiff_eq ▸ disjoint_sdiff_self_right
      rw [← hunion, lintegral_union hN_meas hRN_disj,
          Measure.restrict_eq_zero.mpr hN0, lintegral_zero_measure, add_zero]
    rw [hsplit]
    rw [lintegral_iUnion
      (fun k => measurableSet_firstReturnSet T.symm.measurable hA k)
      (pairwiseDisjoint_firstReturnSet T.symm A)]
    refine tsum_congr fun k => ?_
    by_cases hk0 : k = 0
    · simp [hk0, firstReturnSet]
    · have hk1 : 1 ≤ k := Nat.pos_of_ne_zero hk0
      calc ∫⁻ a in firstReturnSet T.symm A k,
              voronoiWeight (zAction T) oneSidedBalls A a ∂μ
          = ∫⁻ _a in firstReturnSet T.symm A k, (k : ENNReal) ∂μ :=
              setLIntegral_congr_fun (measurableSet_firstReturnSet T.symm.measurable hA k)
                fun a ha => h2 k hk1 a ha
        _ = (k : ENNReal) * μ (firstReturnSet T.symm A k) := by
              rw [setLIntegral_const]
        _ = (k : ENNReal) * μ (firstReturnSet T A k) := by
              rw [measure_firstReturnSet_symm_eq hT hA k]
  have h4 : ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) =
      μ (⋃ n : ℕ, (T^[n]) ⁻¹' A) := by
    rw [← h3, lintegral_voronoiWeight_eq_reachSet hact oneSidedBalls hA,
        reachSet_oneSidedBalls]
  have h5 : (∀ E : Set X, MeasurableSet E → T ⁻¹' E = E → μ E = 0 ∨ μ E = 1) →
      0 < μ A → ∑' k : ℕ, (k : ENNReal) * μ (firstReturnSet T A k) = 1 := by
    intro herg hpos
    rw [h4]
    set U := ⋃ n : ℕ, (T^[n]) ⁻¹' A
    set UZ := ⋃ k : ℤ, (zAction T (Multiplicative.ofAdd k)) ⁻¹' A
    have hU_meas : MeasurableSet U :=
      MeasurableSet.iUnion fun n => (hT.measurable.iterate n) hA
    have hUZ_meas : MeasurableSet UZ :=
      MeasurableSet.iUnion fun k =>
        (hact.measurePreserving (Multiplicative.ofAdd k)).measurable hA
    have hUZ_inv : T ⁻¹' UZ = UZ := by
      ext x
      simp only [UZ, Set.mem_preimage, Set.mem_iUnion]
      constructor
      · rintro ⟨k, hk⟩
        refine ⟨k + 1, ?_⟩
        have hmul : zAction T (Multiplicative.ofAdd (k + 1)) x =
            zAction T (Multiplicative.ofAdd k) (T x) := by
          have h1 : zAction T (Multiplicative.ofAdd (1 : ℤ)) x = T x := by
            simpa using zAction_ofAdd_nat T 1 x
          have hadd : Multiplicative.ofAdd (k + 1) =
              Multiplicative.ofAdd k * Multiplicative.ofAdd (1 : ℤ) := rfl
          rw [hadd, hact.mul_act, h1]
        rwa [hmul]
      · rintro ⟨k, hk⟩
        refine ⟨k - 1, ?_⟩
        have hmul : zAction T (Multiplicative.ofAdd (k - 1)) (T x) =
            zAction T (Multiplicative.ofAdd k) x := by
          have h1 : T x = zAction T (Multiplicative.ofAdd (1 : ℤ)) x := by
            simpa using (zAction_ofAdd_nat T 1 x).symm
          rw [h1, ← hact.mul_act]
          have hadd : Multiplicative.ofAdd (k - 1) * Multiplicative.ofAdd (1 : ℤ) =
              Multiplicative.ofAdd k := by
            change Multiplicative.ofAdd (k - 1 + 1) = Multiplicative.ofAdd k
            simp
          rw [hadd]
        rwa [hmul]
    have hA_sub_U : A ⊆ U := fun x hx =>
      Set.mem_iUnion.mpr ⟨0, by simpa using hx⟩
    have hU_sub_UZ : U ⊆ UZ := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨(n : ℤ), by simpa [zAction_ofAdd_nat] using hn⟩
    have hUZ_one : μ UZ = 1 := by
      have hne0 : μ UZ ≠ 0 :=
        (lt_of_lt_of_le hpos (measure_mono (hA_sub_U.trans hU_sub_UZ))).ne'
      rcases herg UZ hUZ_meas hUZ_inv with h0 | h1'
      · exact (hne0 h0).elim
      · exact h1'
    have hT_U : T ⁻¹' U ⊆ U := by
      intro x hx
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨n + 1, by simpa [Function.iterate_succ_apply] using hn⟩
    have hTm_U : ∀ m : ℕ, (T^[m]) ⁻¹' U ⊆ U := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
          intro x hx
          apply hT_U
          apply ih
          rw [Set.mem_preimage] at hx ⊢
          rwa [Function.iterate_succ_apply] at hx
    have hU_sub_symm : ∀ m : ℕ, U ⊆ (T.symm^[m]) ⁻¹' U := by
      intro m x hx
      have h1 : (T^[m]) ((T.symm^[m]) x) = x := by
        rw [iterate_symm_sub T le_rfl, Nat.sub_self, Function.iterate_zero_apply]
      have : (T.symm^[m]) x ∈ (T^[m]) ⁻¹' U := by
        simpa [h1] using hx
      exact hTm_U m this
    have hdiff_zero : ∀ m : ℕ, μ ((T.symm^[m]) ⁻¹' U \ U) = 0 := by
      intro m
      rw [measure_sdiff (hU_sub_symm m) hU_meas.nullMeasurableSet
        (ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one)]
      rw [(measurePreserving_iterate (measurePreserving_symm hT) m).measure_preimage
        hU_meas.nullMeasurableSet, tsub_self]
    have hUZ_diff_sub : UZ \ U ⊆ ⋃ m : ℕ, ((T.symm^[m]) ⁻¹' U \ U) := by
      intro x ⟨hxUZ, hxU⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hxUZ
      rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
      · exfalso
        apply hxU
        exact Set.mem_iUnion.mpr ⟨n, by simpa [zAction_ofAdd_nat] using hk⟩
      · refine Set.mem_iUnion.mpr ⟨n, ?_, hxU⟩
        rw [Set.mem_preimage]
        apply hA_sub_U
        rw [Set.mem_preimage, zAction_ofAdd_neg_nat] at hk
        exact hk
    have hUZ_diff_zero : μ (UZ \ U) = 0 := by
      refine measure_mono_null hUZ_diff_sub ?_
      exact measure_iUnion_null hdiff_zero
    have hEq : μ U = μ UZ := by
      refine le_antisymm (measure_mono hU_sub_UZ) ?_
      calc μ UZ = μ (U ∪ (UZ \ U)) := by rw [Set.union_sdiff_cancel hU_sub_UZ]
        _ ≤ μ U + μ (UZ \ U) := measure_union_le _ _
        _ = μ U := by rw [hUZ_diff_zero, add_zero]
    rw [hEq, hUZ_one]
  exact ⟨h1, h2, h3, h4, h5⟩

/-! ### Section 3: Følner L¹-Invariance & Infinite-Group Poincaré Recurrence -/

private lemma integrable_indicator_act {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {act : G → X → X} (hact : IsMPAction μ act)
    {A : Set X} (hA : MeasurableSet A) (g : G) :
    Integrable (fun x => A.indicator (fun _ => (1 : ℝ)) (act g x)) μ := by
  have heq : (fun x => A.indicator (fun _ => (1 : ℝ)) (act g x)) =
      (act g ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
    ext x
    by_cases hx : act g x ∈ A
    · simp [hx]
    · simp [hx]
  rw [heq]
  exact (integrableOn_const (hs := measure_ne_top μ _)).integrable_indicator
    ((hact.measurePreserving g).measurable hA)

private lemma integrable_empAvg {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {act : G → X → X} (hact : IsMPAction μ act)
    (K : Finset G) {A : Set X} (hA : MeasurableSet A) :
    Integrable (empAvg act K A) μ := by
  unfold empAvg
  exact (integrable_finsetSum K fun g _ => integrable_indicator_act hact hA g).const_mul _

private lemma integral_empAvg {G X : Type} [Group G] [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {act : G → X → X} (hact : IsMPAction μ act)
    {K : Finset G} (hK : K.Nonempty) {A : Set X} (hA : MeasurableSet A) :
    ∫ x, empAvg act K A x ∂μ = (μ A).toReal := by
  unfold empAvg
  rw [integral_const_mul, integral_finsetSum _ fun g _ => integrable_indicator_act hact hA g]
  have hterm : ∀ g ∈ K,
      ∫ x, A.indicator (fun _ => (1 : ℝ)) (act g x) ∂μ = (μ A).toReal := by
    intro g _
    have heq : (fun x => A.indicator (fun _ => (1 : ℝ)) (act g x)) =
        (act g ⁻¹' A).indicator (fun _ => (1 : ℝ)) := by
      ext x
      by_cases hx : act g x ∈ A <;> simp [hx]
    rw [heq, integral_indicator_const (1 : ℝ) ((hact.measurePreserving g).measurable hA),
        smul_eq_mul, mul_one]
    simp only [Measure.real]
    rw [(hact.measurePreserving g).measure_preimage hA.nullMeasurableSet]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  have hcard : (K.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.card_pos.ne'
  field_simp [hcard]

private lemma abs_empAvg_sub_le {G X : Type} [Group G] [DecidableEq G] [MeasurableSpace X]
    {μ : Measure X} {act : G → X → X} (hact : IsMPAction μ act)
    (K : Finset G) (A : Set X) (h : G) (x : X) :
    |empAvg act K A (act h x) - empAvg act K A x| ≤
      ((symmDiff (K.image (· * h)) K).card : ℝ) / (K.card : ℝ) := by
  set φ : G → ℝ := fun g => A.indicator (fun _ => (1 : ℝ)) (act g x)
  set K' : Finset G := K.image (· * h)
  have hsum_shift : ∑ g ∈ K, φ (g * h) = ∑ g ∈ K', φ g :=
    (Finset.sum_image fun _ _ _ _ heq => mul_left_injective h heq).symm
  have h1 : empAvg act K A (act h x) = ((K.card : ℝ)⁻¹) * ∑ g ∈ K', φ g := by
    unfold empAvg
    congr 1
    rw [← hsum_shift]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp [φ, hact.mul_act]
  have h2 : empAvg act K A x = ((K.card : ℝ)⁻¹) * ∑ g ∈ K, φ g := rfl
  rw [h1, h2, ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)),
      div_eq_inv_mul]
  gcongr
  have hdisj1 : Disjoint (K' \ K) (K' ∩ K) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).2
  have hdisj2 : Disjoint (K \ K') (K' ∩ K) :=
    Finset.disjoint_left.mpr fun a ha hb => (Finset.mem_sdiff.mp ha).2 (Finset.mem_inter.mp hb).1
  have hsplit1 : ∑ g ∈ K', φ g = ∑ g ∈ K' \ K, φ g + ∑ g ∈ K' ∩ K, φ g := by
    rw [← Finset.sum_union hdisj1, Finset.sdiff_union_inter]
  have hsplit2 : ∑ g ∈ K, φ g = ∑ g ∈ K \ K', φ g + ∑ g ∈ K' ∩ K, φ g := by
    rw [← Finset.sum_union hdisj2, Finset.inter_comm, Finset.sdiff_union_inter]
  rw [hsplit1, hsplit2, add_sub_add_right_eq_sub]
  have hφ_le : ∀ g : G, |φ g| ≤ 1 := by
    intro g
    by_cases hg : act g x ∈ A
    · simp [φ, hg]
    · simp [φ, hg]
  have hcard : (symmDiff K' K).card = (K' \ K).card + (K \ K').card := by
    rw [symmDiff_def, Finset.sup_eq_union, Finset.card_union_of_disjoint]
    exact disjoint_sdiff_sdiff
  calc |∑ g ∈ K' \ K, φ g - ∑ g ∈ K \ K', φ g|
      ≤ |∑ g ∈ K' \ K, φ g| + |∑ g ∈ K \ K', φ g| := abs_sub _ _
    _ ≤ ∑ g ∈ K' \ K, |φ g| + ∑ g ∈ K \ K', |φ g| :=
          add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _g ∈ K' \ K, (1 : ℝ) + ∑ _g ∈ K \ K', (1 : ℝ) :=
          add_le_add (Finset.sum_le_sum fun g _ => hφ_le g)
            (Finset.sum_le_sum fun g _ => hφ_le g)
    _ = ((K' \ K).card : ℝ) + ((K \ K').card : ℝ) := by simp
    _ = ((symmDiff K' K).card : ℝ) := by rw [hcard, Nat.cast_add]

private lemma integral_abs_empAvg_sub_le {G X : Type} [Group G] [DecidableEq G]
    [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {act : G → X → X}
    (hact : IsMPAction μ act) (K : Finset G) {A : Set X} (hA : MeasurableSet A) (h : G) :
    ∫ x, |empAvg act K A (act h x) - empAvg act K A x| ∂μ ≤
      ((symmDiff (K.image (· * h)) K).card : ℝ) / (K.card : ℝ) := by
  have hint1 : Integrable (fun x => empAvg act K A (act h x)) μ := by
    have heq : (fun x => empAvg act K A (act h x)) =
        fun x => ((K.card : ℝ)⁻¹) * ∑ g ∈ K, A.indicator (fun _ => (1 : ℝ)) (act (g * h) x) := by
      ext x
      simp [empAvg, hact.mul_act]
    rw [heq]
    exact (integrable_finsetSum K fun g _ => integrable_indicator_act hact hA (g * h)).const_mul _
  have hint_abs : Integrable (fun x => |empAvg act K A (act h x) - empAvg act K A x|) μ :=
    (hint1.sub (integrable_empAvg hact K hA)).abs
  calc ∫ x, |empAvg act K A (act h x) - empAvg act K A x| ∂μ
      ≤ ∫ _x, (((symmDiff (K.image (· * h)) K).card : ℝ) / (K.card : ℝ)) ∂μ :=
          integral_mono hint_abs (integrable_const _) (abs_empAvg_sub_le hact K A h)
    _ = ((symmDiff (K.image (· * h)) K).card : ℝ) / (K.card : ℝ) := by
          simp

private lemma isRightFolnerSeq_inv {G : Type} [Group G] [DecidableEq G]
    {F : ℕ → Finset G} (hF : IsLeftFolnerSeq F) :
    IsRightFolnerSeq (fun n => (F n).image (·⁻¹)) := by
  refine ⟨fun n => (hF.1 n).image _, fun h => ?_⟩
  have hrew : (fun n => ((symmDiff (((F n).image (·⁻¹)).image (· * h))
      ((F n).image (·⁻¹))).card : ℝ) / (((F n).image (·⁻¹)).card : ℝ)) =
      (fun n => ((symmDiff ((F n).image (h⁻¹ * ·)) (F n)).card : ℝ) / ((F n).card : ℝ)) := by
    ext n
    have himg_eq : ((F n).image (·⁻¹)).image (· * h) =
        ((F n).image (h⁻¹ * ·)).image (·⁻¹) := by
      ext x
      simp only [Finset.mem_image]
      constructor
      · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨h⁻¹ * g, ⟨g, hg, rfl⟩, by simp⟩
      · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
        exact ⟨g⁻¹, ⟨g, hg, rfl⟩, by simp⟩
    have hsymm : symmDiff (((F n).image (h⁻¹ * ·)).image (·⁻¹)) ((F n).image (·⁻¹)) =
        (symmDiff ((F n).image (h⁻¹ * ·)) (F n)).image (·⁻¹) := by
      ext x
      simp only [Finset.mem_symmDiff, Finset.mem_image]
      constructor
      · rintro (⟨⟨y, hy, rfl⟩, hnot⟩ | ⟨⟨y, hy, rfl⟩, hnot⟩)
        · refine ⟨y, Or.inl ⟨hy, fun h2 => hnot ⟨y, h2, rfl⟩⟩, rfl⟩
        · refine ⟨y, Or.inr ⟨hy, fun h2 => hnot ⟨y, h2, rfl⟩⟩, rfl⟩
      · rintro ⟨y, (⟨hy1, hy2⟩ | ⟨hy1, hy2⟩), rfl⟩
        · refine Or.inl ⟨⟨y, hy1, rfl⟩, ?_⟩
          rintro ⟨z, hz, heq⟩
          exact hy2 (inv_injective heq ▸ hz)
        · refine Or.inr ⟨⟨y, hy1, rfl⟩, ?_⟩
          rintro ⟨z, hz, heq⟩
          exact hy2 (inv_injective heq ▸ hz)
    rw [himg_eq, hsymm, Finset.card_image_of_injective _ inv_injective,
        Finset.card_image_of_injective _ inv_injective]
  rw [hrew]
  exact hF.2 h⁻¹

private noncomputable def avoidList {G : Type} [Group G] [DecidableEq G] [Infinite G]
    (K : Finset G) : ℕ → List G
  | 0 => []
  | n + 1 =>
      let prev := avoidList K n
      let forbidden : Finset G :=
        prev.toFinset.biUnion (fun g => K.image (fun k => k * g))
      prev ++ [Classical.choose (Infinite.exists_notMem_finset forbidden)]

private noncomputable def avoidSeq {G : Type} [Group G] [DecidableEq G] [Infinite G]
    (K : Finset G) (n : ℕ) : G :=
  (avoidList K (n + 1)).getLast (by simp [avoidList])

private lemma avoidSeq_mem_avoidList {G : Type} [Group G] [DecidableEq G] [Infinite G]
    (K : Finset G) {i j : ℕ} (hij : i < j) :
    avoidSeq K i ∈ avoidList K j := by
  induction j with
  | zero => exact (Nat.not_lt_zero i hij).elim
  | succ j ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hij) with rfl | hlt
      · unfold avoidSeq
        exact List.getLast_mem _
      · have hmem := ih hlt
        simp only [avoidList, List.mem_append]
        exact Or.inl hmem

private lemma avoidSeq_not_mem_mul {G : Type} [Group G] [DecidableEq G] [Infinite G]
    (K : Finset G) {i j : ℕ} (hij : i < j) {k : G} (hk : k ∈ K) :
    avoidSeq K j ≠ k * avoidSeq K i := by
  have hmem : avoidSeq K i ∈ (avoidList K j).toFinset :=
    List.mem_toFinset.mpr (avoidSeq_mem_avoidList K hij)
  have hspec := Classical.choose_spec
    (Infinite.exists_notMem_finset
      ((avoidList K j).toFinset.biUnion (fun g => K.image (fun k => k * g))))
  have hlast : avoidSeq K j =
      Classical.choose (Infinite.exists_notMem_finset
        ((avoidList K j).toFinset.biUnion (fun g => K.image (fun k => k * g)))) := by
    simp [avoidSeq, avoidList]
  intro heq
  apply hspec
  rw [Finset.mem_biUnion]
  refine ⟨avoidSeq K i, hmem, Finset.mem_image.mpr ⟨k, hk, ?_⟩⟩
  rw [← hlast, heq]

private lemma measure_nonRecurrent_group_eq_zero {G X : Type} [Group G] [Countable G]
    [DecidableEq G] [Infinite G] [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {act : G → X → X} (hact : IsMPAction μ act) {A : Set X} (hA : MeasurableSet A) :
    μ {a ∈ A | {g : G | act g a ∈ A}.Finite} = 0 := by
  let E : Finset G → Set X := fun K => {a ∈ A | ∀ g : G, g ∉ K → act g a ∉ A}
  have hcover : {a ∈ A | {g : G | act g a ∈ A}.Finite} ⊆ ⋃ K : Finset G, E K := by
    intro a ⟨haA, hfin⟩
    refine Set.mem_iUnion.mpr ⟨hfin.toFinset, haA, fun g hg hgA => ?_⟩
    exact hg (hfin.mem_toFinset.mpr hgA)
  refine measure_mono_null hcover (measure_iUnion_null fun K => ?_)
  have hE_meas : MeasurableSet (E K) := by
    have heq : E K = A ∩ ⋂ g : {g : G // g ∉ K}, (act g.1 ⁻¹' A)ᶜ := by
      ext a
      simp [E]
    rw [heq]
    exact hA.inter (MeasurableSet.iInter fun g => ((hact.measurePreserving g.1).measurable hA).compl)
  let seq := avoidSeq K
  have hdisj : Pairwise (fun i j : ℕ =>
      Disjoint (act (seq i) ⁻¹' E K) (act (seq j) ⁻¹' E K)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hi hj
    wlog hlt : i < j generalizing i j
    · exact this hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    have hnotK : seq j * (seq i)⁻¹ ∉ K := by
      intro hmem
      exact avoidSeq_not_mem_mul K hlt hmem (by simp [seq])
    have hact_eq : act (seq j * (seq i)⁻¹) (act (seq i) x) = act (seq j) x := by
      rw [hact.mul_act, act_inv_act hact]
    have hmemA : act (seq j * (seq i)⁻¹) (act (seq i) x) ∈ A := by
      rw [hact_eq]
      exact hj.1
    exact hi.2 (seq j * (seq i)⁻¹) hnotK hmemA
  have hmeas_pre : ∀ n : ℕ, MeasurableSet (act (seq n) ⁻¹' E K) :=
    fun n => (hact.measurePreserving (seq n)).measurable hE_meas
  have hbound : ∀ m : ℕ, (m : ENNReal) * μ (E K) ≤ 1 := by
    intro m
    have hsum : ∑ n ∈ Finset.range m, μ (act (seq n) ⁻¹' E K) =
        μ (⋃ n ∈ Finset.range m, act (seq n) ⁻¹' E K) :=
      (measure_biUnion_finset (fun i _ j _ hij => hdisj hij) (fun n _ => hmeas_pre n)).symm
    have hconst : ∑ n ∈ Finset.range m, μ (act (seq n) ⁻¹' E K) = (m : ENNReal) * μ (E K) := by
      calc ∑ n ∈ Finset.range m, μ (act (seq n) ⁻¹' E K)
          = ∑ _n ∈ Finset.range m, μ (E K) := by
              refine Finset.sum_congr rfl fun n _ => ?_
              exact (hact.measurePreserving (seq n)).measure_preimage hE_meas.nullMeasurableSet
        _ = (m : ENNReal) * μ (E K) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [← hconst, hsum]
    exact prob_le_one
  by_contra hne0
  have htop : μ (E K) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top prob_le_one
  have hreal_pos : 0 < (μ (E K)).toReal := ENNReal.toReal_pos hne0 htop
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (μ (E K)).toReal)
  have h1 : (1 : ℝ) < (m : ℝ) * (μ (E K)).toReal := by
    rwa [div_lt_iff₀ hreal_pos] at hm
  have hle : ((m : ENNReal) * μ (E K)).toReal ≤ (1 : ENNReal).toReal :=
    ENNReal.toReal_mono ENNReal.one_ne_top (hbound m)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_one] at hle
  linarith

private lemma part3 :
    ∀ (G : Type) [Group G] [Countable G] [DecidableEq G]
      (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (act : G → X → X), IsMPAction μ act →
      ∀ (A : Set X), MeasurableSet A →
        (∀ (K : Finset G), K.Nonempty → ∀ h : G,
          (∫ x, empAvg act K A x ∂μ = (μ A).toReal) ∧
          (∫ x, |empAvg act K A (act h x) - empAvg act K A x| ∂μ ≤
            ((symmDiff (K.image (· * h)) K).card : ℝ) / (K.card : ℝ))) ∧
        (∀ F : ℕ → Finset G, IsLeftFolnerSeq F →
          IsRightFolnerSeq (fun n => (F n).image (·⁻¹))) ∧
        (∀ F : ℕ → Finset G, IsRightFolnerSeq F → ∀ h : G,
          Tendsto
            (fun n => ∫ x, |empAvg act (F n) A (act h x) - empAvg act (F n) A x| ∂μ)
            atTop (nhds 0)) ∧
        (Infinite G → μ {a ∈ A | {g : G | act g a ∈ A}.Finite} = 0) := by
  intro G _ _ _ X _ μ _ act hact A hA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro K hK h
    exact ⟨integral_empAvg hact hK hA, integral_abs_empAvg_sub_le hact K hA h⟩
  · intro F hF
    exact isRightFolnerSeq_inv hF
  · intro F hF h
    refine squeeze_zero ?_ (fun n => integral_abs_empAvg_sub_le hact (F n) hA h) (hF.2 h)
    intro n
    exact integral_nonneg fun x => abs_nonneg _
  · intro hInf
    exact measure_nonRecurrent_group_eq_zero hact hA

/-! ### Section 4: Finite Følner Window Ordered Kac Identity -/

private lemma part4 :
    ∀ (G : Type) [Group G] [DecidableEq G]
      (X : Type) [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
      (act : G → X → X), IsMPAction μ act →
      ∀ (K : Finset G) (m : ℕ) (e : Fin m ≃ K) (A : Set X), MeasurableSet A →
        (∫⁻ a in A, orderedFirstWeight act e A a ∂μ = μ (⋃ g ∈ K, act g ⁻¹' A)) ∧
        (μ (⋃ g ∈ K, act g ⁻¹' A) ≤ 1) := by
  intro G _ _ X _ μ _ act hact K m e A hA
  classical
  let Ψ : Fin m → X → ENNReal := fun i x =>
    if act (e i : G) x ∈ A ∧ ∀ j : Fin m, j < i → act (e j : G) x ∉ A then (1 : ENNReal) else 0
  have hΨ_meas : ∀ i : Fin m, Measurable (Ψ i) := by
    intro i
    let S : Set X := (act (e i : G) ⁻¹' A) ∩
      ⋂ j ∈ (Finset.univ.filter (fun j : Fin m => j < i)), (act (e j : G) ⁻¹' A)ᶜ
    have hS_meas : MeasurableSet S :=
      ((hact.measurePreserving (e i : G)).measurable hA).inter
        (Finset.measurableSet_biInter _ fun j _ =>
          ((hact.measurePreserving (e j : G)).measurable hA).compl)
    have hEq : Ψ i = S.indicator (fun _ => (1 : ENNReal)) := by
      ext x
      by_cases hx : x ∈ S
      · rw [Set.indicator_of_mem hx]
        simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_compl_iff] at hx
        exact if_pos hx
      · rw [Set.indicator_of_notMem hx]
        refine if_neg fun h => hx ?_
        simp only [S, Set.mem_inter_iff, Set.mem_preimage, Set.mem_iInter, Finset.mem_filter,
          Finset.mem_univ, true_and, Set.mem_compl_iff]
        exact h
    rw [hEq]
    exact measurable_const.indicator hS_meas
  have hsum_Ψ : ∀ x : X, ∑ i : Fin m, Ψ i x =
      (⋃ g ∈ K, act g ⁻¹' A).indicator (fun _ => (1 : ENNReal)) x := by
    intro x
    by_cases hx : x ∈ ⋃ g ∈ K, act g ⁻¹' A
    · rw [Set.indicator_of_mem hx]
      simp only [Set.mem_iUnion, Set.mem_preimage] at hx
      obtain ⟨g, hgK, hgA⟩ := hx
      let Sx : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => act (e j : G) x ∈ A)
      have hSx_ne : Sx.Nonempty := by
        refine ⟨e.symm ⟨g, hgK⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        simpa using hgA
      set i₀ := Sx.min' hSx_ne
      have hi₀_mem : act (e i₀ : G) x ∈ A := (Finset.mem_filter.mp (Finset.min'_mem Sx hSx_ne)).2
      have hi₀_min : ∀ j : Fin m, j < i₀ → act (e j : G) x ∉ A := by
        intro j hji hjA
        have hj_mem : j ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjA⟩
        exact not_lt_of_ge (Finset.min'_le Sx j hj_mem) hji
      rw [Finset.sum_eq_single i₀]
      · exact if_pos ⟨hi₀_mem, hi₀_min⟩
      · intro i _ hine
        refine if_neg ?_
        rintro ⟨hiA, himin⟩
        have hi_mem : i ∈ Sx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiA⟩
        have hlt : i₀ < i := lt_of_le_of_ne (Finset.min'_le Sx i hi_mem) hine.symm
        exact himin i₀ hlt hi₀_mem
      · intro hnot
        exact (hnot (Finset.mem_univ i₀)).elim
    · rw [Set.indicator_of_notMem hx]
      refine Finset.sum_eq_zero fun i _ => ?_
      refine if_neg ?_
      rintro ⟨hiA, _⟩
      exact hx (Set.mem_iUnion.mpr ⟨(e i : G), Set.mem_iUnion.mpr ⟨(e i).2, hiA⟩⟩)
  have hzero_out : ∀ a : X, a ∉ A → orderedFirstWeight act e A a = 0 := by
    intro a ha
    unfold orderedFirstWeight
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [if_neg]
    rintro ⟨h1, _⟩
    rw [act_act_inv hact] at h1
    exact ha h1
  have hind : A.indicator (orderedFirstWeight act e A) = orderedFirstWeight act e A := by
    ext a
    by_cases ha : a ∈ A
    · rw [Set.indicator_of_mem ha]
    · rw [Set.indicator_of_notMem ha, hzero_out a ha]
  have hmeas_union : MeasurableSet (⋃ g ∈ K, act g ⁻¹' A) :=
    Finset.measurableSet_biUnion _ fun g _ => (hact.measurePreserving g).measurable hA
  have hEq : ∫⁻ a in A, orderedFirstWeight act e A a ∂μ = μ (⋃ g ∈ K, act g ⁻¹' A) := by
    calc ∫⁻ a in A, orderedFirstWeight act e A a ∂μ
        = ∫⁻ a, A.indicator (orderedFirstWeight act e A) a ∂μ := (lintegral_indicator hA _).symm
      _ = ∫⁻ a, orderedFirstWeight act e A a ∂μ := by rw [hind]
      _ = ∫⁻ a, ∑ i : Fin m, Ψ i (act (e i : G)⁻¹ a) ∂μ := rfl
      _ = ∑ i : Fin m, ∫⁻ a, Ψ i (act (e i : G)⁻¹ a) ∂μ :=
            lintegral_finsetSum _ fun i _ =>
              (hΨ_meas i).comp (hact.measurePreserving (e i : G)⁻¹).measurable
      _ = ∑ i : Fin m, ∫⁻ x, Ψ i x ∂μ := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact lintegral_comp_act hact (e i : G)⁻¹ (hΨ_meas i)
      _ = ∫⁻ x, ∑ i : Fin m, Ψ i x ∂μ :=
            (lintegral_finsetSum _ fun i _ => hΨ_meas i).symm
      _ = ∫⁻ x, (⋃ g ∈ K, act g ⁻¹' A).indicator (fun _ => (1 : ENNReal)) x ∂μ :=
            lintegral_congr hsum_Ψ
      _ = μ (⋃ g ∈ K, act g ⁻¹' A) := by
            rw [lintegral_indicator_const hmeas_union, one_mul]
  exact ⟨hEq, prob_le_one⟩

/-! ### Section 5: Sharpness / Necessity of the Voronoi Multiplicity Splitting Factor -/

private lemma zmod2Uniform_isProb : IsProbabilityMeasure zmod2Uniform := by
  refine ⟨?_⟩
  unfold zmod2Uniform
  rw [Measure.smul_apply, smul_eq_mul, Measure.count_univ, ENat.card_eq_coe_fintype_card,
      ZMod.card 2]
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma zmod2Act_isMPAction : IsMPAction zmod2Uniform zmod2Act where
  one_act x := by simp [zmod2Act]
  mul_act g h x := by
    simp [zmod2Act]
    ring
  measurePreserving g := by
    refine ⟨measurable_of_countable _, ?_⟩
    unfold zmod2Uniform
    rw [Measure.map_smul]
    congr 1
    let e : ZMod 2 ≃ᵐ ZMod 2 :=
      { toFun := zmod2Act g
        invFun := zmod2Act g⁻¹
        left_inv := fun x => by
          simp only [zmod2Act, toAdd_inv, Int.cast_neg]
          ring
        right_inv := fun x => by
          simp only [zmod2Act, toAdd_inv, Int.cast_neg]
          ring
        measurable_toFun := measurable_of_countable _
        measurable_invFun := measurable_of_countable _ }
    have hcount : Measure.map e Measure.count = Measure.count := by
      refine Measure.ext_of_singleton fun y => ?_
      rw [Measure.map_apply e.measurable (measurableSet_singleton y)]
      have hpre : e ⁻¹' {y} = {e.symm y} := by
        ext x
        simp [e.eq_symm_apply]
      rw [hpre, Measure.count_singleton, Measure.count_singleton]
    exact hcount

private lemma zmod2Act_isErgodic : IsErgodicAction zmod2Uniform zmod2Act := by
  intro E _ hinv
  have h1 : ∀ x : ZMod 2, x ∈ E ↔ x + 1 ∈ E := by
    intro x
    have h := Set.ext_iff.mp (hinv (Multiplicative.ofAdd (1 : ℤ))) x
    simpa [zmod2Act] using h.symm
  by_cases h0 : (0 : ZMod 2) ∈ E
  · right
    have hE : E = Set.univ := by
      ext x
      simp only [Set.mem_univ, iff_true]
      fin_cases x
      · exact h0
      · exact (h1 0).mp h0
    rw [hE]
    exact zmod2Uniform_isProb.measure_univ
  · left
    have hE : E = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false]
      fin_cases x
      · exact h0
      · intro h1mem
        have : (1 : ZMod 2) + 1 = 0 := by decide
        have h0' := (h1 1).mp h1mem
        rw [this] at h0'
        exact h0 h0'
    rw [hE, measure_empty]

private lemma symBalls_isExhausting : IsExhausting symBalls where
  one_mem_zero := by
    unfold symBalls
    rw [Finset.mem_image]
    exact ⟨0, by simp, rfl⟩
  mono n := by
    intro g hg
    unfold symBalls at hg ⊢
    rcases Finset.mem_image.mp hg with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    refine Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  cover g := by
    refine ⟨(Multiplicative.toAdd g).natAbs, ?_⟩
    unfold symBalls
    refine Finset.mem_image.mpr ⟨Multiplicative.toAdd g, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
    · omega
    · omega

private lemma symBalls_isLeftFolner : IsLeftFolnerSeq symBalls := by
  refine ⟨fun n => ⟨1, ?_⟩, fun g => ?_⟩
  · unfold symBalls
    exact Finset.mem_image.mpr ⟨0, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  · set c : ℤ := Multiplicative.toAdd g
    have hbound : ∀ n : ℕ,
        ((symmDiff ((symBalls n).image (g * ·)) (symBalls n)).card : ℝ) /
          ((symBalls n).card : ℝ) ≤ (4 * (c.natAbs : ℝ)) / (2 * (n : ℝ) + 1) := by
      intro n
      have hcard_ball : (symBalls n).card = 2 * n + 1 := by
        unfold symBalls
        rw [Finset.card_image_of_injective _ Multiplicative.ofAdd.injective, Int.card_Icc]
        omega
      have hsub : symmDiff ((symBalls n).image (g * ·)) (symBalls n) ⊆
          ((Finset.Icc (-(n : ℤ) - c.natAbs) (-(n : ℤ) + c.natAbs - 1)) ∪
           (Finset.Icc ((n : ℤ) - c.natAbs + 1) ((n : ℤ) + c.natAbs))).image
            Multiplicative.ofAdd := by
        intro x hx
        have hIcc_img : (symBalls n).image (g * ·) =
            (Finset.Icc (c - n) (c + n)).image Multiplicative.ofAdd := by
          ext y
          simp only [symBalls, Finset.mem_image, Finset.mem_Icc]
          constructor
          · rintro ⟨_, ⟨k, hk, rfl⟩, rfl⟩
            exact ⟨c + k, ⟨by omega, by omega⟩, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            refine ⟨Multiplicative.ofAdd (k - c), ⟨k - c, ⟨by omega, by omega⟩, rfl⟩, ?_⟩
            change Multiplicative.ofAdd (c + (k - c)) = Multiplicative.ofAdd k
            congr 1
            omega
        rw [hIcc_img] at hx
        rw [Finset.mem_symmDiff] at hx
        have hc_abs : -(c.natAbs : ℤ) ≤ c ∧ c ≤ (c.natAbs : ℤ) := ⟨by omega, by omega⟩
        rw [Finset.mem_image]
        rcases hx with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
          rw [Finset.mem_Icc] at hk
          have hk_out : ¬ (-(n : ℤ) ≤ k ∧ k ≤ n) := by
            intro h
            exact h2 (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr h, rfl⟩)
          refine ⟨k, Finset.mem_union.mpr ?_, rfl⟩
          by_cases hle : k < -(n : ℤ)
          · left
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · right
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
        · rcases Finset.mem_image.mp h1 with ⟨k, hk, rfl⟩
          rw [Finset.mem_Icc] at hk
          have hk_out : ¬ (c - n ≤ k ∧ k ≤ c + n) := by
            intro h
            exact h2 (Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr h, rfl⟩)
          refine ⟨k, Finset.mem_union.mpr ?_, rfl⟩
          by_cases hle : k < c - n
          · left
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          · right
            exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hcard_symm : (symmDiff ((symBalls n).image (g * ·)) (symBalls n)).card ≤
          4 * c.natAbs := by
        calc (symmDiff ((symBalls n).image (g * ·)) (symBalls n)).card
            ≤ (((Finset.Icc (-(n : ℤ) - c.natAbs) (-(n : ℤ) + c.natAbs - 1)) ∪
                (Finset.Icc ((n : ℤ) - c.natAbs + 1) ((n : ℤ) + c.natAbs))).image
                  Multiplicative.ofAdd).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc (-(n : ℤ) - c.natAbs) (-(n : ℤ) + c.natAbs - 1) ∪
                Finset.Icc ((n : ℤ) - c.natAbs + 1) ((n : ℤ) + c.natAbs)).card :=
                Finset.card_image_le
          _ ≤ (Finset.Icc (-(n : ℤ) - c.natAbs) (-(n : ℤ) + c.natAbs - 1)).card +
                (Finset.Icc ((n : ℤ) - c.natAbs + 1) ((n : ℤ) + c.natAbs)).card :=
                Finset.card_union_le _ _
          _ ≤ 4 * c.natAbs := by
                rw [Int.card_Icc, Int.card_Icc]
                omega
      rw [hcard_ball]
      push_cast
      gcongr
      exact_mod_cast hcard_symm
    have htend : Tendsto (fun n : ℕ => (4 * (c.natAbs : ℝ)) / (2 * (n : ℝ) + 1))
        atTop (nhds 0) := by
      have hden : Tendsto (fun n : ℕ => 2 * (n : ℝ) + 1) atTop atTop :=
        (Tendsto.const_mul_atTop (by norm_num : (0 : ℝ) < 2) tendsto_natCast_atTop_atTop).atTop_add
          tendsto_const_nhds
      exact tendsto_const_nhds.div_atTop hden
    exact squeeze_zero (fun n => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) hbound htend

private lemma nearestHits_zmod2_zero :
    nearestHits zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2)) 0 =
      {Multiplicative.ofAdd (0 : ℤ)} := by
  have hxR : (0 : ZMod 2) ∈ reachSet zmod2Act symBalls ({0} : Set (ZMod 2)) := by
    refine mem_reachSet_iff.mpr ⟨0, Multiplicative.ofAdd (0 : ℤ), ?_, by simp [zmod2Act]⟩
    exact symBalls_isExhausting.one_mem_zero
  have hlev : hitLevel zmod2Act symBalls ({0} : Set (ZMod 2)) 0 = 0 :=
    Nat.eq_zero_of_le_zero (hitLevel_le symBalls_isExhausting.one_mem_zero (by simp [zmod2Act]))
  ext g
  rw [mem_nearestHits_iff, hlev, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hgF, _⟩
    unfold symBalls at hgF
    rcases Finset.mem_image.mp hgF with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hk0 : k = 0 := by omega
    rw [hk0]
  · rintro rfl
    exact ⟨hxR, symBalls_isExhausting.one_mem_zero, by simp [zmod2Act]⟩

private lemma nearestHits_zmod2_one :
    nearestHits zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2)) 1 =
      {Multiplicative.ofAdd (-1 : ℤ), Multiplicative.ofAdd (1 : ℤ)} := by
  have h1_mem : Multiplicative.ofAdd (1 : ℤ) ∈ symBalls 1 := by
    unfold symBalls
    exact Finset.mem_image.mpr ⟨1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hm1_mem : Multiplicative.ofAdd (-1 : ℤ) ∈ symBalls 1 := by
    unfold symBalls
    exact Finset.mem_image.mpr ⟨-1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, rfl⟩
  have hact1 : zmod2Act (Multiplicative.ofAdd (1 : ℤ)) 1 = 0 := by
    simp [zmod2Act]
    decide
  have hactm1 : zmod2Act (Multiplicative.ofAdd (-1 : ℤ)) 1 = 0 := by
    simp [zmod2Act]
    decide
  have hxR : (1 : ZMod 2) ∈ reachSet zmod2Act symBalls ({0} : Set (ZMod 2)) :=
    mem_reachSet_iff.mpr ⟨1, Multiplicative.ofAdd (1 : ℤ), h1_mem, by simp [hact1]⟩
  have hlev : hitLevel zmod2Act symBalls ({0} : Set (ZMod 2)) 1 = 1 := by
    refine le_antisymm (hitLevel_le h1_mem (by simp [hact1])) ?_
    by_contra hlt
    push Not at hlt
    have hlev0 : hitLevel zmod2Act symBalls ({0} : Set (ZMod 2)) 1 = 0 := by omega
    obtain ⟨g, hgF, hgA⟩ := hitLevel_spec hxR
    rw [hlev0] at hgF
    unfold symBalls at hgF
    rcases Finset.mem_image.mp hgF with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hk0 : k = 0 := by omega
    subst hk0
    simp [zmod2Act] at hgA
  ext g
  rw [mem_nearestHits_iff, hlev, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hgF, hgA⟩
    unfold symBalls at hgF
    rcases Finset.mem_image.mp hgF with ⟨k, hk, rfl⟩
    rw [Finset.mem_Icc] at hk
    have hcases : k = -1 ∨ k = 0 ∨ k = 1 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact Or.inl rfl
    · simp [zmod2Act] at hgA
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hxR, hm1_mem, Set.mem_singleton_iff.mpr hactm1⟩
    · exact ⟨hxR, h1_mem, Set.mem_singleton_iff.mpr hact1⟩

private lemma zmod2_nearestHits_inv_mem_iff (g : Multiplicative ℤ) :
    g ∈ nearestHits zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2)) (zmod2Act g⁻¹ 0) ↔
      g ∈ ({Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (-1 : ℤ),
            Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) := by
  have hcases : zmod2Act g⁻¹ 0 = 0 ∨ zmod2Act g⁻¹ 0 = 1 := by
    generalize zmod2Act g⁻¹ 0 = y
    fin_cases y
    · exact Or.inl rfl
    · exact Or.inr rfl
  constructor
  · intro hg
    rcases hcases with h0 | h1
    · rw [h0, nearestHits_zmod2_zero, Finset.mem_singleton] at hg
      simp [hg]
    · rw [h1, nearestHits_zmod2_one, Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> simp
  · intro hg
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl
    · have h0 : zmod2Act (Multiplicative.ofAdd (0 : ℤ))⁻¹ 0 = 0 := by simp [zmod2Act]
      rw [h0, nearestHits_zmod2_zero]
      simp
    · have h1 : zmod2Act (Multiplicative.ofAdd (-1 : ℤ))⁻¹ 0 = 1 := by simp [zmod2Act]
      rw [h1, nearestHits_zmod2_one]
      simp
    · have h1 : zmod2Act (Multiplicative.ofAdd (1 : ℤ))⁻¹ 0 = 1 := by simp [zmod2Act]
      rw [h1, nearestHits_zmod2_one]
      simp

private lemma part5 :
    IsProbabilityMeasure zmod2Uniform ∧
    IsMPAction zmod2Uniform zmod2Act ∧
    IsErgodicAction zmod2Uniform zmod2Act ∧
    IsExhausting symBalls ∧
    IsLeftFolnerSeq symBalls ∧
    (∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
      voronoiWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 1) ∧
    (∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
      naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 3 / 2) ∧
    ((1 : ENNReal) < ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
      naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform) := by
  classical
  let S : Finset (Multiplicative ℤ) :=
    {Multiplicative.ofAdd (0 : ℤ), Multiplicative.ofAdd (-1 : ℤ), Multiplicative.ofAdd (1 : ℤ)}
  have hmeas0 : zmod2Uniform ({(0 : ZMod 2)} : Set (ZMod 2)) = (2 : ENNReal)⁻¹ := by
    unfold zmod2Uniform
    rw [Measure.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]
  have hnem11 : Multiplicative.ofAdd (-1 : ℤ) ≠ Multiplicative.ofAdd (1 : ℤ) := by decide
  have hnot0 : Multiplicative.ofAdd (0 : ℤ) ∉
      ({Multiplicative.ofAdd (-1 : ℤ), Multiplicative.ofAdd (1 : ℤ)} :
        Finset (Multiplicative ℤ)) := by decide
  have hnotm1 : Multiplicative.ofAdd (-1 : ℤ) ∉
      ({Multiplicative.ofAdd (1 : ℤ)} : Finset (Multiplicative ℤ)) := by decide
  have hcard1 : (nearestHits zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2))
      (zmod2Act (Multiplicative.ofAdd (0 : ℤ))⁻¹ 0)).card = 1 := by
    have h0 : zmod2Act (Multiplicative.ofAdd (0 : ℤ))⁻¹ 0 = 0 := by simp [zmod2Act]
    rw [h0, nearestHits_zmod2_zero]
    simp
  have hcardm1 : (nearestHits zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2))
      (zmod2Act (Multiplicative.ofAdd (-1 : ℤ))⁻¹ 0)).card = 2 := by
    have h1 : zmod2Act (Multiplicative.ofAdd (-1 : ℤ))⁻¹ 0 = 1 := by simp [zmod2Act]
    rw [h1, nearestHits_zmod2_one, Finset.card_pair hnem11]
  have hcardp1 : (nearestHits zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2))
      (zmod2Act (Multiplicative.ofAdd (1 : ℤ))⁻¹ 0)).card = 2 := by
    have h1 : zmod2Act (Multiplicative.ofAdd (1 : ℤ))⁻¹ 0 = 1 := by simp [zmod2Act]
    rw [h1, nearestHits_zmod2_one, Finset.card_pair hnem11]
  have hm0 := (zmod2_nearestHits_inv_mem_iff (Multiplicative.ofAdd (0 : ℤ))).mpr (by decide)
  have hmm1 := (zmod2_nearestHits_inv_mem_iff (Multiplicative.ofAdd (-1 : ℤ))).mpr (by decide)
  have hmp1 := (zmod2_nearestHits_inv_mem_iff (Multiplicative.ofAdd (1 : ℤ))).mpr (by decide)
  have hvor0 : voronoiWeight zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2)) 0 = 2 := by
    unfold voronoiWeight
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_insert hnot0, Finset.sum_insert hnotm1, Finset.sum_singleton]
      rw [if_pos hm0, if_pos hmm1, if_pos hmp1, hcard1, hcardm1, hcardp1]
      simp only [Nat.cast_one, inv_one, Nat.cast_ofNat]
      rw [ENNReal.inv_two_add_inv_two]
      norm_num
    · intro g hg
      rw [if_neg (mt (zmod2_nearestHits_inv_mem_iff g).mp hg)]
  have hnaive0 : naiveWeight zmod2Act symBalls ({(0 : ZMod 2)} : Set (ZMod 2)) 0 = 3 := by
    unfold naiveWeight
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_insert hnot0, Finset.sum_insert hnotm1, Finset.sum_singleton]
      rw [if_pos hm0, if_pos hmm1, if_pos hmp1]
      norm_num
    · intro g hg
      rw [if_neg (mt (zmod2_nearestHits_inv_mem_iff g).mp hg)]
  have hvor_int : ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
      voronoiWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 1 := by
    calc ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
            voronoiWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform
        = ∫⁻ _a in ({(0 : ZMod 2)} : Set (ZMod 2)), (2 : ENNReal) ∂zmod2Uniform :=
            setLIntegral_congr_fun (measurableSet_singleton 0) fun a ha => by
              rw [Set.mem_singleton_iff.mp ha, hvor0]
      _ = 2 * zmod2Uniform {(0 : ZMod 2)} := setLIntegral_const _ _
      _ = 1 := by
            rw [hmeas0]
            exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have hnaive_int : ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
      naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform = 3 / 2 := by
    calc ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
            naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform
        = ∫⁻ _a in ({(0 : ZMod 2)} : Set (ZMod 2)), (3 : ENNReal) ∂zmod2Uniform :=
            setLIntegral_congr_fun (measurableSet_singleton 0) fun a ha => by
              rw [Set.mem_singleton_iff.mp ha, hnaive0]
      _ = 3 * zmod2Uniform {(0 : ZMod 2)} := setLIntegral_const _ _
      _ = 3 / 2 := by rw [hmeas0, div_eq_mul_inv]
  have hstrict : (1 : ENNReal) < ∫⁻ a in ({(0 : ZMod 2)} : Set (ZMod 2)),
      naiveWeight zmod2Act symBalls {(0 : ZMod 2)} a ∂zmod2Uniform := by
    rw [hnaive_int]
    have hlt : ((2 : ENNReal) : ENNReal) < 3 := by norm_num
    calc (1 : ENNReal) = 2 / 2 := (ENNReal.div_self (by norm_num) (by norm_num)).symm
      _ < 3 / 2 := ENNReal.div_lt_div_right (by norm_num) (by norm_num) hlt
  exact ⟨zmod2Uniform_isProb, zmod2Act_isMPAction, zmod2Act_isErgodic,
    symBalls_isExhausting, symBalls_isLeftFolner, hvor_int, hnaive_int, hstrict⟩

end OMA.P_mo_263026

theorem OMA.solution : type_of% @OMA.S_mo_263026.main :=
  ⟨OMA.P_mo_263026.part1, OMA.P_mo_263026.part2, OMA.P_mo_263026.part3,
   OMA.P_mo_263026.part4, OMA.P_mo_263026.part5⟩

