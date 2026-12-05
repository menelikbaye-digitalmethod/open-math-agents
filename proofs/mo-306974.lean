import OMAStatements.S_mo_306974
import Mathlib

namespace OMA.Mo306974Proof

open OMA.S_mo_306974 MeasureTheory ProbabilityTheory Set Finset
open scoped BigOperators ENNReal

section MeasurePart

open scoped Classical

private lemma siteLaw_prescribed {V : Type*} [Fintype V] (p : unitInterval)
    (S T : Finset V) (hdisj : Disjoint S T) :
    ((SitePercolation.siteLaw (V := V) p) {ω | SitePercolation.prescribed S T ω}).toReal =
      (p : ℝ) ^ S.card * (1 - (p : ℝ)) ^ T.card := by
  let f : V → Set Bool := fun i =>
    if i ∈ S then ({true} : Set Bool) else if i ∈ T then {false} else Set.univ
  have hset : {ω : V → Bool | SitePercolation.prescribed S T ω} = Set.univ.pi f := by
    ext ω
    simp only [Set.mem_ofPred_eq, SitePercolation.prescribed, Set.mem_pi, Set.mem_univ,
      forall_const, f]
    constructor
    · rintro ⟨hS, hT⟩ i
      by_cases hiS : i ∈ S
      · simp [hiS, hS i hiS]
      · by_cases hiT : i ∈ T
        · simp [hiS, hiT, hT i hiT]
        · simp [hiS, hiT]
    · intro h
      refine ⟨fun i hiS => ?_, fun i hiT => ?_⟩
      · have := h i
        simpa [hiS] using this
      · have hiS : i ∉ S := Finset.disjoint_right.mp hdisj hiT
        have := h i
        simpa [hiS, hiT] using this
  rw [hset, SitePercolation.siteLaw, Measure.pi_pi, ENNReal.toReal_prod]
  have hfac : ∀ i : V,
      ((bernoulliMeasure true false p) (f i)).toReal =
        (if i ∈ S then (p : ℝ) else 1) * (if i ∈ T then (1 - (p : ℝ)) else 1) := by
    intro i
    change (bernoulliMeasure true false p).real (f i) = _
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := Finset.disjoint_left.mp hdisj hiS
      simp [f, hiS, hiT, bernoulliMeasure_real_apply_of_mem_of_notMem]
    · by_cases hiT : i ∈ T
      · simp [f, hiS, hiT, bernoulliMeasure_real_apply_of_notMem_of_mem]
      · simp [f, hiS, hiT, bernoulliMeasure_real_apply_of_mem_of_mem]
  simp_rw [hfac, Finset.prod_mul_distrib]
  simp [Finset.prod_ite_mem]

private lemma measurableSet_prescribed {V : Type*} [Fintype V]
    (S T : Finset V) (hdisj : Disjoint S T) :
    MeasurableSet {ω : V → Bool | SitePercolation.prescribed S T ω} := by
  let f : V → Set Bool := fun i =>
    if i ∈ S then ({true} : Set Bool) else if i ∈ T then {false} else Set.univ
  have hset : {ω : V → Bool | SitePercolation.prescribed S T ω} = Set.univ.pi f := by
    ext ω
    simp only [Set.mem_ofPred_eq, SitePercolation.prescribed, Set.mem_pi, Set.mem_univ,
      forall_const, f]
    constructor
    · rintro ⟨hS, hT⟩ i
      by_cases hiS : i ∈ S
      · simp [hiS, hS i hiS]
      · by_cases hiT : i ∈ T
        · simp [hiS, hiT, hT i hiT]
        · simp [hiS, hiT]
    · intro h
      refine ⟨fun i hiS => ?_, fun i hiT => ?_⟩
      · have := h i
        simpa [hiS] using this
      · have hiS : i ∉ S := Finset.disjoint_right.mp hdisj hiT
        have := h i
        simpa [hiS, hiT] using this
  rw [hset]
  exact MeasurableSet.univ_pi fun _ => MeasurableSet.of_discrete

private lemma disjoint_shift_boundary (d : Site) (A : Shape) :
    Disjoint (shift d A) (shift d (boundary A)) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [shift, Finset.mem_image] at hz1 hz2
  rcases hz1 with ⟨a, ha, rfl⟩
  rcases hz2 with ⟨b, hb, hab⟩
  have hba : b = a := add_left_cancel hab
  subst hba
  exact (Finset.mem_sdiff.mp hb).2 ha

private lemma disjoint_event_subtypes (L : ℕ) (A : Shape) (d : Site) :
    Disjoint ((shift d A).subtype (· ∈ AnimalBulk.window L))
      ((shift d (boundary A)).subtype (· ∈ AnimalBulk.window L)) := by
  rw [Finset.disjoint_left]
  intro z hz1 hz2
  rw [Finset.mem_subtype] at hz1 hz2
  exact Finset.disjoint_left.mp (disjoint_shift_boundary d A) hz1 hz2

private lemma measurableSet_event (L : ℕ) (A : Shape) (d : Site) :
    MeasurableSet (AnimalBulk.event L A d) :=
  measurableSet_prescribed _ _ (disjoint_event_subtypes L A d)

private lemma isProbabilityMeasure_siteLaw {V : Type*} [Fintype V] (p : unitInterval) :
    IsProbabilityMeasure (SitePercolation.siteLaw (V := V) p) := by
  unfold SitePercolation.siteLaw
  infer_instance

private lemma meanCount_eq_sum (k : ℕ) (p : unitInterval) (L : ℕ) :
    AnimalBulk.meanCount k p L =
      ∑ A ∈ animals k,
        ∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal := by
  have _ : IsProbabilityMeasure (SitePercolation.siteLaw (V := ↥(AnimalBulk.window L)) p) :=
    isProbabilityMeasure_siteLaw p
  unfold AnimalBulk.meanCount AnimalBulk.countAt
  have hfun : ∀ ω : ↥(AnimalBulk.window L) → Bool,
      ((∑ A ∈ animals k,
        ((AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2).filter
          (fun d => ω ∈ AnimalBulk.event L A d)).card : ℕ) : ℝ) =
      ∑ A ∈ animals k,
        ∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          (AnimalBulk.event L A d).indicator (1 : (↥(AnimalBulk.window L) → Bool) → ℝ) ω := by
    intro ω
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    by_cases h : ω ∈ AnimalBulk.event L A d <;> simp [h]
  simp_rw [hfun]
  have hint_ind : ∀ A d,
      Integrable ((AnimalBulk.event L A d).indicator (1 : (↥(AnimalBulk.window L) → Bool) → ℝ))
        (SitePercolation.siteLaw (V := ↥(AnimalBulk.window L)) p) := fun A d =>
    (integrable_indicator_iff (measurableSet_event L A d)).mpr (integrable_const (1 : ℝ)).integrableOn
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun A _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [integral_indicator_one (measurableSet_event L A d)]
      rfl
    · intro d _
      exact hint_ind A d
  · intro A _
    exact integrable_finsetSum _ fun d _ => hint_ind A d

end MeasurePart

section LimitPart

open scoped Classical

private lemma card_shift (d : Site) (A : Shape) : (shift d A).card = A.card := by
  unfold shift
  exact Finset.card_image_of_injective A (add_right_injective d)

private lemma mem_animals_card : ∀ {k : ℕ} {A : Shape}, A ∈ animals k → A.card = k
  | 0, _, h => by simp [animals] at h
  | 1, A, h => by
    simp [animals] at h
    subst h
    simp
  | k + 2, A, h => by
    simp only [animals, Finset.mem_biUnion, Finset.mem_image] at h
    rcases h with ⟨B, hB, z, hz, rfl⟩
    have hcardB : B.card = k + 1 := mem_animals_card hB
    have hznot : z ∉ B := (Finset.mem_sdiff.mp hz).2
    rw [canon, card_shift, Finset.card_insert_of_notMem hznot, hcardB]

private lemma tight_canon {B : Shape} (hB : B.Nonempty) :
    ∃ w h, AnimalBulk.Tight (canon B) w h := by
  have hBx : (B.image Prod.fst).Nonempty := hB.image Prod.fst
  have hBy : (B.image Prod.snd).Nonempty := hB.image Prod.snd
  let x0 : ℤ := (B.image Prod.fst).min' hBx
  let y0 : ℤ := (B.image Prod.snd).min' hBy
  have hcanon : canon B = shift (-x0, -y0) B := by
    simp [canon, lower, hBx, hBy, x0, y0]
  have hnonempty : (canon B).Nonempty := by
    rw [hcanon]
    exact hB.image _
  have hCx : ((canon B).image Prod.fst).Nonempty := hnonempty.image Prod.fst
  have hCy : ((canon B).image Prod.snd).Nonempty := hnonempty.image Prod.snd
  let mx : ℤ := ((canon B).image Prod.fst).max' hCx
  let my : ℤ := ((canon B).image Prod.snd).max' hCy
  have hge0 : ∀ z ∈ canon B, 0 ≤ z.1 ∧ 0 ≤ z.2 := by
    intro z hz
    rw [hcanon, shift, Finset.mem_image] at hz
    rcases hz with ⟨b, hb, rfl⟩
    have h1 : x0 ≤ b.1 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.fst hb)
    have h2 : y0 ≤ b.2 := Finset.min'_le _ _ (Finset.mem_image_of_mem Prod.snd hb)
    exact ⟨by simp only [Prod.fst_add]; omega, by simp only [Prod.snd_add]; omega⟩
  have hxmin : ∃ z ∈ canon B, z.1 = 0 := by
    have hx0mem : x0 ∈ B.image Prod.fst := Finset.min'_mem _ hBx
    rcases Finset.mem_image.mp hx0mem with ⟨b, hb, hb1⟩
    refine ⟨(-x0, -y0) + b, ?_, by simp [hb1]⟩
    rw [hcanon, shift]
    exact Finset.mem_image_of_mem _ hb
  have hymin : ∃ z ∈ canon B, z.2 = 0 := by
    have hy0mem : y0 ∈ B.image Prod.snd := Finset.min'_mem _ hBy
    rcases Finset.mem_image.mp hy0mem with ⟨b, hb, hb2⟩
    refine ⟨(-x0, -y0) + b, ?_, by simp [hb2]⟩
    rw [hcanon, shift]
    exact Finset.mem_image_of_mem _ hb
  have hmx_nonneg : 0 ≤ mx := by
    rcases hxmin with ⟨z, hz, hz1⟩
    have := Finset.le_max' ((canon B).image Prod.fst) z.1 (Finset.mem_image_of_mem Prod.fst hz)
    omega
  have hmy_nonneg : 0 ≤ my := by
    rcases hymin with ⟨z, hz, hz2⟩
    have := Finset.le_max' ((canon B).image Prod.snd) z.2 (Finset.mem_image_of_mem Prod.snd hz)
    omega
  let w : ℕ := (mx + 1).toNat
  let h : ℕ := (my + 1).toNat
  have hw : (w : ℤ) = mx + 1 := Int.toNat_of_nonneg (by omega)
  have hh : (h : ℤ) = my + 1 := Int.toNat_of_nonneg (by omega)
  refine ⟨w, h, ?_⟩
  refine ⟨?_, hxmin, hymin, ?_, ?_⟩
  · intro z hz
    have h0 := hge0 z hz
    have h1 : z.1 ≤ mx := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.fst hz)
    have h2 : z.2 ≤ my := Finset.le_max' _ _ (Finset.mem_image_of_mem Prod.snd hz)
    omega
  · rcases Finset.mem_image.mp (Finset.max'_mem _ hCx) with ⟨z, hz, hz1⟩
    exact ⟨z, hz, by omega⟩
  · rcases Finset.mem_image.mp (Finset.max'_mem _ hCy) with ⟨z, hz, hz2⟩
    exact ⟨z, hz, by omega⟩

private lemma mem_animals_tight : ∀ {k : ℕ} {A : Shape}, A ∈ animals k →
    ∃ w h, AnimalBulk.Tight A w h
  | 0, _, h => by simp [animals] at h
  | 1, A, h => by
    simp [animals] at h
    subst h
    refine ⟨1, 1, ?_⟩
    exact ⟨fun z hz => by simp at hz; subst hz; omega,
      ⟨(0, 0), by simp, rfl⟩, ⟨(0, 0), by simp, rfl⟩,
      ⟨(0, 0), by simp, by norm_num⟩, ⟨(0, 0), by simp, by norm_num⟩⟩
  | k + 2, A, h => by
    simp only [animals, Finset.mem_biUnion, Finset.mem_image] at h
    rcases h with ⟨B, _, z, _, rfl⟩
    exact tight_canon (Finset.insert_nonempty z B)

private lemma sides_tight {k : ℕ} {A : Shape} (hA : A ∈ animals k) :
    AnimalBulk.Tight A (AnimalBulk.sides A).1 (AnimalBulk.sides A).2 := by
  have hex : ∃ w h, AnimalBulk.Tight A w h := mem_animals_tight hA
  unfold AnimalBulk.sides
  rw [dif_pos hex]
  exact hex.choose_spec.choose_spec

private lemma card_subtype_of_subset {s t : Finset Site} (hst : s ⊆ t) :
    (s.subtype (· ∈ t)).card = s.card := by
  rw [Finset.card_subtype]
  have hfilt : s.filter (· ∈ t) = s := Finset.filter_eq_self.mpr fun x hx => hst hx
  rw [hfilt]

private lemma event_prob_interior {k : ℕ} {A : Shape} (hA : A ∈ animals k) (p : unitInterval)
    (L : ℕ) {d : Site}
    (hd1 : 1 ≤ d.1) (hd2 : d.1 < (L : ℤ) - ((AnimalBulk.sides A).1 : ℤ))
    (hd3 : 1 ≤ d.2) (hd4 : d.2 < (L : ℤ) - ((AnimalBulk.sides A).2 : ℤ)) :
    ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal =
      (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card := by
  have ht := sides_tight hA
  have hsubA : shift d A ⊆ AnimalBulk.window L := by
    intro u hu
    rw [shift, Finset.mem_image] at hu
    rcases hu with ⟨z, hz, rfl⟩
    have hbox := ht.box z hz
    simp only [AnimalBulk.window, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
    omega
  have hsubB : shift d (boundary A) ⊆ AnimalBulk.window L := by
    intro u hu
    rw [shift, Finset.mem_image] at hu
    rcases hu with ⟨y, hy, rfl⟩
    have hyu := (Finset.mem_sdiff.mp hy).1
    rw [Finset.mem_biUnion] at hyu
    rcases hyu with ⟨z, hz, hyz⟩
    rw [shift, Finset.mem_image] at hyz
    rcases hyz with ⟨o, ho, rfl⟩
    have hbox := ht.box z hz
    have ho1 : -1 ≤ o.1 ∧ o.1 ≤ 1 := by
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have ho2 : -1 ≤ o.2 ∧ o.2 ≤ 1 := by
      simp only [offsets, Finset.mem_insert, Finset.mem_singleton] at ho
      rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    simp only [AnimalBulk.window, Finset.mem_product, Finset.mem_Ico, Prod.fst_add, Prod.snd_add]
    omega
  unfold AnimalBulk.event
  rw [siteLaw_prescribed p _ _ (disjoint_event_subtypes L A d)]
  rw [card_subtype_of_subset hsubA, card_subtype_of_subset hsubB,
    card_shift, card_shift, mem_animals_card hA]

private lemma tendsto_sub_div_nat (c : ℝ) :
    Filter.Tendsto (fun L : ℕ => ((L : ℝ) - c) / (L : ℝ)) Filter.atTop (nhds 1) := by
  have hdiv : Filter.Tendsto (fun L : ℕ => c / (L : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hsub : Filter.Tendsto (fun L : ℕ => 1 - c / (L : ℝ)) Filter.atTop (nhds (1 - 0)) :=
    tendsto_const_nhds.sub hdiv
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop 0] with L hL
  have hL0 : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL)
  field_simp [hL0]

private lemma tendsto_shape_density {k : ℕ} {A : Shape} (hA : A ∈ animals k) (p : unitInterval) :
    Filter.Tendsto
      (fun L : ℕ =>
        (∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal) / (L : ℝ) ^ 2)
      Filter.atTop (nhds ((p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card)) := by
  set w : ℕ := (AnimalBulk.sides A).1
  set h : ℕ := (AnimalBulk.sides A).2
  set c : ℝ := (p : ℝ) ^ k * (1 - (p : ℝ)) ^ (boundary A).card
  let intSet (L : ℕ) : Finset Site :=
    (Finset.Ico (1 : ℤ) ((L : ℤ) - (w : ℤ))) ×ˢ (Finset.Ico (1 : ℤ) ((L : ℤ) - (h : ℤ)))
  let lo (L : ℕ) : ℝ :=
    (((L : ℝ) - ((w : ℝ) + 1)) / (L : ℝ)) * (((L : ℝ) - ((h : ℝ) + 1)) / (L : ℝ)) * c
  let err (L : ℕ) : ℝ :=
    (((L : ℝ) - ((w : ℝ) - 1)) / (L : ℝ)) * (((L : ℝ) - ((h : ℝ) - 1)) / (L : ℝ)) -
    (((L : ℝ) - ((w : ℝ) + 1)) / (L : ℝ)) * (((L : ℝ) - ((h : ℝ) + 1)) / (L : ℝ))
  let hi (L : ℕ) : ℝ := lo L + err L
  have hlo_t : Filter.Tendsto lo Filter.atTop (nhds c) := by
    have h1 := ((tendsto_sub_div_nat ((w : ℝ) + 1)).mul
      (tendsto_sub_div_nat ((h : ℝ) + 1))).mul_const c
    simpa [lo] using h1
  have herr_t : Filter.Tendsto err Filter.atTop (nhds 0) := by
    have h1 := (tendsto_sub_div_nat ((w : ℝ) - 1)).mul (tendsto_sub_div_nat ((h : ℝ) - 1))
    have h2 := (tendsto_sub_div_nat ((w : ℝ) + 1)).mul (tendsto_sub_div_nat ((h : ℝ) + 1))
    simpa [err] using h1.sub h2
  have hhi_t : Filter.Tendsto hi Filter.atTop (nhds c) := by
    simpa [hi] using hlo_t.add herr_t
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_t hhi_t ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (w + h + 2)] with L hL
    have hsub : intSet L ⊆ AnimalBulk.placements L w h := by
      intro d hd
      simp only [intSet, AnimalBulk.placements, Finset.mem_product, Finset.mem_Ico] at hd ⊢
      omega
    have hcard_int : ((intSet L).card : ℝ) =
        ((L : ℝ) - ((w : ℝ) + 1)) * ((L : ℝ) - ((h : ℝ) + 1)) := by
      have h1 : (intSet L).card = (L - w - 1) * (L - h - 1) := by
        simp only [intSet, Finset.card_product, Int.card_Ico]
        have he1 : (((L : ℤ) - (w : ℤ) - 1).toNat) = L - w - 1 := by omega
        have he2 : (((L : ℤ) - (h : ℤ) - 1).toNat) = L - h - 1 := by omega
        rw [he1, he2]
      rw [h1, Nat.cast_mul]
      have hw1 : w + 1 ≤ L := by omega
      have hh1 : h + 1 ≤ L := by omega
      have he1 : ((L - w - 1 : ℕ) : ℝ) = (L : ℝ) - ((w : ℝ) + 1) := by
        rw [Nat.sub_sub, Nat.cast_sub hw1, Nat.cast_add, Nat.cast_one]
      have he2 : ((L - h - 1 : ℕ) : ℝ) = (L : ℝ) - ((h : ℝ) + 1) := by
        rw [Nat.sub_sub, Nat.cast_sub hh1, Nat.cast_add, Nat.cast_one]
      rw [he1, he2]
    have hsum_int :
        ∑ d ∈ intSet L, ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal =
          ((intSet L).card : ℝ) * c := by
      have hconst : ∀ d ∈ intSet L,
          ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal = c := by
        intro d hd
        simp only [intSet, Finset.mem_product, Finset.mem_Ico] at hd
        exact event_prob_interior hA p L hd.1.1 hd.1.2 hd.2.1 hd.2.2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hsum_le :
        ((intSet L).card : ℝ) * c ≤
          ∑ d ∈ AnimalBulk.placements L w h,
            ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal := by
      rw [← hsum_int]
      exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => ENNReal.toReal_nonneg
    have hLpos : 0 < L := by omega
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    have hlo_eq : lo L = ((intSet L).card : ℝ) * c / (L : ℝ) ^ 2 := by
      rw [hcard_int]
      dsimp only [lo]
      ring
    rw [hlo_eq]
    exact div_le_div_of_nonneg_right hsum_le (le_of_lt hL2)
  · filter_upwards [Filter.eventually_ge_atTop (w + h + 2)] with L hL
    have hsub : intSet L ⊆ AnimalBulk.placements L w h := by
      intro d hd
      simp only [intSet, AnimalBulk.placements, Finset.mem_product, Finset.mem_Ico] at hd ⊢
      omega
    have hcard_int : ((intSet L).card : ℝ) =
        ((L : ℝ) - ((w : ℝ) + 1)) * ((L : ℝ) - ((h : ℝ) + 1)) := by
      have h1 : (intSet L).card = (L - w - 1) * (L - h - 1) := by
        simp only [intSet, Finset.card_product, Int.card_Ico]
        have he1 : (((L : ℤ) - (w : ℤ) - 1).toNat) = L - w - 1 := by omega
        have he2 : (((L : ℤ) - (h : ℤ) - 1).toNat) = L - h - 1 := by omega
        rw [he1, he2]
      rw [h1, Nat.cast_mul]
      have hw1 : w + 1 ≤ L := by omega
      have hh1 : h + 1 ≤ L := by omega
      have he1 : ((L - w - 1 : ℕ) : ℝ) = (L : ℝ) - ((w : ℝ) + 1) := by
        rw [Nat.sub_sub, Nat.cast_sub hw1, Nat.cast_add, Nat.cast_one]
      have he2 : ((L - h - 1 : ℕ) : ℝ) = (L : ℝ) - ((h : ℝ) + 1) := by
        rw [Nat.sub_sub, Nat.cast_sub hh1, Nat.cast_add, Nat.cast_one]
      rw [he1, he2]
    have hcard_pl : ((AnimalBulk.placements L w h).card : ℝ) =
        ((L : ℝ) - ((w : ℝ) - 1)) * ((L : ℝ) - ((h : ℝ) - 1)) := by
      have h1 : (AnimalBulk.placements L w h).card = (L + 1 - w) * (L + 1 - h) := by
        simp only [AnimalBulk.placements, Finset.card_product, Int.card_Ico, sub_zero]
        have he1 : (((L : ℤ) + 1 - (w : ℤ)).toNat) = L + 1 - w := by omega
        have he2 : (((L : ℤ) + 1 - (h : ℤ)).toNat) = L + 1 - h := by omega
        rw [he1, he2]
      rw [h1, Nat.cast_mul]
      have hw1 : w ≤ L + 1 := by omega
      have hh1 : h ≤ L + 1 := by omega
      have he1 : ((L + 1 - w : ℕ) : ℝ) = (L : ℝ) - ((w : ℝ) - 1) := by
        rw [Nat.cast_sub hw1, Nat.cast_add, Nat.cast_one]; ring
      have he2 : ((L + 1 - h : ℕ) : ℝ) = (L : ℝ) - ((h : ℝ) - 1) := by
        rw [Nat.cast_sub hh1, Nat.cast_add, Nat.cast_one]; ring
      rw [he1, he2]
    have hsplit := Finset.sum_sdiff hsub (f := fun d =>
      ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal)
    have hsum_int :
        ∑ d ∈ intSet L, ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal =
          ((intSet L).card : ℝ) * c := by
      have hconst : ∀ d ∈ intSet L,
          ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal = c := by
        intro d hd
        simp only [intSet, Finset.mem_product, Finset.mem_Ico] at hd
        exact event_prob_interior hA p L hd.1.1 hd.1.2 hd.2.1 hd.2.2
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    have hsum_bdr :
        ∑ d ∈ AnimalBulk.placements L w h \ intSet L,
          ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal ≤
        ((AnimalBulk.placements L w h \ intSet L).card : ℝ) := by
      calc
        ∑ d ∈ AnimalBulk.placements L w h \ intSet L,
            ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal
          ≤ ∑ _d ∈ AnimalBulk.placements L w h \ intSet L, (1 : ℝ) := by
            refine Finset.sum_le_sum fun d _ => ?_
            have _ : IsProbabilityMeasure (SitePercolation.siteLaw (V := ↥(AnimalBulk.window L)) p) :=
              isProbabilityMeasure_siteLaw p
            have hle1 : (SitePercolation.siteLaw (V := ↥(AnimalBulk.window L)) p)
                (AnimalBulk.event L A d) ≤ 1 := by
              calc
                (SitePercolation.siteLaw p) (AnimalBulk.event L A d)
                  ≤ (SitePercolation.siteLaw p) Set.univ := measure_mono (Set.subset_univ _)
                _ = 1 := measure_univ
            exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hle1)
        _ = ((AnimalBulk.placements L w h \ intSet L).card : ℝ) := by simp
    have hcard_diff :
        ((AnimalBulk.placements L w h \ intSet L).card : ℝ) =
          ((AnimalBulk.placements L w h).card : ℝ) - ((intSet L).card : ℝ) := by
      rw [Finset.card_sdiff_of_subset hsub, Nat.cast_sub (Finset.card_le_card hsub)]
    have htot_le :
        ∑ d ∈ AnimalBulk.placements L w h,
          ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal ≤
        ((intSet L).card : ℝ) * c +
          (((AnimalBulk.placements L w h).card : ℝ) - ((intSet L).card : ℝ)) := by
      linarith [hsplit, hsum_int, hsum_bdr, hcard_diff]
    have hLpos : 0 < L := by omega
    have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
    have hhi_eq :
        hi L = (((intSet L).card : ℝ) * c +
          (((AnimalBulk.placements L w h).card : ℝ) - ((intSet L).card : ℝ))) / (L : ℝ) ^ 2 := by
      rw [hcard_int, hcard_pl]
      dsimp only [hi, lo, err]
      ring
    rw [hhi_eq]
    exact div_le_div_of_nonneg_right htot_le (le_of_lt hL2)

private lemma tendsto_meanCount_div_sq (k : ℕ) (p : unitInterval) :
    Filter.Tendsto (fun L : ℕ => AnimalBulk.meanCount k p L / (L : ℝ) ^ 2)
      Filter.atTop (nhds (density k p)) := by
  have hfun : (fun L : ℕ => AnimalBulk.meanCount k p L / (L : ℝ) ^ 2) =
      fun L : ℕ => ∑ A ∈ animals k,
        (∑ d ∈ AnimalBulk.placements L (AnimalBulk.sides A).1 (AnimalBulk.sides A).2,
          ((SitePercolation.siteLaw p) (AnimalBulk.event L A d)).toReal) / (L : ℝ) ^ 2 := by
    funext L
    rw [meanCount_eq_sum, Finset.sum_div]
  rw [hfun]
  unfold density
  exact tendsto_finsetSum _ fun A hA => tendsto_shape_density hA p

end LimitPart

section ComputableAnimals

private def siteLt (a b : Site) : Bool :=
  decide (a.1 < b.1) || (decide (a.1 = b.1) && decide (a.2 < b.2))

private lemma siteLt_irrefl (a : Site) : siteLt a a = false := by
  simp [siteLt]

private lemma siteLt_trans {a b c : Site} (h1 : siteLt a b = true) (h2 : siteLt b c = true) :
    siteLt a c = true := by
  simp only [siteLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h1 h2 ⊢
  omega

private lemma siteLt_total {a b : Site} (h1 : siteLt a b = false) (h2 : siteLt b a = false) :
    a = b := by
  simp only [siteLt, Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not] at h1 h2
  ext <;> omega

private lemma siteLt_shift (d a b : Site) :
    siteLt (d.1 + a.1, d.2 + a.2) (d.1 + b.1, d.2 + b.2) = siteLt a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [siteLt, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  omega

private def listLt : List Site → List Site → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs =>
    if siteLt a b then true
    else if siteLt b a then false
    else listLt as bs

private lemma listLt_irrefl : ∀ l : List Site, listLt l l = false
  | [] => rfl
  | a :: as => by simp [listLt, siteLt_irrefl, listLt_irrefl as]

private lemma listLt_trans : ∀ {l₁ l₂ l₃ : List Site},
    listLt l₁ l₂ = true → listLt l₂ l₃ = true → listLt l₁ l₃ = true
  | [], [], _, h1, _ => by simp [listLt] at h1
  | [], _ :: _, [], _, h2 => by simp [listLt] at h2
  | [], _ :: _, _ :: _, _, _ => rfl
  | _ :: _, [], _, h1, _ => by simp [listLt] at h1
  | _ :: _, _ :: _, [], _, h2 => by simp [listLt] at h2
  | a :: as, b :: bs, c :: cs, h1, h2 => by
    simp only [listLt] at h1 h2 ⊢
    cases hab : siteLt a b <;> cases hba : siteLt b a <;>
    cases hbc : siteLt b c <;> cases hcb : siteLt c b
    · have e1 : a = b := siteLt_total hab hba
      have e2 : b = c := siteLt_total hbc hcb
      subst e1; subst e2
      simp only [hab, Bool.false_eq_true, ↓reduceIte] at h1 h2 ⊢
      exact listLt_trans h1 h2
    · simp [hbc, hcb] at h2
    · have e1 : a = b := siteLt_total hab hba
      subst e1
      simp [hbc]
    · exact absurd (siteLt_trans hbc hcb) (by rw [siteLt_irrefl]; decide)
    · simp [hab, hba] at h1
    · simp [hab, hba] at h1
    · simp [hab, hba] at h1
    · simp [hab, hba] at h1
    · have e2 : b = c := siteLt_total hbc hcb
      subst e2
      simp [hab]
    · simp [hbc, hcb] at h2
    · simp [siteLt_trans hab hbc]
    · exact absurd (siteLt_trans hbc hcb) (by rw [siteLt_irrefl]; decide)
    · exact absurd (siteLt_trans hab hba) (by rw [siteLt_irrefl]; decide)
    · exact absurd (siteLt_trans hab hba) (by rw [siteLt_irrefl]; decide)
    · exact absurd (siteLt_trans hab hba) (by rw [siteLt_irrefl]; decide)
    · exact absurd (siteLt_trans hab hba) (by rw [siteLt_irrefl]; decide)

private lemma listLt_total : ∀ {l₁ l₂ : List Site},
    listLt l₁ l₂ = false → listLt l₂ l₁ = false → l₁ = l₂
  | [], [], _, _ => rfl
  | [], _ :: _, h1, _ => by simp [listLt] at h1
  | _ :: _, [], _, h2 => by simp [listLt] at h2
  | a :: as, b :: bs, h1, h2 => by
    simp only [listLt] at h1 h2
    cases hab : siteLt a b <;> cases hba : siteLt b a
    · have e : a = b := siteLt_total hab hba
      subst e
      simp only [hab, Bool.false_eq_true, ↓reduceIte] at h1 h2
      rw [listLt_total h1 h2]
    · simp [hba] at h2
    · simp [hab] at h1
    · simp [hab] at h1

private def insSite (z : Site) : List Site → List Site
  | [] => [z]
  | a :: as =>
    if siteLt z a then z :: a :: as
    else if siteLt a z then a :: insSite z as
    else a :: as

private lemma mem_insSite (z y : Site) : ∀ l : List Site,
    y ∈ insSite z l ↔ y = z ∨ y ∈ l
  | [] => by simp [insSite]
  | a :: as => by
    unfold insSite
    cases hza : siteLt z a
    · cases haz : siteLt a z
      · have e : z = a := siteLt_total hza haz
        subst e
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        tauto
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_insSite z y as]
        tauto
    · simp only [↓reduceIte, List.mem_cons]

private lemma pairwise_insSite (z : Site) : ∀ {l : List Site},
    l.Pairwise (fun a b => siteLt a b = true) →
      (insSite z l).Pairwise (fun a b => siteLt a b = true)
  | [], _ => by simp [insSite]
  | a :: as, hp => by
    rw [List.pairwise_cons] at hp
    unfold insSite
    cases hza : siteLt z a
    · cases haz : siteLt a z
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        exact hp
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun y hy => ?_, pairwise_insSite z hp.2⟩
        rcases (mem_insSite z y as).mp hy with rfl | hyas
        · exact haz
        · exact hp.1 y hyas
    · simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨fun y hy => ?_, hp.1, hp.2⟩
      rcases List.mem_cons.mp hy with rfl | hyas
      · exact hza
      · exact siteLt_trans hza (hp.1 y hyas)

private lemma nodup_of_pairwise_site {l : List Site}
    (hp : l.Pairwise (fun a b => siteLt a b = true)) : l.Nodup :=
  hp.imp fun h he => by subst he; rw [siteLt_irrefl] at h; exact Bool.noConfusion h

private lemma eq_of_pairwise_site {l₁ l₂ : List Site}
    (h1 : l₁.Pairwise (fun a b => siteLt a b = true))
    (h2 : l₂.Pairwise (fun a b => siteLt a b = true))
    (hmem : ∀ x, x ∈ l₁ ↔ x ∈ l₂) : l₁ = l₂ := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil => rfl
    | cons b bs => exact absurd ((hmem b).mpr (List.mem_cons_self ..)) (List.not_mem_nil)
  | cons a as ih =>
    cases l₂ with
    | nil => exact absurd ((hmem a).mp (List.mem_cons_self ..)) (List.not_mem_nil)
    | cons b bs =>
      rw [List.pairwise_cons] at h1 h2
      have hab : a = b := by
        have ha : a ∈ b :: bs := (hmem a).mp (List.mem_cons_self ..)
        have hb : b ∈ a :: as := (hmem b).mpr (List.mem_cons_self ..)
        rcases List.mem_cons.mp ha with rfl | habs
        · rfl
        · rcases List.mem_cons.mp hb with rfl | hbas
          · rfl
          · have hlt1 : siteLt b a = true := h2.1 a habs
            have hlt2 : siteLt a b = true := h1.1 b hbas
            exact absurd (siteLt_trans hlt1 hlt2) (by rw [siteLt_irrefl]; decide)
      subst hab
      congr 1
      refine ih h1.2 h2.2 fun x => ?_
      constructor
      · intro hx
        have hne : x ≠ a := fun h => by
          subst h; have := h1.1 x hx; rw [siteLt_irrefl] at this; exact Bool.noConfusion this
        rcases List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx)) with rfl | hxb
        · exact absurd rfl hne
        · exact hxb
      · intro hx
        have hne : x ≠ a := fun h => by
          subst h; have := h2.1 x hx; rw [siteLt_irrefl] at this; exact Bool.noConfusion this
        rcases List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx)) with rfl | hxa
        · exact absurd rfl hne
        · exact hxa

private def sortSites (l : List Site) : List Site :=
  l.foldr insSite []

private lemma mem_sortSites (l : List Site) (y : Site) :
    y ∈ sortSites l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortSites]
  | cons a as ih =>
    simp only [sortSites, List.foldr_cons, mem_insSite, List.mem_cons]
    exact or_congr_right ih

private lemma pairwise_sortSites (l : List Site) :
    (sortSites l).Pairwise (fun a b => siteLt a b = true) := by
  induction l with
  | nil => simp [sortSites]
  | cons a as ih => exact pairwise_insSite a ih

private def offsetsL : List Site :=
  [(-1,-1),(-1,0),(-1,1),(0,-1),(0,1),(1,-1),(1,0),(1,1)]

private lemma mem_offsetsL (z : Site) : z ∈ offsetsL ↔ z ∈ offsets := by
  simp [offsetsL, offsets]

private def shiftL (d : Site) (l : List Site) : List Site :=
  l.map (fun z => (d.1 + z.1, d.2 + z.2))

private lemma mem_shiftL (d : Site) (l : List Site) (u : Site) :
    u ∈ shiftL d l ↔ ∃ z ∈ l, d + z = u := by
  simp [shiftL, Prod.add_def]

private lemma pairwise_shiftL (d : Site) {l : List Site}
    (hp : l.Pairwise (fun a b => siteLt a b = true)) :
    (shiftL d l).Pairwise (fun a b => siteLt a b = true) := by
  rw [shiftL, List.pairwise_map]
  exact hp.imp fun h => by simpa [siteLt_shift] using h

private def boundaryL (l : List Site) : List Site :=
  sortSites ((l.flatMap (fun z => shiftL z offsetsL)).filter (fun w => decide (w ∉ l)))

private lemma toFinset_boundaryL (l : List Site) :
    (boundaryL l).toFinset = boundary l.toFinset := by
  ext u
  simp only [List.mem_toFinset, boundaryL, mem_sortSites, List.mem_filter, List.mem_flatMap,
    mem_shiftL, mem_offsetsL, decide_eq_true_eq,
    boundary, Finset.mem_sdiff, Finset.mem_biUnion, shift, Finset.mem_image]

private lemma card_boundary_toFinset (l : List Site) :
    (boundary l.toFinset).card = (boundaryL l).length := by
  have hnodup : (boundaryL l).Nodup := nodup_of_pairwise_site (pairwise_sortSites _)
  rw [← toFinset_boundaryL, List.toFinset_card_of_nodup hnodup]

private def minList (f : Site → ℤ) : List Site → ℤ
  | [] => 0
  | [a] => f a
  | a :: b :: bs => min (f a) (minList f (b :: bs))

private lemma minList_eq_lower (f : Site → ℤ) : ∀ l : List Site,
    minList f l = lower (l.toFinset.image f)
  | [] => by simp [minList, lower]
  | [a] => by simp [minList, lower]
  | a :: b :: bs => by
    have hne : ((b :: bs).toFinset.image f).Nonempty :=
      ⟨f b, Finset.mem_image_of_mem f (by simp)⟩
    have himg : (a :: b :: bs).toFinset.image f =
        insert (f a) ((b :: bs).toFinset.image f) := by
      simp [List.toFinset_cons, Finset.image_insert]
    have hne2 : (insert (f a) ((b :: bs).toFinset.image f)).Nonempty :=
      Finset.insert_nonempty _ _
    rw [minList, minList_eq_lower f (b :: bs), himg]
    simp only [lower, dif_pos hne, dif_pos hne2]
    exact (Finset.min'_insert (f a) ((b :: bs).toFinset.image f) hne).symm

private def canonL (l : List Site) : List Site :=
  shiftL (-(minList Prod.fst l), -(minList Prod.snd l)) l

private lemma toFinset_canonL (l : List Site) :
    (canonL l).toFinset = canon l.toFinset := by
  ext u
  simp only [canonL, canon, List.mem_toFinset, mem_shiftL, shift, Finset.mem_image,
    minList_eq_lower]

private lemma pairwise_canonL {l : List Site}
    (hp : l.Pairwise (fun a b => siteLt a b = true)) :
    (canonL l).Pairwise (fun a b => siteLt a b = true) :=
  pairwise_shiftL _ hp

private def insList (x : List Site) : List (List Site) → List (List Site)
  | [] => [x]
  | a :: as =>
    if listLt x a then x :: a :: as
    else if listLt a x then a :: insList x as
    else a :: as

private lemma mem_insList (x y : List Site) : ∀ l : List (List Site),
    y ∈ insList x l ↔ y = x ∨ y ∈ l
  | [] => by simp [insList]
  | a :: as => by
    unfold insList
    cases hxa : listLt x a
    · cases hax : listLt a x
      · have e : x = a := listLt_total hxa hax
        subst e
        simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
        tauto
      · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, mem_insList x y as]
        tauto
    · simp only [↓reduceIte, List.mem_cons]

private lemma pairwise_insList (x : List Site) : ∀ {l : List (List Site)},
    l.Pairwise (fun a b => listLt a b = true) →
      (insList x l).Pairwise (fun a b => listLt a b = true)
  | [], _ => by simp [insList]
  | a :: as, hp => by
    rw [List.pairwise_cons] at hp
    unfold insList
    cases hxa : listLt x a
    · cases hax : listLt a x
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        exact hp
      · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
        refine ⟨fun y hy => ?_, pairwise_insList x hp.2⟩
        rcases (mem_insList x y as).mp hy with rfl | hyas
        · exact hax
        · exact hp.1 y hyas
    · simp only [↓reduceIte, List.pairwise_cons]
      refine ⟨fun y hy => ?_, hp.1, hp.2⟩
      rcases List.mem_cons.mp hy with rfl | hyas
      · exact hxa
      · exact listLt_trans hxa (hp.1 y hyas)

private def sortLists (l : List (List Site)) : List (List Site) :=
  l.foldr insList []

private lemma mem_sortLists (l : List (List Site)) (y : List Site) :
    y ∈ sortLists l ↔ y ∈ l := by
  induction l with
  | nil => simp [sortLists]
  | cons a as ih =>
    simp only [sortLists, List.foldr_cons, mem_insList, List.mem_cons]
    exact or_congr_right ih

private lemma pairwise_sortLists (l : List (List Site)) :
    (sortLists l).Pairwise (fun a b => listLt a b = true) := by
  induction l with
  | nil => simp [sortLists]
  | cons a as ih => exact pairwise_insList a ih

private def mergeCons (x : List Site) (xs : List (List Site))
    (mxs : List (List Site) → List (List Site)) : List (List Site) → List (List Site)
  | [] => x :: xs
  | y :: ys =>
    if listLt x y then x :: mxs (y :: ys)
    else if listLt y x then y :: mergeCons x xs mxs ys
    else x :: mxs ys

private def mergeSorted : List (List Site) → List (List Site) → List (List Site)
  | [], ys => ys
  | x :: xs, ys => mergeCons x xs (mergeSorted xs) ys

private lemma mem_mergeSorted (z : List Site) :
    ∀ (xs ys : List (List Site)),
      z ∈ mergeSorted xs ys ↔ z ∈ xs ∨ z ∈ ys := by
  intro xs
  induction xs with
  | nil => intro ys; simp [mergeSorted]
  | cons x xs ihx =>
    intro ys
    induction ys with
    | nil => simp [mergeSorted, mergeCons]
    | cons y ys ihy =>
      change z ∈ (if listLt x y then x :: mergeSorted xs (y :: ys)
        else if listLt y x then y :: mergeSorted (x :: xs) ys
        else x :: mergeSorted xs ys) ↔ _
      cases hxy : listLt x y
      · cases hyx : listLt y x
        · have e : x = y := listLt_total hxy hyx
          subst e
          simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ihx ys]
          tauto
        · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons, ihy]
          tauto
      · simp only [↓reduceIte, List.mem_cons, ihx (y :: ys)]
        tauto

private lemma pairwise_mergeSorted :
    ∀ {xs ys : List (List Site)},
      xs.Pairwise (fun a b => listLt a b = true) →
      ys.Pairwise (fun a b => listLt a b = true) →
      (mergeSorted xs ys).Pairwise (fun a b => listLt a b = true) := by
  intro xs
  induction xs with
  | nil => intro ys _ hy; simpa [mergeSorted] using hy
  | cons x xs ihx =>
    intro ys hx hy
    induction ys with
    | nil => simpa [mergeSorted, mergeCons] using hx
    | cons y ys ihy =>
      have hx' := List.pairwise_cons.mp hx
      have hy' := List.pairwise_cons.mp hy
      change (if listLt x y then x :: mergeSorted xs (y :: ys)
        else if listLt y x then y :: mergeSorted (x :: xs) ys
        else x :: mergeSorted xs ys).Pairwise (fun a b => listLt a b = true)
      cases hxy : listLt x y
      · cases hyx : listLt y x
        · have e : x = y := listLt_total hxy hyx
          subst e
          simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ihx hx'.2 hy'.2⟩
          rcases (mem_mergeSorted z xs ys).mp hz with hzx | hzy
          · exact hx'.1 z hzx
          · exact hy'.1 z hzy
        · simp only [Bool.false_eq_true, ↓reduceIte, List.pairwise_cons]
          refine ⟨fun z hz => ?_, ihy hy'.2⟩
          rcases (mem_mergeSorted z (x :: xs) ys).mp hz with hzx | hzy
          · rcases List.mem_cons.mp hzx with rfl | hzxs
            · exact hyx
            · exact listLt_trans hyx (hx'.1 z hzxs)
          · exact hy'.1 z hzy
      · simp only [↓reduceIte, List.pairwise_cons]
        refine ⟨fun z hz => ?_, ihx hx'.2 hy⟩
        rcases (mem_mergeSorted z xs (y :: ys)).mp hz with hzx | hzy
        · exact hx'.1 z hzx
        · rcases List.mem_cons.mp hzy with rfl | hzys
          · exact hxy
          · exact listLt_trans hxy (hy'.1 z hzys)

private def mergePairs : List (List (List Site)) → List (List (List Site))
  | [] => []
  | [a] => [a]
  | a :: b :: rest => mergeSorted a b :: mergePairs rest

private lemma mem_mergePairs (z : List Site) :
    ∀ ls : List (List (List Site)),
      (∃ l ∈ mergePairs ls, z ∈ l) ↔ (∃ l ∈ ls, z ∈ l)
  | [] => by simp [mergePairs]
  | [a] => by simp [mergePairs]
  | a :: b :: rest => by
    simp only [mergePairs, List.mem_cons, exists_eq_or_imp, mem_mergeSorted,
      mem_mergePairs z rest]
    tauto

private lemma pairwise_mergePairs :
    ∀ {ls : List (List (List Site))},
      (∀ l ∈ ls, l.Pairwise (fun a b => listLt a b = true)) →
      ∀ l ∈ mergePairs ls, l.Pairwise (fun a b => listLt a b = true)
  | [], _ => by simp [mergePairs]
  | [a], h => by simpa [mergePairs] using h
  | a :: b :: rest, h => by
    intro l hl
    simp only [mergePairs, List.mem_cons] at hl
    rcases hl with rfl | hrest
    · exact pairwise_mergeSorted (h a (by simp)) (h b (by simp))
    · exact pairwise_mergePairs (fun m hm => h m (by simp [hm])) l hrest

private def mergeAll : ℕ → List (List (List Site)) → List (List Site)
  | _, [] => []
  | _, [a] => a
  | 0, a :: as => as.foldl mergeSorted a
  | fuel + 1, ls => mergeAll fuel (mergePairs ls)

private lemma mem_foldl_mergeSorted (z : List Site) :
    ∀ (as : List (List (List Site))) (acc : List (List Site)),
      z ∈ as.foldl mergeSorted acc ↔ z ∈ acc ∨ ∃ l ∈ as, z ∈ l
  | [], acc => by simp
  | a :: as, acc => by
    rw [List.foldl_cons, mem_foldl_mergeSorted z as, mem_mergeSorted]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

private lemma pairwise_foldl_mergeSorted :
    ∀ (as : List (List (List Site))) (acc : List (List Site)),
      acc.Pairwise (fun a b => listLt a b = true) →
      (∀ l ∈ as, l.Pairwise (fun a b => listLt a b = true)) →
      (as.foldl mergeSorted acc).Pairwise (fun a b => listLt a b = true)
  | [], acc, hacc, _ => hacc
  | a :: as, acc, hacc, has =>
    pairwise_foldl_mergeSorted as (mergeSorted acc a)
      (pairwise_mergeSorted hacc (has a (by simp)))
      (fun l hl => has l (by simp [hl]))

private lemma mem_mergeAll (z : List Site) :
    ∀ (fuel : ℕ) (ls : List (List (List Site))),
      z ∈ mergeAll fuel ls ↔ ∃ l ∈ ls, z ∈ l
  | _, [] => by simp [mergeAll]
  | _, [a] => by simp [mergeAll]
  | 0, a :: b :: rest => by
    simpa [mergeAll, List.mem_cons, exists_eq_or_imp] using mem_foldl_mergeSorted z (b :: rest) a
  | fuel + 1, a :: b :: rest => by
    change z ∈ mergeAll fuel (mergePairs (a :: b :: rest)) ↔ _
    rw [mem_mergeAll z fuel, mem_mergePairs]

private lemma pairwise_mergeAll :
    ∀ (fuel : ℕ) (ls : List (List (List Site))),
      (∀ l ∈ ls, l.Pairwise (fun a b => listLt a b = true)) →
      (mergeAll fuel ls).Pairwise (fun a b => listLt a b = true)
  | _, [], _ => by simp [mergeAll]
  | _, [a], h => by simpa [mergeAll] using h a (by simp)
  | 0, a :: b :: rest, h =>
    pairwise_foldl_mergeSorted (b :: rest) a (h a (by simp)) (fun l hl => h l (by simp [hl]))
  | fuel + 1, a :: b :: rest, h =>
    pairwise_mergeAll fuel (mergePairs (a :: b :: rest)) (pairwise_mergePairs h)

private lemma nodup_of_pairwise_list {l : List (List Site)}
    (hp : l.Pairwise (fun a b => listLt a b = true)) : l.Nodup :=
  hp.imp fun h he => by subst he; rw [listLt_irrefl] at h; exact Bool.noConfusion h

private def animalsStep (prev : List (List Site)) : List (List Site) :=
  mergeAll 10 (prev.map fun A => sortLists ((boundaryL A).map fun z => canonL (insSite z A)))

private lemma animalsStep_nodup (prev : List (List Site)) : (animalsStep prev).Nodup :=
  nodup_of_pairwise_list (pairwise_mergeAll 10 _ fun l hl => by
    rcases List.mem_map.mp hl with ⟨A, _, rfl⟩
    exact pairwise_sortLists _)

private lemma mem_animalsStep (prev : List (List Site)) (x : List Site) :
    x ∈ animalsStep prev ↔
      ∃ A ∈ prev, ∃ z ∈ boundaryL A, x = canonL (insSite z A) := by
  unfold animalsStep
  rw [mem_mergeAll]
  constructor
  · rintro ⟨l, hl, hxl⟩
    rcases List.mem_map.mp hl with ⟨A, hA, rfl⟩
    rw [mem_sortLists, List.mem_map] at hxl
    rcases hxl with ⟨z, hz, rfl⟩
    exact ⟨A, hA, z, hz, rfl⟩
  · rintro ⟨A, hA, z, hz, rfl⟩
    refine ⟨sortLists ((boundaryL A).map fun z => canonL (insSite z A)),
      List.mem_map_of_mem hA, ?_⟩
    rw [mem_sortLists]
    exact List.mem_map_of_mem hz

private def animalsL : ℕ → List (List Site)
  | 0 => []
  | 1 => [[(0, 0)]]
  | k + 2 => animalsStep (animalsL (k + 1))

private lemma animalsL_spec : ∀ k : ℕ,
    (animalsL k).Nodup ∧
    (∀ l ∈ animalsL k, l.Pairwise (fun a b => siteLt a b = true)) ∧
    ((animalsL k).map List.toFinset).toFinset = animals k
  | 0 => by simp [animalsL, animals]
  | 1 => by simp [animalsL, animals]
  | k + 2 => by
    rcases animalsL_spec (k + 1) with ⟨_, hpw, hset⟩
    refine ⟨animalsStep_nodup _, ?_, ?_⟩
    · intro l hl
      rw [animalsL, mem_animalsStep] at hl
      rcases hl with ⟨A, hA, z, _, rfl⟩
      exact pairwise_canonL (pairwise_insSite z (hpw A hA))
    · ext S
      simp only [animalsL, List.mem_toFinset, List.mem_map, mem_animalsStep,
        animals, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨l, ⟨A, hA, z, hz, rfl⟩, rfl⟩
        refine ⟨A.toFinset, ?_, z, ?_, ?_⟩
        · rw [← hset, List.mem_toFinset]
          exact List.mem_map_of_mem hA
        · rw [← toFinset_boundaryL, List.mem_toFinset]
          exact hz
        · rw [toFinset_canonL]
          congr 1
          ext w
          simp [mem_insSite]
      · rintro ⟨B, hB, z, hz, rfl⟩
        rw [← hset, List.mem_toFinset, List.mem_map] at hB
        rcases hB with ⟨A, hA, rfl⟩
        rw [← toFinset_boundaryL, List.mem_toFinset] at hz
        refine ⟨canonL (insSite z A), ⟨A, hA, z, hz, rfl⟩, ?_⟩
        rw [toFinset_canonL]
        congr 1
        ext w
        simp [mem_insSite]

private lemma density_eq_list_sum (k : ℕ) (p : ℝ) :
    density k p =
      ((animalsL k).map (fun l => p ^ k * (1 - p) ^ (boundaryL l).length)).sum := by
  rcases animalsL_spec k with ⟨hnodup, hpw, hset⟩
  have hnodup_map : ((animalsL k).map List.toFinset).Nodup := by
    rw [List.nodup_map_iff_inj_on hnodup]
    intro l₁ hl₁ l₂ hl₂ heq
    refine eq_of_pairwise_site (hpw l₁ hl₁) (hpw l₂ hl₂) fun x => ?_
    simpa [List.mem_toFinset] using Finset.ext_iff.mp heq x
  unfold density
  rw [← hset, List.sum_toFinset _ hnodup_map, List.map_map]
  congr 1
  refine List.map_congr_left fun l _ => ?_
  simp only [Function.comp_apply, card_boundary_toFinset]

private lemma list_sum_pow_eq_hist (k : ℕ) (p : ℝ) (bs : List ℕ) (B : ℕ)
    (hB : ∀ b ∈ bs, b < B) :
    (bs.map (fun b => p ^ k * (1 - p) ^ b)).sum =
      ∑ b ∈ Finset.range B, (bs.count b : ℝ) * (p ^ k * (1 - p) ^ b) := by
  induction bs with
  | nil => simp
  | cons a as ih =>
    have ha : a < B := hB a (List.mem_cons_self ..)
    have has : ∀ b ∈ as, b < B := fun b hb => hB b (List.mem_cons_of_mem a hb)
    rw [List.map_cons, List.sum_cons, ih has]
    have hsplit : ∀ b ∈ Finset.range B,
        ((List.count b (a :: as) : ℕ) : ℝ) * (p ^ k * (1 - p) ^ b) =
        (if b = a then p ^ k * (1 - p) ^ b else 0) +
        (as.count b : ℝ) * (p ^ k * (1 - p) ^ b) := by
      intro b _
      rw [List.count_cons]
      by_cases hba : b = a
      · subst hba; simp; ring
      · have hab : a ≠ b := Ne.symm hba
        simp [hba, hab]
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
    have hsingle : ∑ b ∈ Finset.range B, (if b = a then p ^ k * (1 - p) ^ b else 0) =
        p ^ k * (1 - p) ^ a := by
      rw [Finset.sum_ite_eq' (Finset.range B) a (fun b => p ^ k * (1 - p) ^ b)]
      simp [Finset.mem_range.mpr ha]
    rw [hsingle]

private def bdrLens (k : ℕ) : List ℕ :=
  (animalsL k).map (fun l => (boundaryL l).length)

private def incAtOpt : ℕ → List ℕ → Option (List ℕ)
  | _, [] => none
  | 0, x :: xs => some ((x + 1) :: xs)
  | n + 1, x :: xs => (incAtOpt n xs).map (x :: ·)

private lemma incAtOpt_spec : ∀ (n : ℕ) (l l' : List ℕ),
    incAtOpt n l = some l' →
    n < l.length ∧ l'.length = l.length ∧
    ∀ i < l.length, l'.getD i 0 = l.getD i 0 + if i = n then 1 else 0
  | _, [], _, h => by simp [incAtOpt] at h
  | 0, x :: xs, l', h => by
    simp only [incAtOpt, Option.some.injEq] at h
    subst h
    refine ⟨Nat.zero_lt_succ _, rfl, fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ j => simp
  | n + 1, x :: xs, l', h => by
    simp only [incAtOpt, Option.map_eq_some_iff] at h
    rcases h with ⟨ys, hys, rfl⟩
    rcases incAtOpt_spec n xs ys hys with ⟨hn, hlen, hget⟩
    refine ⟨Nat.succ_lt_succ hn, by simp [hlen], fun i hi => ?_⟩
    cases i with
    | zero => simp
    | succ j => simpa using hget j (Nat.lt_of_succ_lt_succ hi)

private def histOfOpt : List ℕ → Option (List ℕ)
  | [] => some (List.replicate 21 0)
  | b :: bs => (histOfOpt bs).bind (incAtOpt b)

private lemma histOfOpt_spec : ∀ (bs v : List ℕ),
    histOfOpt bs = some v →
    v.length = 21 ∧ (∀ b ∈ bs, b < 21) ∧ ∀ b < 21, bs.count b = v.getD b 0
  | [], v, h => by
    simp only [histOfOpt, Option.some.injEq] at h
    subst h
    refine ⟨by simp, by simp, fun b hb => ?_⟩
    rw [List.count_nil, List.getD_eq_getElem?_getD, List.getElem?_replicate, if_pos hb]
    rfl
  | a :: as, v, h => by
    simp only [histOfOpt, Option.bind_eq_some_iff] at h
    rcases h with ⟨u, hu, hinc⟩
    rcases histOfOpt_spec as u hu with ⟨hulen, hubnd, hucnt⟩
    rcases incAtOpt_spec a u v hinc with ⟨ha, hvlen, hvget⟩
    rw [hulen] at ha hvlen hvget
    refine ⟨hvlen, ?_, fun b hb => ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hbas
      · exact ha
      · exact hubnd b hbas
    · rw [hvget b hb, ← hucnt b hb, List.count_cons]
      by_cases hba : b = a
      · subst hba; simp
      · have hab : a ≠ b := Ne.symm hba
        simp [hba, hab]

private def addHist : List ℕ → List ℕ → List ℕ
  | [], [] => []
  | a :: as, b :: bs => (a + b) :: addHist as bs
  | as, _ => as

private lemma addHist_spec : ∀ (u v : List ℕ),
    u.length = v.length →
    (addHist u v).length = u.length ∧
    ∀ i < u.length, (addHist u v).getD i 0 = u.getD i 0 + v.getD i 0
  | [], [], _ => by simp [addHist]
  | a :: as, b :: bs, hlen => by
    simp only [List.length_cons, Nat.succ.injEq] at hlen
    rcases addHist_spec as bs hlen with ⟨hl, hg⟩
    refine ⟨by simp [addHist, hl], fun i hi => ?_⟩
    cases i with
    | zero => simp [addHist]
    | succ j => simpa [addHist] using hg j (Nat.lt_of_succ_lt_succ hi)
  | [], _ :: _, hlen => by simp at hlen
  | _ :: _, [], hlen => by simp at hlen

private def bdrHist (k : ℕ) : Option (List ℕ) :=
  histOfOpt (bdrLens k)

private def bdrHistSplit (bs : List ℕ) : Option (List ℕ) :=
  match histOfOpt (bs.take 40), histOfOpt ((bs.drop 40).take 40), histOfOpt (bs.drop 80) with
  | some h1, some h2, some h3 => some (addHist (addHist h1 h2) h3)
  | _, _, _ => none

private lemma bdrHistSplit_spec {bs v : List ℕ} (h : bdrHistSplit bs = some v) :
    (∀ b ∈ bs, b < 21) ∧ ∀ b < 21, bs.count b = v.getD b 0 := by
  unfold bdrHistSplit at h
  cases h1 : histOfOpt (bs.take 40) with
  | none => simp [h1] at h
  | some u1 =>
    cases h2 : histOfOpt ((bs.drop 40).take 40) with
    | none => simp [h1, h2] at h
    | some u2 =>
      cases h3 : histOfOpt (bs.drop 80) with
      | none => simp [h1, h2, h3] at h
      | some u3 =>
        simp only [h1, h2, h3, Option.some.injEq] at h
        subst h
        rcases histOfOpt_spec _ u1 h1 with ⟨hl1, hb1, hc1⟩
        rcases histOfOpt_spec _ u2 h2 with ⟨hl2, hb2, hc2⟩
        rcases histOfOpt_spec _ u3 h3 with ⟨hl3, hb3, hc3⟩
        rcases addHist_spec u1 u2 (hl1.trans hl2.symm) with ⟨hl12, hg12⟩
        rcases addHist_spec (addHist u1 u2) u3 (hl12.trans (hl1.trans hl3.symm)) with ⟨_, hg123⟩
        have hdecomp : bs = bs.take 40 ++ ((bs.drop 40).take 40 ++ bs.drop 80) := by
          have hdrop : (bs.drop 40).drop 40 = bs.drop 80 := by
            rw [List.drop_drop]
          rw [← hdrop, List.take_append_drop, List.take_append_drop]
        refine ⟨?_, ?_⟩
        · intro b hb
          rw [hdecomp] at hb
          simp only [List.mem_append] at hb
          rcases hb with hb | hb | hb
          · exact hb1 b hb
          · exact hb2 b hb
          · exact hb3 b hb
        · intro b hb
          rw [hdecomp, List.count_append, List.count_append, hc1 b hb, hc2 b hb, hc3 b hb]
          have h1' : b < (addHist u1 u2).length := by omega
          have h2' : b < u1.length := by omega
          rw [hg123 b h1', hg12 b h2']
          omega

private lemma bdrHist_1 :
    bdrHist 1 = some [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
private lemma bdrHist_2 :
    bdrHist 2 = some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0] := by decide
private lemma bdrHist_3 :
    bdrHist 3 = some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 6, 0, 8, 4, 2, 0, 0, 0, 0] := by decide
private lemma bdrHist_4 :
    bdrHistSplit (bdrLens 4) =
      some [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 18, 8, 28, 21, 24, 8, 2] := by decide

private lemma density_eq_hist_of_opt {k : ℕ} {v : List ℕ} (hv : bdrHist k = some v) (p : ℝ) :
    density k p =
      ∑ b ∈ Finset.range 21, (v.getD b 0 : ℝ) * (p ^ k * (1 - p) ^ b) := by
  rcases histOfOpt_spec (bdrLens k) v hv with ⟨_, hB, hcnt⟩
  rw [density_eq_list_sum]
  have hmap : (animalsL k).map (fun l => p ^ k * (1 - p) ^ (boundaryL l).length) =
      (bdrLens k).map (fun b => p ^ k * (1 - p) ^ b) := by
    simp [bdrLens, List.map_map]
  rw [hmap, list_sum_pow_eq_hist k p (bdrLens k) 21 hB]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hcnt b (Finset.mem_range.mp hb)]

private lemma density_eq_hist_of_split {k : ℕ} {v : List ℕ}
    (hv : bdrHistSplit (bdrLens k) = some v) (p : ℝ) :
    density k p =
      ∑ b ∈ Finset.range 21, (v.getD b 0 : ℝ) * (p ^ k * (1 - p) ^ b) := by
  rcases bdrHistSplit_spec hv with ⟨hB, hcnt⟩
  rw [density_eq_list_sum]
  have hmap : (animalsL k).map (fun l => p ^ k * (1 - p) ^ (boundaryL l).length) =
      (bdrLens k).map (fun b => p ^ k * (1 - p) ^ b) := by
    simp [bdrLens, List.map_map]
  rw [hmap, list_sum_pow_eq_hist k p (bdrLens k) 21 hB]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [hcnt b (Finset.mem_range.mp hb)]

private lemma density_1_eq (p : ℝ) : density 1 p = p * (1 - p) ^ 8 := by
  rw [density_eq_hist_of_opt bdrHist_1]
  simp [Finset.sum_range_succ]

private lemma density_2_eq (p : ℝ) :
    density 2 p = 2 * p ^ 2 * (1 - p) ^ 10 + 2 * p ^ 2 * (1 - p) ^ 12 := by
  rw [density_eq_hist_of_opt bdrHist_2]
  simp [Finset.sum_range_succ]
  ring

private lemma density_3_eq (p : ℝ) :
    density 3 p = 6 * p ^ 3 * (1 - p) ^ 12 + 8 * p ^ 3 * (1 - p) ^ 14 +
      4 * p ^ 3 * (1 - p) ^ 15 + 2 * p ^ 3 * (1 - p) ^ 16 := by
  rw [density_eq_hist_of_opt bdrHist_3]
  simp [Finset.sum_range_succ]
  ring

private lemma density_4_eq (p : ℝ) :
    density 4 p = p ^ 4 * (1 - p) ^ 12 + 18 * p ^ 4 * (1 - p) ^ 14 +
      8 * p ^ 4 * (1 - p) ^ 15 + 28 * p ^ 4 * (1 - p) ^ 16 +
      21 * p ^ 4 * (1 - p) ^ 17 + 24 * p ^ 4 * (1 - p) ^ 18 +
      8 * p ^ 4 * (1 - p) ^ 19 + 2 * p ^ 4 * (1 - p) ^ 20 := by
  rw [density_eq_hist_of_split bdrHist_4]
  simp [Finset.sum_range_succ]
  ring

private lemma density_2_lt_1 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    density 2 p < density 1 p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [density_1_eq, density_2_eq]
  have hdiff :
      p * (1 - p) ^ 8 - (2 * p ^ 2 * (1 - p) ^ 10 + 2 * p ^ 2 * (1 - p) ^ 12) =
      p * (1 - p) ^ 8 *
        ((1 - p) ^ 5 + p * (1 - p) ^ 4 + 6 * p ^ 2 * (1 - p) ^ 3 +
          8 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5) := by ring
  have hpos : 0 < p * (1 - p) ^ 8 *
        ((1 - p) ^ 5 + p * (1 - p) ^ 4 + 6 * p ^ 2 * (1 - p) ^ 3 +
          8 * p ^ 3 * (1 - p) ^ 2 + 5 * p ^ 4 * (1 - p) + p ^ 5) := by positivity
  linarith

private lemma density_3_lt_2 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    density 3 p < density 2 p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [density_2_eq, density_3_eq]
  have hdiff :
      (2 * p ^ 2 * (1 - p) ^ 10 + 2 * p ^ 2 * (1 - p) ^ 12) -
      (6 * p ^ 3 * (1 - p) ^ 12 + 8 * p ^ 3 * (1 - p) ^ 14 +
        4 * p ^ 3 * (1 - p) ^ 15 + 2 * p ^ 3 * (1 - p) ^ 16) =
      p ^ 2 * (1 - p) ^ 10 *
        (4 * (1 - p) ^ 7 + 4 * p * (1 - p) ^ 6 + 18 * p ^ 2 * (1 - p) ^ 5 +
          46 * p ^ 3 * (1 - p) ^ 4 + 56 * p ^ 4 * (1 - p) ^ 3 +
          38 * p ^ 5 * (1 - p) ^ 2 + 14 * p ^ 6 * (1 - p) + 2 * p ^ 7) := by ring
  have hpos : 0 < p ^ 2 * (1 - p) ^ 10 *
        (4 * (1 - p) ^ 7 + 4 * p * (1 - p) ^ 6 + 18 * p ^ 2 * (1 - p) ^ 5 +
          46 * p ^ 3 * (1 - p) ^ 4 + 56 * p ^ 4 * (1 - p) ^ 3 +
          38 * p ^ 5 * (1 - p) ^ 2 + 14 * p ^ 6 * (1 - p) + 2 * p ^ 7) := by positivity
  linarith

private lemma density_4_lt_3 {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    density 4 p < density 3 p := by
  have hq : 0 < 1 - p := sub_pos.mpr hp1
  rw [density_3_eq, density_4_eq]
  have hdiff :
      (6 * p ^ 3 * (1 - p) ^ 12 + 8 * p ^ 3 * (1 - p) ^ 14 +
        4 * p ^ 3 * (1 - p) ^ 15 + 2 * p ^ 3 * (1 - p) ^ 16) -
      (p ^ 4 * (1 - p) ^ 12 + 18 * p ^ 4 * (1 - p) ^ 14 +
        8 * p ^ 4 * (1 - p) ^ 15 + 28 * p ^ 4 * (1 - p) ^ 16 +
        21 * p ^ 4 * (1 - p) ^ 17 + 24 * p ^ 4 * (1 - p) ^ 18 +
        8 * p ^ 4 * (1 - p) ^ 19 + 2 * p ^ 4 * (1 - p) ^ 20) =
      p ^ 3 * (1 - p) ^ 12 *
        (20 * (1 - p) ^ 9 + 34 * p * (1 - p) ^ 8 + 77 * p ^ 2 * (1 - p) ^ 7 +
          251 * p ^ 3 * (1 - p) ^ 6 + 477 * p ^ 4 * (1 - p) ^ 5 +
          542 * p ^ 5 * (1 - p) ^ 4 + 392 * p ^ 6 * (1 - p) ^ 3 +
          178 * p ^ 7 * (1 - p) ^ 2 + 46 * p ^ 8 * (1 - p) + 5 * p ^ 9) := by ring
  have hpos : 0 < p ^ 3 * (1 - p) ^ 12 *
        (20 * (1 - p) ^ 9 + 34 * p * (1 - p) ^ 8 + 77 * p ^ 2 * (1 - p) ^ 7 +
          251 * p ^ 3 * (1 - p) ^ 6 + 477 * p ^ 4 * (1 - p) ^ 5 +
          542 * p ^ 5 * (1 - p) ^ 4 + 392 * p ^ 6 * (1 - p) ^ 3 +
          178 * p ^ 7 * (1 - p) ^ 2 + 46 * p ^ 8 * (1 - p) + 5 * p ^ 9) := by positivity
  linarith

private lemma density_succ_lt {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    {k : ℕ} (hk1 : 1 ≤ k) (hk3 : k ≤ 3) :
    density (k + 1) p < density k p := by
  have hcases : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact density_2_lt_1 hp0 hp1
  · exact density_3_lt_2 hp0 hp1
  · exact density_4_lt_3 hp0 hp1

end ComputableAnimals

end OMA.Mo306974Proof

theorem OMA.solution : type_of% @OMA.S_mo_306974.main := by
  refine ⟨fun k p => OMA.Mo306974Proof.tendsto_meanCount_div_sq k p, ?_⟩
  intro p hp0 hp1 k hk1 hk3
  have hlt : OMA.S_mo_306974.density (k + 1) p < OMA.S_mo_306974.density k p :=
    OMA.Mo306974Proof.density_succ_lt hp0 hp1 hk1 hk3
  refine ⟨hlt, ?_⟩
  have hsub := (OMA.Mo306974Proof.tendsto_meanCount_div_sq k p).sub
    (OMA.Mo306974Proof.tendsto_meanCount_div_sq (k + 1) p)
  have hev : ∀ᶠ L : ℕ in Filter.atTop,
      0 < OMA.S_mo_306974.AnimalBulk.meanCount k p L / (L : ℝ) ^ 2 -
        OMA.S_mo_306974.AnimalBulk.meanCount (k + 1) p L / (L : ℝ) ^ 2 :=
    hsub.eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
  filter_upwards [hev, Filter.eventually_gt_atTop 0] with L hL hLpos
  have hL2 : (0 : ℝ) < (L : ℝ) ^ 2 := by positivity
  have hmul : 0 < (OMA.S_mo_306974.AnimalBulk.meanCount k p L -
      OMA.S_mo_306974.AnimalBulk.meanCount (k + 1) p L) / (L : ℝ) ^ 2 := by
    rwa [sub_div]
  have hpos : 0 < OMA.S_mo_306974.AnimalBulk.meanCount k p L -
      OMA.S_mo_306974.AnimalBulk.meanCount (k + 1) p L :=
    (div_pos_iff_of_pos_right hL2).mp hmul
  linarith
