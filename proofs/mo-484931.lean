import OMAStatements.S_mo_484931

open MeasureTheory Set Cardinal

namespace OMA.P_mo_484931

/-- Codes of G-delta sets: for each level `n`, a set of rational intervals. -/
abbrev C : Type := ℕ × ℚ × ℚ → Bool

/-- The G-delta set coded by `c`. -/
def dec (c : C) : Set ℝ :=
  ⋂ n : ℕ, ⋃ pq : ℚ × ℚ, {s : ℝ | c (n, pq) = true ∧ s ∈ Ioo (pq.1 : ℝ) pq.2}

/-- Every null set of a finite Borel measure on `ℝ` lies in a coded null G-delta set. -/
theorem exists_code (μ : Measure ℝ) [IsFiniteMeasure μ] (S : Set ℝ) (hS : μ S = 0) :
    ∃ c : C, S ⊆ dec c ∧ μ (dec c) = 0 := by
  have h1 : ∀ n : ℕ, ∃ U : Set ℝ, U ⊇ S ∧ IsOpen U ∧ μ U < ((n : ENNReal) + 1)⁻¹ := by
    intro n
    apply S.exists_isOpen_lt_of_lt
    rw [hS]
    simp
  choose U hSU hUo hUm using h1
  classical
  refine ⟨fun i => decide (Ioo (i.2.1 : ℝ) i.2.2 ⊆ U i.1), ?_, ?_⟩
  · intro s hs
    simp only [dec, mem_iInter, mem_iUnion, mem_ofPred_eq, decide_eq_true_eq]
    intro n
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 (hUo n) s (hSU n hs)
    obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show s - ε < s by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show s < s + ε by linarith)
    refine ⟨(p, q), ?_, hp2, hq1⟩
    intro t ht
    apply hball
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · have h2 : ∀ n, dec (fun i => decide (Ioo (i.2.1 : ℝ) i.2.2 ⊆ U i.1)) ⊆ U n := by
      intro n s hs
      simp only [dec, mem_iInter, mem_iUnion, mem_ofPred_eq, decide_eq_true_eq] at hs
      obtain ⟨pq, h, hs'⟩ := hs n
      exact h hs'
    by_contra h
    obtain ⟨n, hn⟩ := ENNReal.exists_inv_nat_lt h
    have h3 := (measure_mono (μ := μ) (h2 n)).trans_lt (hUm n)
    have h4 : ((n : ENNReal) + 1)⁻¹ ≤ (n : ENNReal)⁻¹ := ENNReal.inv_le_inv.2 le_self_add
    exact lt_irrefl _ (h3.trans (h4.trans_lt hn))

/-- A set of reals of least cardinality among those that are not null for some finite atomless
Borel measure. -/
theorem exists_min : ∃ (X : Set ℝ) (μ0 : Measure ℝ), IsFiniteMeasure μ0 ∧ NullSingletonClass μ0 ∧ μ0 X ≠ 0 ∧
    ∀ (S : Set ℝ) (m : Measure ℝ), IsFiniteMeasure m → NullSingletonClass m → #S < #X → m S = 0 := by
  let P : Set (Set ℝ) := {S | ∃ m : Measure ℝ, IsFiniteMeasure m ∧ NullSingletonClass m ∧ m S ≠ 0}
  have hne : P.Nonempty :=
    ⟨Icc 0 1, volume.restrict (Icc 0 1), inferInstance, inferInstance, by simp⟩
  obtain ⟨X, ⟨μ0, h1, h2, h3⟩, hmin⟩ :=
    WellFounded.has_min (InvImage.wf (fun S : Set ℝ => #S) Cardinal.lt_wf) P hne
  refine ⟨X, μ0, h1, h2, h3, fun S m hm1 hm2 hlt => ?_⟩
  by_contra h
  exact hmin S ⟨m, hm1, hm2, h⟩ hlt

theorem exists_mem_of_ae {X : Set ℝ} {μ0 : Measure ℝ} {p : ℝ → Prop} (h : ∀ᵐ s ∂μ0, p s)
    (hX : μ0 X ≠ 0) : ∃ x ∈ X, p x := by
  by_contra hc
  push Not at hc
  exact hX (measure_mono_null (fun x hx => hc x hx) (ae_iff.1 h))

theorem seg_null {X : Set ℝ}
    (hmin : ∀ (S : Set ℝ) (m : Measure ℝ), IsFiniteMeasure m → NullSingletonClass m → #S < #X → m S = 0)
    (r : ↥X → ↥X → Prop) (hr : ∀ x : ↥X, #{a // r a x} < #↥X)
    (x : ↥X) (m : Measure ℝ) [IsFiniteMeasure m] [NullSingletonClass m] (F : ↥X → ℝ) :
    m (F '' {a | r a x}) = 0 :=
  hmin _ m inferInstance inferInstance (Cardinal.mk_image_le.trans_lt (hr x))

/-- Sierpinski: the graph of the well-order of `X` is not measurable for the product measure. -/
theorem W_not_null {X : Set ℝ} (μ0 : Measure ℝ) [IsFiniteMeasure μ0] [NullSingletonClass μ0] (hX : μ0 X ≠ 0)
    (hmin : ∀ (S : Set ℝ) (m : Measure ℝ), IsFiniteMeasure m → NullSingletonClass m → #S < #X → m S = 0)
    (r : ↥X → ↥X → Prop) [IsWellOrder ↥X r] (hr : ∀ x : ↥X, #{a // r a x} < #↥X) :
    ¬ NullMeasurableSet {p : ℝ × ℝ | ∃ a b : ↥X, r a b ∧ p = (a.1, b.1)} (μ0.prod μ0) := by
  intro h
  obtain ⟨W2, hsub, hW2, hae⟩ := h.exists_measurable_subset_ae_eq
  have hz : (μ0.prod μ0) W2 = 0 := by
    rw [Measure.prod_apply_symm hW2]
    have h0 : ∀ t, μ0 ((fun s => (s, t)) ⁻¹' W2) = 0 := by
      intro t
      by_cases ht : t ∈ X
      · apply measure_mono_null _ (seg_null hmin r hr ⟨t, ht⟩ μ0 Subtype.val)
        intro s hs
        obtain ⟨a, b, hab, e⟩ := hsub hs
        have e1 := (Prod.mk.inj e).1
        have e2 : b = ⟨t, ht⟩ := Subtype.ext (Prod.mk.inj e).2.symm
        subst e2
        exact ⟨a, hab, e1.symm⟩
      · apply measure_mono_null _ measure_empty
        intro s hs
        obtain ⟨a, b, hab, e⟩ := hsub hs
        exact ht (by rw [(Prod.mk.inj e).2]; exact b.2)
    simp [h0]
  have hz' : (μ0.prod μ0) {p : ℝ × ℝ | ∃ a b : ↥X, r a b ∧ p = (a.1, b.1)} = 0 := by
    rw [← measure_congr hae]
    exact hz
  obtain ⟨x, hxX, hx⟩ := exists_mem_of_ae (Measure.measure_ae_null_of_prod_null hz') hX
  apply hX
  apply measure_mono_null (t := (Subtype.val '' {a | r a ⟨x, hxX⟩}) ∪ {x} ∪
    (Prod.mk x ⁻¹' {p : ℝ × ℝ | ∃ a b : ↥X, r a b ∧ p = (a.1, b.1)}))
  · intro s hs
    rcases trichotomous_of r ⟨s, hs⟩ ⟨x, hxX⟩ with h | h | h
    · left; left; exact ⟨⟨s, hs⟩, h, rfl⟩
    · left; right; exact congrArg Subtype.val h
    · right; exact ⟨⟨x, hxX⟩, ⟨s, hs⟩, h, rfl⟩
  · exact measure_union_null (measure_union_null (seg_null hmin r hr _ μ0 Subtype.val)
      (measure_singleton x)) hx

/-- Grzegorek: the set of codes `y x = e (x, c x)` is null for every finite atomless measure. -/
theorem Y_null {X : Set ℝ} (μ0 : Measure ℝ) [IsFiniteMeasure μ0] [NullSingletonClass μ0] (hX : μ0 X ≠ 0)
    (hmin : ∀ (S : Set ℝ) (m : Measure ℝ), IsFiniteMeasure m → NullSingletonClass m → #S < #X → m S = 0)
    (r : ↥X → ↥X → Prop) [IsWellOrder ↥X r] (hr : ∀ x : ↥X, #{a // r a x} < #↥X)
    (e : ℝ × C ≃ᵐ ℝ) (c : ↥X → C)
    (hc1 : ∀ x : ↥X, Subtype.val '' {a | r a x} ⊆ dec (c x)) (hc2 : ∀ x, μ0 (dec (c x)) = 0)
    (m : Measure ℝ) [IsFiniteMeasure m] [NullSingletonClass m] :
    m (range fun x : ↥X => e (x.1, c x)) = 0 := by
  let R : Set (ℝ × ℝ) := {p | p.1 ∈ dec (e.symm p.2).2}
  have hR : MeasurableSet R := by
    have hRe : R = ⋂ n : ℕ, ⋃ pq : ℚ × ℚ,
        ((fun p : ℝ × ℝ => (e.symm p.2).2 (n, pq)) ⁻¹' {true}) ∩
          (Prod.fst ⁻¹' Ioo (pq.1 : ℝ) pq.2) := by
      ext p
      simp [R, dec]
    rw [hRe]
    refine MeasurableSet.iInter fun n => MeasurableSet.iUnion fun pq =>
      MeasurableSet.inter ?_ (measurable_fst measurableSet_Ioo)
    exact ((measurable_pi_apply (n, pq)).comp
      (measurable_snd.comp (e.symm.measurable.comp measurable_snd))) (measurableSet_singleton _)
  let N : Set ℝ := {t | μ0 ((fun s => (s, t)) ⁻¹' R) = 0}
  have hN : MeasurableSet N := (measurable_measure_prodMk_right hR) (measurableSet_singleton 0)
  have hR' : MeasurableSet (R ∩ Prod.snd ⁻¹' N) := hR.inter (measurable_snd hN)
  have hz : (μ0.prod m) (R ∩ Prod.snd ⁻¹' N) = 0 := by
    rw [Measure.prod_apply_symm hR']
    have h0 : ∀ t, μ0 ((fun s => (s, t)) ⁻¹' (R ∩ Prod.snd ⁻¹' N)) = 0 := by
      intro t
      by_cases ht : t ∈ N
      · exact measure_mono_null (fun s hs => hs.1) ht
      · apply measure_mono_null _ measure_empty
        intro s hs
        exact ht hs.2
    exact (lintegral_congr h0).trans lintegral_zero
  obtain ⟨x, hxX, hx⟩ := exists_mem_of_ae (Measure.measure_ae_null_of_prod_null hz) hX
  apply measure_mono_null (t := ((fun x : ↥X => e (x.1, c x)) '' {a | r a ⟨x, hxX⟩}) ∪
    {e (x, c ⟨x, hxX⟩)} ∪ (Prod.mk x ⁻¹' (R ∩ Prod.snd ⁻¹' N)))
  · rintro _ ⟨a, rfl⟩
    rcases trichotomous_of r a ⟨x, hxX⟩ with h | h | h
    · left; left; exact ⟨a, h, rfl⟩
    · left; right; subst h; rfl
    · right
      constructor
      · show x ∈ dec (e.symm (e (a.1, c a))).2
        rw [e.symm_apply_apply]
        exact hc1 a ⟨⟨x, hxX⟩, h, rfl⟩
      · show μ0 ((fun s => (s, e (a.1, c a))) ⁻¹' R) = 0
        have hpre : (fun s => (s, e (a.1, c a))) ⁻¹' R = dec (c a) := by
          ext s
          simp [R]
        rw [hpre]
        exact hc2 a
  · exact measure_union_null (measure_union_null (seg_null hmin r hr _ m _)
      (measure_singleton _)) hx

/-- A universally measurable set of reals with a Borel measurable function on it whose range is not
universally measurable. -/
theorem counter : ∃ (Z : Set ℝ) (f : Z → ℝ), OMA.S_mo_484931.UniversallyMeasurable Z ∧
    Measurable f ∧ ¬ OMA.S_mo_484931.UniversallyMeasurable (range f) := by
  obtain ⟨X, μ0, hfin, hna, hX, hmin⟩ := exists_min
  obtain ⟨r, wo, hord⟩ := Cardinal.exists_ord_eq ↥X
  have hr : ∀ x : ↥X, #{a // r a x} < #↥X := fun x => Cardinal.card_typein_lt x hord
  let e : ℝ × C ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable not_countable not_countable
  let e2 : ℝ × ℝ ≃ᵐ ℝ := PolishSpace.measurableEquivOfNotCountable not_countable not_countable
  choose c hc1 hc2 using fun x : ↥X => exists_code μ0 _ (seg_null hmin r hr x μ0 Subtype.val)
  let y : ↥X → ℝ := fun x => e (x.1, c x)
  have hy : Function.Injective y := fun a b hab =>
    Subtype.ext (Prod.mk.inj (e.injective hab)).1
  have hinf : ℵ₀ ≤ #↥X := by
    by_contra h
    have hc : X.Countable := by
      rw [← Cardinal.le_aleph0_iff_set_countable]
      exact (not_le.1 h).le
    exact hX (hc.measure_zero μ0)
  obtain ⟨g⟩ : Nonempty (↥X ≃ ↥X × ↥X) :=
    Cardinal.eq.1 (by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hinf])
  let W : Set (ℝ × ℝ) := {p | ∃ a b : ↥X, r a b ∧ p = (a.1, b.1)}
  let T : Set (ℝ × ℝ) :=
    {p | ∃ a : ↥X, r (g a).1 (g a).2 ∧ p = (y a, e2 ((g a).1.1, (g a).2.1))}
  let f : ↥(e2 '' T) → ℝ := fun z => (e2.symm z.1).2
  have hrange : range f = e2 '' W := by
    ext v
    constructor
    · rintro ⟨⟨_, p, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩
      simp only [f, MeasurableEquiv.symm_apply_apply]
      exact ⟨_, ⟨_, _, ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, b, hab, rfl⟩, rfl⟩
      refine ⟨⟨e2 (y (g.symm (a, b)), e2 (a.1, b.1)), (y (g.symm (a, b)), e2 (a.1, b.1)),
        ⟨g.symm (a, b), by simpa using hab, by simp⟩, rfl⟩, by simp [f]⟩
  refine ⟨e2 '' T, f, ?_, ?_, ?_⟩
  · intro μ hμ
    let Ψ : ℝ → ℝ := fun z => (e2.symm z).1
    have hΨ : Measurable Ψ := measurable_fst.comp e2.symm.measurable
    let A : Set ℝ := {t | 0 < (Measure.map Ψ μ) {t}}
    have hA : A.Countable :=
      Measure.countable_meas_pos_of_disjoint_iUnion (μ := Measure.map Ψ μ) (As := fun t : ℝ => {t})
        (fun _ => measurableSet_singleton _) (fun i j hij => by simpa using hij)
    have hYA : (Measure.map Ψ μ) (range y \ A) = 0 := by
      have : NullSingletonClass ((Measure.map Ψ μ).restrict Aᶜ) := ⟨fun t => by
        rw [Measure.restrict_apply (measurableSet_singleton t)]
        by_cases ht : t ∈ A
        · simp [ht]
        · have h0 : (Measure.map Ψ μ) {t} = 0 := by simpa [A] using ht
          exact measure_mono_null inter_subset_left h0⟩
      have h1 := Y_null μ0 hX hmin r hr e c hc1 hc2 ((Measure.map Ψ μ).restrict Aᶜ)
      rwa [Measure.restrict_apply' hA.measurableSet.compl] at h1
    have hinj : InjOn Ψ (e2 '' T) := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩ _ ⟨_, ⟨b, hb, rfl⟩, rfl⟩ h
      simp only [Ψ, MeasurableEquiv.symm_apply_apply] at h
      have := hy h
      subst this
      rfl
    have hcount : (e2 '' T ∩ Ψ ⁻¹' A).Countable :=
      Set.MapsTo.countable_of_injOn (f := Ψ) (fun z hz => hz.2) (hinj.mono inter_subset_left) hA
    have hnull : μ (e2 '' T \ Ψ ⁻¹' A) = 0 := by
      have hsub : e2 '' T \ Ψ ⁻¹' A ⊆ Ψ ⁻¹' (range y \ A) := by
        rintro _ ⟨⟨_, ⟨a, ha, rfl⟩, rfl⟩, hz⟩
        refine ⟨⟨a, ?_⟩, hz⟩
        simp [Ψ]
      exact measure_mono_null hsub (nonpos_iff_eq_zero.1
        ((Measure.le_map_apply hΨ.aemeasurable _).trans_eq hYA))
    rw [← inter_union_sdiff (e2 '' T) (Ψ ⁻¹' A)]
    exact (hcount.measurableSet.nullMeasurableSet).union (NullMeasurableSet.of_null hnull)
  · exact measurable_snd.comp (e2.symm.measurable.comp measurable_subtype_coe)
  · intro h
    have h1 := h (Measure.map e2 (μ0.prod μ0)) inferInstance
    apply W_not_null μ0 hX hmin r hr
    have h2 := h1.preimage (e2.measurable.measurePreserving (μ0.prod μ0)).quasiMeasurePreserving
    rwa [hrange, preimage_image_eq _ e2.injective] at h2

end OMA.P_mo_484931

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_484931.main) := by
  intro h
  obtain ⟨Z, f, hZ, hf, hn⟩ := OMA.P_mo_484931.counter
  exact hn (h Z hZ f hf)
