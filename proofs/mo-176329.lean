import OMAStatements.S_mo_176329

/-!
I use representatives in the binary sequence group modulo finitely supported
translations, with the normalized outer measure induced by Haar measure.
Every compact subset of the representative set is null. A σ-embedding would
give a map into that set which is continuous on a compact set of positive
measure in the cube.
-/
noncomputable section
open Set MeasureTheory Filter Topology Function
open scoped ENNReal Pointwise
namespace OMA.Mo176329
private abbrev Bit := ZMod 2
private abbrev Cant := ℕ → Bit
private abbrev Sh := ℕ →₀ Bit

private abbrev m : Measure Cant := Measure.addHaar
private abbrev H : AddSubgroup Cant := (Finsupp.coeFnAddHom : Sh →+ Cant).range

private def rep (x : Cant) : Cant := Quotient.out (QuotientAddGroup.mk' H x)
private def V : Set Cant := range rep

private lemma rep_class (x : Cant) : QuotientAddGroup.mk' H (rep x) = QuotientAddGroup.mk' H x :=
  Quotient.out_eq _

private lemma unique_rep {x y : Cant} (hx : x ∈ V) (hy : y ∈ V) (hh : y-x ∈ H) : x = y := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  have e : QuotientAddGroup.mk' H (rep b) = QuotientAddGroup.mk' H (rep a) :=
    QuotientAddGroup.eq_iff_sub_mem.mpr hh
  rw [rep_class,rep_class] at e
  exact congrArg Quotient.out e.symm

private lemma cover_all : (univ : Set Cant) ⊆ ⋃ a : Sh, (fun x : Cant => x + a) ⁻¹' V := by
  intro x _
  have h : rep x - x ∈ H := QuotientAddGroup.eq_iff_sub_mem.mp (rep_class x)
  obtain ⟨a,ha⟩ := h
  apply mem_iUnion.mpr
  refine ⟨a,?_⟩
  change x + (a: Cant) ∈ V
  change (a : Cant) = rep x - x at ha
  rw [ha,add_sub_cancel]
  exact mem_range_self x

private lemma positive_V : m V ≠ 0 := by
  intro h
  have HH : m (⋃ a : Sh, (fun x : Cant => x + a) ⁻¹' V) = 0 := by
    apply measure_iUnion_null
    intro a; simpa using h
  have hu := measure_mono_null cover_all HH
  exact (NeZero.ne (m univ)) hu

private lemma compact_null {B : Set Cant} (hB : IsCompact B) (hsub : B ⊆ V) : m B = 0 := by
  let t (n : ℕ) : Sh := Finsupp.single n 1
  let E (n : ℕ) := (fun x : Cant => x + (t n : Cant)) ⁻¹' B
  have hd : Pairwise (Disjoint on E) := by
    intro i j hij
    apply disjoint_left.mpr
    intro x hi hj
    have h1 : x+(t i:Cant) ∈ V := hsub hi
    have h2 : x+(t j:Cant) ∈ V := hsub hj
    have hh : (x+(t j:Cant))-(x+(t i:Cant)) ∈ H := by
      refine ⟨t j - t i,?_⟩
      change (t j:Cant)-(t i:Cant) = _
      abel
    have h := add_left_cancel (unique_rep h1 h2 hh)
    have hf := congrFun h i
    simp [t,hij] at hf
  have hm (n) : MeasurableSet (E n) := hB.isClosed.measurableSet.preimage (measurable_id.add_const _)
  have he (n) : m (E n) = m B := measure_preimage_add_right m _ B
  have hfinite := measure_ne_top m (⋃ n, E n)
  rw [measure_iUnion hd hm] at hfinite
  by_contra hn
  exact hfinite (by simp only [he,ENNReal.tsum_const_eq_top_of_ne_zero hn])

private abbrev outer : OuterMeasure V := OuterMeasure.comap (Subtype.val : V → Cant) m.toOuterMeasure
private lemma car : (inferInstance : MeasurableSpace V) ≤ outer.caratheodory := by
  rintro s ⟨B,hB,rfl⟩
  intro t
  change m (Subtype.val '' t) = m (Subtype.val '' (t ∩ (Subtype.val ⁻¹' B))) + m (Subtype.val '' (t \ (Subtype.val ⁻¹' B)))
  rw [Set.image_inter_preimage,Set.image_sdiff_preimage]
  exact (measure_inter_add_sdiff _ hB).symm

private def raw : Measure V := outer.toMeasure car
private lemma raw_apply (s : Set V) (hs : MeasurableSet s) : raw s = m (Subtype.val '' s) :=
  toMeasure_apply _ _ hs

private def law : Measure V := (m V)⁻¹ • raw
private instance : IsProbabilityMeasure law := by
  constructor
  simp [law,raw_apply _ MeasurableSet.univ]
  exact ENNReal.inv_mul_cancel positive_V (measure_ne_top _ _)

private lemma law_null {B : Set Cant} (hc : IsCompact B) (hb : B ⊆ V) :
    law ((Subtype.val : V → Cant) ⁻¹' B) = 0 := by
  rw [law,Measure.smul_apply,raw_apply _ (hc.isClosed.measurableSet.preimage measurable_subtype_coe)]
  simp [image_preimage_eq_inter_range,inter_eq_left.mpr hb,compact_null hc hb]

private abbrev Cube (K : Type*) := K → unitInterval

private lemma countable_coords {K : Type*} {E : Set (Cube K)} (hE : MeasurableSet E) :
    ∃ s : Set K, s.Countable ∧ ∃ B : Set (Cube s), MeasurableSet B ∧
      E = s.domRestrict ⁻¹' B := by
  classical
  change @MeasurableSet _ MeasurableSpace.pi E at hE
  rw [MeasurableSpace.pi_eq_generateFrom_projections] at hE
  induction E, hE using MeasurableSpace.generateFrom_induction with
  | hC t ht _ =>
    obtain ⟨i,A,ha,rfl⟩ := ht
    let s : Set K := {i}
    let j : s := ⟨i,by simp [s]⟩
    exact ⟨s,countable_singleton _,(fun x : Cube s => x j) ⁻¹' A, ha.preimage (measurable_pi_apply _),rfl⟩
  | empty => exact ⟨∅,countable_empty,∅,MeasurableSet.empty,rfl⟩
  | compl t _ ih =>
    obtain ⟨s,hs,B,hB,rfl⟩ := ih
    exact ⟨s,hs,Bᶜ,hB.compl,rfl⟩
  | iUnion f _ ih =>
    choose s hs B hB he using ih
    let S := ⋃ n, s n
    let r (n : ℕ) (x : Cube S) : Cube (s n) := fun i => x ⟨i.val,mem_iUnion.mpr ⟨n,i.property⟩⟩
    refine ⟨S,countable_iUnion hs,⋃ n, r n ⁻¹' B n,MeasurableSet.iUnion fun n => (hB n).preimage ?_,?_⟩
    · exact measurable_pi_lambda _ fun i => measurable_pi_apply _
    · ext x
      simp only [mem_iUnion,mem_preimage]
      exact exists_congr fun n => by rw [he n]; rfl

private lemma inner_closed {K : Type*} (ν : Measure (Cube K)) [IsFiniteMeasure ν]
    {E : Set (Cube K)} (he : NullMeasurableSet E ν) {δ : ℝ≥0∞} (hδ : δ ≠ 0) :
    ∃ F ⊆ E, IsClosed F ∧ ν (E \ F) < δ := by
  obtain ⟨U,hu,hm,ha⟩ := he.exists_measurable_subset_ae_eq
  obtain ⟨s,hs,B,hB,rfl⟩ := countable_coords hm
  have : Countable s := hs
  let r : Cube K → Cube s := s.domRestrict
  have hr : Measurable r := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hc : Continuous r := continuous_pi fun _ => continuous_apply _
  obtain ⟨F,hFB,hFc,hF⟩ := hB.exists_isClosed_sdiff_lt (μ := ν.map r) (measure_ne_top _ _) hδ
  refine ⟨r ⁻¹' F,(preimage_mono hFB).trans hu,hFc.preimage hc,?_⟩
  rw [Measure.map_apply hr (hB.diff hFc.measurableSet)] at hF
  have hd : E \ (r ⁻¹' F) =ᵐ[ν] (r ⁻¹' B) \ (r ⁻¹' F) := by
    filter_upwards [ha] with x hx
    change (x ∈ E ∧ x ∉ r ⁻¹' F) = (x ∈ r ⁻¹' B ∧ x ∉ r ⁻¹' F)
    apply propext
    exact and_congr_left (fun _ => (Iff.of_eq hx).symm)
  exact (measure_congr hd).trans_lt hF

private abbrev MS (X : Type*) [MeasurableSpace X] := {s : Set X // MeasurableSet s}
private def co {X : Type*} [MeasurableSpace X] (s : MS X) : MS X := ⟨s.valᶜ,s.property.compl⟩
private def su {X : Type*} [MeasurableSpace X] (s : ℕ → MS X) : MS X :=
  ⟨⋃ n,(s n).val,MeasurableSet.iUnion fun n => (s n).property⟩
private def si {X : Type*} [MeasurableSpace X] (s : ℕ → MS X) : MS X :=
  ⟨⋂ n,(s n).val,MeasurableSet.iInter fun n => (s n).property⟩
private abbrev emptyS : MS V := ⟨∅,MeasurableSet.empty⟩
private abbrev fullS : MS V := ⟨univ,MeasurableSet.univ⟩
private def cup (a b : MS V) : MS V := ⟨a.val ∪ b.val,a.property.union b.property⟩

private structure Act {Y : Type*} (f : MS V → Set Y) : Prop where
  compl (a) : f (co a) = (f a)ᶜ
  union (s) : f (su s) = ⋃ n, f (s n)

private lemma union_pair {X : Type*} (a b : Set X) :
    (⋃ n : ℕ, if n=0 then a else b) = a ∪ b := by
  ext x
  constructor
  · intro hx; obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    by_cases he : i=0
    · exact Or.inl (by simpa [he] using hi)
    · exact Or.inr (by simpa [he] using hi)
  · rintro (hx|hx)
    · exact mem_iUnion.mpr ⟨0,by simpa using hx⟩
    · exact mem_iUnion.mpr ⟨1,by simpa using hx⟩

private lemma act_pair {Y : Type*} {f : MS V → Set Y} (h : Act f) (a b : MS V) :
    f (cup a b) = f a ∪ f b := by
  let s (n : ℕ) := if n=0 then a else b
  have he : su s = cup a b := by
    apply Subtype.ext
    change (⋃ n,(s n).val) = a.val ∪ b.val
    simpa only [s,apply_ite Subtype.val] using union_pair a.val b.val
  rw [← he,h.union]
  simpa only [s,apply_ite f] using union_pair (f a) (f b)

private lemma act_empty {Y : Type*} {f : MS V → Set Y} (h : Act f) : f emptyS = ∅ := by
  have he : cup emptyS (co emptyS) = fullS := by apply Subtype.ext; simp [cup,co]
  have hfull : f fullS = univ := by
    rw [← he,act_pair h,h.compl,union_compl_self]
  have he' : co fullS = emptyS := by apply Subtype.ext; simp [co]
  rw [← he',h.compl,hfull,compl_univ]

private lemma act_mono {Y : Type*} {f : MS V → Set Y} (h : Act f) {a b : MS V}
    (hab : a.val ⊆ b.val) : f a ⊆ f b := by
  have he : cup a b = b := Subtype.ext (union_eq_right.mpr hab)
  rw [← union_eq_right,← act_pair h,he]

private lemma act_inter {Y : Type*} {f : MS V → Set Y} (h : Act f) (s : ℕ → MS V) :
    f (si s) = ⋂ n, f (s n) := by
  have hh : si s = co (su (fun n => co (s n))) := by apply Subtype.ext; simp [si,co,su]
  rw [hh,h.compl,h.union]
  simp only [h.compl,compl_iUnion,compl_compl]

private def bits (n : ℕ) (b : Bit) : MS V :=
  ⟨{x | x.val n = b},by
    change MeasurableSet ((fun x : V => x.val n) ⁻¹' {b})
    have he : Measurable (fun c : Cant => c n) := measurable_pi_apply n
    exact (measurableSet_singleton b).preimage (he.comp (measurable_subtype_coe : Measurable (Subtype.val : V → Cant)))⟩

private lemma bit_values (b : Bit) : b=0 ∨ b=1 := by
  exact (by decide : ∀ t : Fin 2, t=0 ∨ t=1) b

private lemma realize {Y : Type*} {f : MS V → Set Y} (h : Act f) :
    ∃ g : Y → V, ∀ a : MS V, f a = g ⁻¹' a.val := by
  classical
  have get (y : Y) : ∃ x : V, y ∈ f ⟨{x},measurableSet_singleton x⟩ := by
    let A (n : ℕ) := bits n 1
    let s (n : ℕ) := if y ∈ f (A n) then A n else co (A n)
    have hy : y ∈ f (si s) := by
      rw [act_inter h]; apply mem_iInter.mpr; intro n
      by_cases hv : y ∈ f (A n) <;> simp [s,hv,h.compl]
    have hne : (si s).val.Nonempty := by
      by_contra H
      have he : si s = emptyS := Subtype.ext (not_nonempty_iff_eq_empty.mp H)
      rw [he,act_empty h] at hy
      exact hy
    obtain ⟨x,hx⟩ := hne
    refine ⟨x,act_mono h (a := si s) (b := ⟨{x},measurableSet_singleton x⟩) ?_ hy⟩
    intro z hz
    apply mem_singleton_iff.mpr
    apply Subtype.ext
    funext n
    have h1 := mem_iInter.mp hx n
    have h2 := mem_iInter.mp hz n
    change x ∈ (s n).val at h1
    change z ∈ (s n).val at h2
    by_cases hv : y ∈ f (A n)
    · rw [show s n = A n from if_pos hv] at h1 h2
      change x.val n = 1 at h1
      change z.val n = 1 at h2
      exact h2.trans h1.symm
    · rw [show s n = co (A n) from if_neg hv] at h1 h2
      change x.val n ≠ 1 at h1
      change z.val n ≠ 1 at h2
      exact ((bit_values _).resolve_right h2).trans ((bit_values _).resolve_right h1).symm
  choose g hg using get
  refine ⟨g,fun a => ?_⟩
  ext y
  change y ∈ f a ↔ g y ∈ a.val
  constructor
  · intro hy
    by_contra hn
    have hh := act_mono h (a := ⟨{g y},measurableSet_singleton _⟩) (b := co a)
      (singleton_subset_iff.mpr hn) (hg y)
    rw [h.compl] at hh
    exact hh hy
  · intro hy
    exact act_mono h (a := ⟨{g y},measurableSet_singleton _⟩) (b := a) (singleton_subset_iff.mpr hy) (hg y)

private theorem impossible {K : Type*} (ν : Measure (Cube K)) [IsProbabilityMeasure ν] (g : Cube K → V)
    (hm : ∀ a : MS V, NullMeasurableSet (g ⁻¹' a.val) ν ∧ ν (g ⁻¹' a.val) = law a.val) : False := by
  classical
  let E (i : ℕ × Bit) := g ⁻¹' (bits i.1 i.2).val
  obtain ⟨δ,hδ,hsum⟩ := ENNReal.exists_pos_sum_of_countable' (ε := 1) one_ne_zero (ℕ × Bit)
  choose F hFE hFc hε using fun i : ℕ × Bit =>
    inner_closed ν (hm (bits i.1 i.2)).1 (hδ i).ne'
  let L := ⋂ n : ℕ, ⋃ b : Bit, F (n,b)
  have hL : IsClosed L := isClosed_iInter fun n => isClosed_iUnion_of_finite fun b => hFc (n,b)
  have cov : Lᶜ ⊆ ⋃ i, E i \ F i := by
    intro y hy
    change y ∉ ⋂ n : ℕ, ⋃ b : Bit, F (n,b) at hy
    simp only [mem_iInter,mem_iUnion,not_forall,not_exists] at hy
    obtain ⟨n,hn⟩ := hy
    let b := (g y).val n
    exact mem_iUnion.mpr ⟨(n,b), rfl, hn b⟩
  have hsmall : ν Lᶜ < 1 := calc
    _ ≤ _ := measure_mono cov
    _ ≤ _ := measure_iUnion_le _
    _ < 1 := (ENNReal.tsum_le_tsum (fun i => (hε i).le)).trans_lt hsum
  have hpos : ν L ≠ 0 := by
    intro hz
    have h := measure_union_le (μ := ν) L Lᶜ
    rw [union_compl_self,measure_univ,hz,zero_add] at h
    exact (not_lt_of_ge h) hsmall
  have onL (x : L) (n : ℕ) (b : Bit) : (g x.val).val n = b ↔ x.val ∈ F (n,b) := by
    constructor
    · obtain ⟨c,hc⟩ := mem_iUnion.mp (mem_iInter.mp x.property n)
      have ht : (g x.val).val n = c := hFE _ hc
      intro H
      rwa [H.symm.trans ht]
    · exact fun H => hFE _ H
  let w : L → Cant := fun x => (g x.val).val
  have hw : Continuous w := by
    apply continuous_pi
    intro n
    apply continuous_iff_isClosed.mpr
    intro s _
    have he : (fun x : L => (w x) n) ⁻¹' s = ⋃ b : ↥s, (Subtype.val : L → Cube K) ⁻¹' F (n,b.val) := by
      ext x
      constructor
      · intro hx
        exact mem_iUnion.mpr ⟨⟨(w x) n,hx⟩,(onL _ _ _).mp rfl⟩
      · intro hx
        obtain ⟨b,hb⟩ := mem_iUnion.mp hx
        change (g x.val).val n ∈ s
        rw [(onL _ _ _).mpr hb]
        exact b.property
    rw [he]
    exact isClosed_iUnion_of_finite fun b => (hFc _).preimage continuous_subtype_val
  have : CompactSpace L := isCompact_iff_compactSpace.mp hL.isCompact
  have HB : IsCompact (range w) := isCompact_range hw
  have HU : range w ⊆ V := by rintro _ ⟨x,rfl⟩; exact (g x.val).property
  let A : MS V := ⟨Subtype.val ⁻¹' range w,HB.isClosed.measurableSet.preimage measurable_subtype_coe⟩
  have hz : ν (g ⁻¹' A.val) = 0 := (hm A).2.trans (law_null HB HU)
  apply hpos (measure_mono_null _ hz)
  intro y hy
  exact ⟨⟨y,hy⟩,rfl⟩

end OMA.Mo176329

open OMA.Mo176329 MeasureTheory in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_176329.main) := by
  intro HH
  obtain ⟨K,f,_,hv,hc,hu⟩ := HH V law
  obtain ⟨g,hg⟩ := realize (f := f) ⟨hc,hu⟩
  apply impossible (Measure.infinitePi (fun _ : K => (volume : Measure unitInterval))) g
  intro a
  exact hg a ▸ hv a
