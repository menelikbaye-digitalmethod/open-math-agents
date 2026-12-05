import OMAStatements.S_mo_313507
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.Analysis.Real.Cardinality

-- Credit: @shalunov
-- The large-covering-number case uses the transfinite splitting method of
-- Rałowski and Żeberski, Complete nonmeasurability in regular families, Theorem 3.1.
-- The remaining case asks for a transversal avoiding entire cover members.
namespace OMA.R_mo_313507_R1

open Set Cardinal OMA.S_mo_313507
open scoped Cardinal

/-- A combinatorial splitting lemma for a point-countable indexed cover. -/
def H1 : Prop := ∀ (X K J : Type) [LinearOrder J] [WellFoundedLT J],
    (∀ j : J, #(Set.Iio j) < 𝔠) → ∀ (F : K → Set X) (T : J → Set X),
    (∀ x, ∃ k, x ∈ F k) → (∀ x, {k | x ∈ F k}.Countable) →
    (∀ j (c : Set K), #c < 𝔠 → ∃ x ∈ T j, ∀ k ∈ c, x ∉ F k) →
    ∃ B : Set K, ∀ j, (T j ∩ ⋃ k ∈ B, F k).Nonempty ∧ (T j \ ⋃ k ∈ B, F k).Nonempty

/-- In the small-cover case, find witnesses excluded from an entire member meeting
    each positive Borel set. The witness set must itself meet all positive Borel sets. -/
def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [PolishSpace X] (I A : Set (Set X)),
    IsSigmaIdealWithBorelBase I → A ⊆ I → ⋃₀ A = Set.univ →
    (∀ x : X, {a : Set X | a ∈ A ∧ x ∈ a}.Finite) →
    (∃ s : Set X, @MeasurableSet X (borel X) s ∧ s ∉ I ∧
      ∃ c : Set (Set X), c ⊆ A ∧ #c < 𝔠 ∧ s ⊆ ⋃₀ c) →
    ∃ W : Set X, ∀ s : Set X, @MeasurableSet X (borel X) s → s ∉ I →
      (s ∩ W).Nonempty ∧ ∃ a ∈ A, Disjoint a W ∧ (s ∩ a).Nonempty

theorem main : H1 → H2 → type_of% @OMA.S_mo_313507.main := by
  classical
  intro hlarge hsparse X _ _ I A hI hAI hcover hfinite
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  by_cases hsmall : ∃ s : Set X, MeasurableSet s ∧ s ∉ I ∧
      ∃ c : Set (Set X), c ⊆ A ∧ #c < 𝔠 ∧ s ⊆ ⋃₀ c
  · obtain ⟨W, hW⟩ := hsparse X I A hI hAI hcover hfinite hsmall
    refine ⟨{a ∈ A | Disjoint a W}, fun _ ha => ha.1, ?_⟩
    intro s hs hn
    obtain ⟨⟨y, hys, hyW⟩, a, ha, had, x, hxs, hxa⟩ := hW s hs hn
    refine ⟨⟨x, hxs, a, ⟨ha, had⟩, hxa⟩, y, hys, ?_⟩
    rintro ⟨b, hb, hyb⟩
    exact Set.disjoint_left.mp hb.2 hyb hyW
  · let P : Set (Set X) := {s | MeasurableSet s ∧ s ∉ I}
    have hPcard : #P ≤ 𝔠 := by
      obtain ⟨g, hgcount, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := X)
      calc
        #P ≤ #({s : Set X | MeasurableSet s}) := Cardinal.mk_le_mk_of_subset fun _ hs => hs.1
        _ ≤ 𝔠 := by
          rw [hgen]
          exact MeasurableSpace.cardinal_measurableSet_le_continuum (hgcount.le_aleph0.trans aleph0_le_continuum)
    let J := (#P).ord.ToType
    let e : J ≃ P := (Cardinal.eq.mp (Cardinal.mk_ord_toType (#P))).some
    have hinit (i : J) : #(Set.Iio i) < 𝔠 := (Cardinal.mk_Iio_toType_ord_lt i).trans_le hPcard
    have covers (x : X) : ∃ a : A, x ∈ (a : Set X) := by
      have hx : x ∈ ⋃₀ A := hcover.symm ▸ Set.mem_univ x
      obtain ⟨a, ha, hxa⟩ := hx
      exact ⟨⟨a, ha⟩, hxa⟩
    have stars (x : X) : {a : A | x ∈ (a : Set X)}.Countable := by
      apply ((hfinite x).countable.preimage (f := Subtype.val) Subtype.val_injective).mono
      exact fun a ha => ⟨a.property, ha⟩
    have fresh (i : J) (c : Set A) (hc : #c < 𝔠) :
        ∃ x ∈ (e i).val, ∀ a ∈ c, x ∉ (a : Set X) := by
      let D : Set (Set X) := Subtype.val '' c
      have hnot : ¬ (e i).val ⊆ ⋃₀ D := by
        intro hsub
        apply hsmall
        exact ⟨(e i).val, (e i).property.1, (e i).property.2, D,
          fun _ ⟨a, _, h⟩ => h ▸ a.property, Cardinal.mk_image_le.trans_lt hc, hsub⟩
      obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hnot
      exact ⟨x, hx, fun a ha hxa => hout ⟨a.val, ⟨a, ha, rfl⟩, hxa⟩⟩
    obtain ⟨B, hB⟩ := hlarge X A J hinit (fun a : A => (a : Set X))
      (fun i => (e i).val) covers stars fresh
    refine ⟨Subtype.val '' B, fun _ ⟨a, _, ha⟩ => ha ▸ a.property, ?_⟩
    intro s hs hpos
    let b : P := ⟨s, hs, hpos⟩
    have hb := hB (e.symm b)
    rw [Set.sUnion_image]
    simpa [b] using hb

end OMA.R_mo_313507_R1

namespace OMA.R_mo_313507_R1

/-!
# The continuum-hypothesis case of Cichoń’s point-finite-cover problem

The conditional conclusion is a special case of Corollary 3.1 of R. Rałowski and
S. Żeberski, *Complete nonmeasurability in regular families*, arXiv:1009.1022.
The combinatorial lemma also permits countably many cover members through each point.
-/

open Set

namespace CichonCover

/-- Split every test set by coloring whole cover members. The tests have a well-order
with countable initial segments. No test is covered by countably many cover members. -/
theorem split_countable_initial_segments
    {X κ ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (hinit : ∀ i : ι, Countable (Set.Iio i)) (F : κ → Set X) (T : ι → Set X)
    (hcover : ∀ x, ∃ k, x ∈ F k) (hstar : ∀ x, {k | x ∈ F k}.Countable)
    (hfresh : ∀ i (c : Set κ), c.Countable → ∃ x ∈ T i, ∀ k ∈ c, x ∉ F k) :
    ∃ B : Set κ, ∀ i, (T i ∩ ⋃ k ∈ B, F k).Nonempty ∧ (T i \ ⋃ k ∈ B, F k).Nonempty := by
  classical
  let star (x : X) : Set κ := {k | x ∈ F k}
  let past (i : ι) (g : ∀ j, j < i → X × X) : Set κ :=
    ⋃ j : Set.Iio i, star (g j.1 j.2).1 ∪ star (g j.1 j.2).2
  have choosePair (i : ι) (g : ∀ j, j < i → X × X) : ∃ p : X × X,
      p.1 ∈ T i ∧ p.2 ∈ T i ∧
      (∀ k ∈ past i g, p.1 ∉ F k ∧ p.2 ∉ F k) ∧ (∀ k ∈ star p.1, p.2 ∉ F k) := by
    letI := hinit i
    have hp : (past i g).Countable :=
      Set.countable_iUnion fun j => (hstar _).union (hstar _)
    obtain ⟨x, hx, hxavoid⟩ := hfresh i _ hp
    obtain ⟨y, hy, hyavoid⟩ := hfresh i _ (hp.union (hstar x))
    exact ⟨(x, y), hx, hy, fun k hk => ⟨hxavoid k hk, hyavoid k (Or.inl hk)⟩,
      fun k hk => hyavoid k (Or.inr hk)⟩
  let step (i : ι) (g : ∀ j, j < i → X × X) := (choosePair i g).choose
  let pair : ι → X × X := wellFounded_lt.fix step
  have good (i : ι) : (pair i).1 ∈ T i ∧ (pair i).2 ∈ T i ∧
      (∀ k ∈ past i (fun j _ => pair j), (pair i).1 ∉ F k ∧ (pair i).2 ∉ F k) ∧
      (∀ k ∈ star (pair i).1, (pair i).2 ∉ F k) := by
    have hi : pair i = step i (fun j _ => pair j) := wellFounded_lt.fix_eq step i
    rw [hi]
    exact (choosePair i (fun j _ => pair j)).choose_spec
  have disjoint (i j : ι) (k : κ) (hx : (pair i).1 ∈ F k) : (pair j).2 ∉ F k := by
    rcases lt_trichotomy i j with hij | heq | hji
    · apply ((good j).2.2.1 k _).2
      exact Set.mem_iUnion.mpr ⟨⟨i, hij⟩, Or.inl hx⟩
    · subst j
      exact (good i).2.2.2 k hx
    · intro hy
      apply ((good i).2.2.1 k _).1 hx
      exact Set.mem_iUnion.mpr ⟨⟨j, hji⟩, Or.inr hy⟩
  let B : Set κ := {k | ∃ i, (pair i).1 ∈ F k}
  refine ⟨B, fun i => ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hcover (pair i).1
    exact ⟨(pair i).1, (good i).1, Set.mem_iUnion₂.mpr ⟨k, ⟨i, hk⟩, hk⟩⟩
  · refine ⟨(pair i).2, (good i).2.1, ?_⟩
    intro h
    obtain ⟨k, ⟨j, hj⟩, hk⟩ := Set.mem_iUnion₂.mp h
    exact disjoint j i k hj hk

end CichonCover

namespace CichonCover
open Cardinal OMA.S_mo_313507

/-- Cichoń's point-finite-cover question has a positive answer assuming CH. -/
theorem conditional_answer (hCH : continuum.{0} = ℵ₁) : type_of% @OMA.S_mo_313507.main := by
  classical
  intro X _ _ I A hI hAI hcover hfinite
  letI : MeasurableSpace X := borel X
  letI : BorelSpace X := ⟨rfl⟩
  let P : Set (Set X) := {s | MeasurableSet s ∧ s ∉ I}
  have hPcard : #P ≤ ℵ₁ := by
    obtain ⟨g, hgcount, hgen⟩ := MeasurableSpace.CountablyGenerated.isCountablyGenerated (α := X)
    calc
      #P ≤ #({s : Set X | MeasurableSet s}) := Cardinal.mk_le_mk_of_subset fun _ hs => hs.1
      _ ≤ continuum := by
        change #({s : Set X | @MeasurableSet X _ s}) ≤ _
        rw [hgen]
        exact MeasurableSpace.cardinal_measurableSet_le_continuum (hgcount.le_aleph0.trans aleph0_le_continuum)
      _ = ℵ₁ := hCH
  let J := (#P).ord.ToType
  let e : J ≃ P := (Cardinal.eq.mp (Cardinal.mk_ord_toType (#P))).some
  have hinit (i : J) : Countable (Set.Iio i) := by
    apply Cardinal.mk_le_aleph0_iff.mp
    apply Cardinal.lt_aleph_one_iff.mp
    exact (Cardinal.mk_Iio_toType_ord_lt i).trans_le hPcard
  have covers (x : X) : ∃ a : A, x ∈ (a : Set X) := by
    have hx : x ∈ ⋃₀ A := hcover.symm ▸ Set.mem_univ x
    obtain ⟨a, ha, hxa⟩ := hx
    exact ⟨⟨a, ha⟩, hxa⟩
  have stars (x : X) : {a : A | x ∈ (a : Set X)}.Countable := by
    apply ((hfinite x).countable.preimage (f := Subtype.val) Subtype.val_injective).mono
    exact fun a ha => ⟨a.property, ha⟩
  have fresh (i : J) (c : Set A) (hc : c.Countable) :
      ∃ x ∈ (e i).val, ∀ a ∈ c, x ∉ (a : Set X) := by
    let D : Set (Set X) := Subtype.val '' c
    have hD : D.Countable := hc.image _
    let f := Set.enumerateCountable hD (∅ : Set X)
    have small : (⋃ n, f n) ∈ I := by
      apply hI.2.2.1
      intro n
      have hn : f n ∈ insert (∅ : Set X) D := Set.range_enumerateCountable_subset hD _ ⟨n, rfl⟩
      rcases hn with hempty | ⟨a, _, heq⟩
      · exact hempty ▸ hI.1
      · rw [← heq]
        exact hAI a.property
    have hnot : ¬ (e i).val ⊆ ⋃ n, f n := fun hsub => (e i).property.2 (hI.2.1 hsub small)
    obtain ⟨x, hx, hout⟩ := Set.not_subset.mp hnot
    refine ⟨x, hx, fun a ha hxa => hout ?_⟩
    obtain ⟨n, hn⟩ := Set.subset_range_enumerate hD (∅ : Set X) ⟨a, ha, rfl⟩
    have hn' : f n = (a : Set X) := hn
    exact Set.mem_iUnion.mpr ⟨n, by rwa [hn']⟩
  obtain ⟨B, hB⟩ := split_countable_initial_segments hinit (fun a : A => (a : Set X))
    (fun i => (e i).val) covers stars fresh
  refine ⟨Subtype.val '' B, fun _ ⟨a, _, ha⟩ => ha ▸ a.property, ?_⟩
  intro s hs hpos
  let b : P := ⟨s, hs, hpos⟩
  have hb := hB (e.symm b)
  rw [Set.sUnion_image]
  simpa [b] using hb

end CichonCover
/-!
# A conditional counterexample to Cichoń's point-finite-cover question

A Polish line covered by a countably directed increasing chain of proper Borel sets,
with all subfamilies of its index set coded by reals, admits the rectangle construction
below. The ideal consists of sets bounded by one horizontal strip. Its point-finite
cover is a partition. Every subfamily misses, or contains, a whole positive vertical line.
-/

open Set
namespace CichonCover

/-- The singleton assumption in the handwritten question follows from the other hypotheses. -/
theorem singletons_mem_of_cover {X : Type} [TopologicalSpace X] {I A : Set (Set X)}
    (hi : OMA.S_mo_313507.IsSigmaIdealWithBorelBase I) (ha : A ⊆ I)
    (hcover : ⋃₀ A = Set.univ) (x : X) : {x} ∈ I := by
  have hx : x ∈ ⋃₀ A := hcover.symm ▸ Set.mem_univ x
  obtain ⟨a, hA, hxa⟩ := hx
  exact hi.2.1 (Set.singleton_subset_iff.mpr hxa) (ha hA)

theorem conditional_counterexample_space {Y : Type} [TopologicalSpace Y] [PolishSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] {J : Type} [LinearOrder J] [Nonempty J]
    (H : J → Set Y) (hmono : Monotone H) (hborel : ∀ j, MeasurableSet (H j))
    (hproper : ∀ j, H j ≠ Set.univ) (hcover : ∀ y, ∃ j, y ∈ H j)
    (hbound : ∀ f : ℕ → J, ∃ j, ∀ n, f n ≤ j)
    (code : ℝ → Set J) (hcoding : Function.Surjective code) :
    ¬ (type_of% @OMA.S_mo_313507.main) := by
  classical
  intro hmain
  let cof (S : Set J) := ∀ j : J, ∃ k ∈ S, j ≤ k
  let allowed (t : ℝ) : Set J := if cof (code t) then code t else Set.univ
  have large (t : ℝ) : cof (allowed t) := by
    by_cases h : cof (code t)
    · simpa [allowed, h] using h
    · intro j
      exact ⟨j, by simp [allowed, h], le_rfl⟩
  have assign (p : ℝ × Y) : ∃ k ∈ allowed p.1, p.2 ∈ H k := by
    obtain ⟨j, hj⟩ := hcover p.2
    obtain ⟨k, hk, hjk⟩ := large p.1 j
    exact ⟨k, hk, hmono hjk hj⟩
  let c (p : ℝ × Y) := (assign p).choose
  have hc (p : ℝ × Y) : c p ∈ allowed p.1 ∧ p.2 ∈ H (c p) := (assign p).choose_spec
  let strip (j : J) : Set (ℝ × Y) := Prod.snd ⁻¹' H j
  let I : Set (Set (ℝ × Y)) := {s | ∃ j, s ⊆ strip j}
  let F (j : J) : Set (ℝ × Y) := {p | c p = j}
  let A := Set.range F
  have hI : OMA.S_mo_313507.IsSigmaIdealWithBorelBase I := by
    refine ⟨⟨Classical.arbitrary J, Set.empty_subset _⟩, ?_, ?_, ?_⟩
    · rintro a b hab ⟨j, hj⟩
      exact ⟨j, hab.trans hj⟩
    · intro f hf
      choose g hg using hf
      obtain ⟨j, hj⟩ := hbound g
      refine ⟨j, ?_⟩
      intro p hp
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hp
      exact hmono (hj n) (hg n hn)
    · rintro a ⟨j, hj⟩
      refine ⟨strip j, ⟨j, Set.Subset.rfl⟩, hj, ?_⟩
      rw [← BorelSpace.measurable_eq (α := ℝ × Y)]
      exact (hborel j).preimage measurable_snd
  have hAI : A ⊆ I := by
    rintro a ⟨j, rfl⟩
    refine ⟨j, fun p hp => ?_⟩
    have e : c p = j := hp
    exact e ▸ (hc p).2
  have hAcover : ⋃₀ A = Set.univ := Set.eq_univ_of_forall fun p =>
    ⟨F (c p), ⟨c p, rfl⟩, rfl⟩
  have hfinite (p : ℝ × Y) : {a : Set (ℝ × Y) | a ∈ A ∧ p ∈ a}.Finite := by
    apply (Set.finite_singleton (F (c p))).subset
    rintro a ⟨⟨j, rfl⟩, hp⟩
    have e : c p = j := hp
    simp [e]
  obtain ⟨B, hBA, hB⟩ := hmain (ℝ × Y) I A hI hAI hAcover hfinite
  let V (t : ℝ) : Set (ℝ × Y) := Prod.fst ⁻¹' {t}
  have hV (t : ℝ) : @MeasurableSet _ (borel (ℝ × Y)) (V t) := by
    rw [← BorelSpace.measurable_eq (α := ℝ × Y)]
    exact (measurableSet_singleton t).preimage measurable_fst
  have positive (t : ℝ) : V t ∉ I := by
    rintro ⟨j, hj⟩
    apply hproper j
    apply Set.eq_univ_of_forall
    intro y
    exact hj (show (t, y) ∈ V t from rfl)
  let K : Set J := {j | F j ∈ B}
  by_cases hk : cof K
  · obtain ⟨t, ht⟩ := hcoding K
    have hallow : allowed t = K := by simp [allowed, ht, hk]
    obtain ⟨p, hv, hout⟩ := (hB (V t) (hV t) (positive t)).2
    have hpt : p.1 = t := hv
    have hj := (hc p).1
    rw [hpt, hallow] at hj
    exact hout ⟨F (c p), hj, rfl⟩
  · have hkc : cof Kᶜ := by
      change ¬ ∀ j : J, ∃ k ∈ K, j ≤ k at hk
      push Not at hk
      obtain ⟨j, hj⟩ := hk
      intro i
      refine ⟨max i j, ?_, le_max_left _ _⟩
      exact fun hm => (not_lt_of_ge (le_max_right i j)) (hj _ hm)
    obtain ⟨t, ht⟩ := hcoding Kᶜ
    have hallow : allowed t = Kᶜ := by simp [allowed, ht, hkc]
    obtain ⟨p, hv, a, ha, hpa⟩ := (hB (V t) (hV t) (positive t)).1
    obtain ⟨j, rfl⟩ := hBA ha
    have hpt : p.1 = t := hv
    have hj := (hc p).1
    rw [hpt, hallow] at hj
    have e : c p = j := hpa
    exact hj (show c p ∈ K from e.symm ▸ ha)

theorem conditional_counterexample {J : Type} [LinearOrder J] [Nonempty J]
    (H : J → Set ℝ) (hmono : Monotone H) (hborel : ∀ j, MeasurableSet (H j))
    (hproper : ∀ j, H j ≠ Set.univ) (hcover : ∀ y, ∃ j, y ∈ H j)
    (hbound : ∀ f : ℕ → J, ∃ j, ∀ n, f n ≤ j)
    (code : ℝ → Set J) (hcoding : Function.Surjective code) :
    ¬ (type_of% @OMA.S_mo_313507.main) :=
  conditional_counterexample_space H hmono hborel hproper hcover hbound code hcoding

end CichonCover




open Cardinal Ordinal Set
namespace CichonCover

end CichonCover




namespace CichonCover

open Cardinal Ordinal

/-- Every countable ordinal occurs as the rank of a point of a Boolean-coded
well-order on the natural numbers. -/
theorem rank_witness (o : Ordinal.{0}) (ho : o < ω₁) :
    ∃ (r : ℕ → ℕ → Bool) (n : ℕ) (h : Acc (fun i j => r i j = true) n), h.rank = o := by
  classical
  have hsmall : o.card ≤ ℵ₀ := Cardinal.lt_aleph_one_iff.mp
    (Cardinal.lt_ord.mp (by simpa only [Cardinal.ord_aleph] using ho : o < (ℵ₁).ord))
  have hcard : #(o + ω).ToType = #ℕ := by
    rw [Cardinal.mk_toType, Ordinal.card_add, Ordinal.card_omega0, Cardinal.mk_nat,
      Cardinal.add_eq_right le_rfl hsmall]
  obtain ⟨e⟩ := Cardinal.eq.mp hcard.symm
  let r (i j : ℕ) : Bool := decide (e i < e j)
  let s (i j : ℕ) : Prop := r i j = true
  let w : s ≃r (fun i j : (o + ω).ToType => i < j) :=
    { toEquiv := e, map_rel_iff' := by simp [s, r] }
  letI : IsWellOrder ℕ s := w.toRelEmbedding.isWellOrder
  have ht : Ordinal.type s = o + ω := w.ordinalType_congr.trans (Ordinal.type_toType _)
  have hlt : o < Ordinal.type s := ht ▸ lt_add_of_pos_right _ Ordinal.omega0_pos
  let n := Ordinal.enum s ⟨o, hlt⟩
  refine ⟨r, n, IsWellFounded.apply s n, ?_⟩
  change IsWellFounded.rank s n = o
  rw [IsWellFounded.rank_eq_typein]
  exact Ordinal.typein_enum s hlt

end CichonCover



open Cardinal Ordinal Set
namespace CichonCover

theorem counterexample_of_power (hcard : (2 : Cardinal.{0}) ^ ℵ₁ ≤ continuum) :
    ¬ (type_of% @OMA.S_mo_313507.main) := by
  classical
  let RelCode := ℕ → ℕ → Bool
  let Index : Type := (aleph.{0} 1).ord.ToType
  let edge (c : RelCode) (m n : ℕ) := c m n = true
  let ordOf (i : Index) : Ordinal.{0} := i.toOrd


  let below (i : Index) (n : ℕ) : Set RelCode :=
    {c | ∃ h : Acc (edge c) n, h.rank < ordOf i}

  let atMost (i : Index) (n : ℕ) : Set RelCode :=
    {c | ∃ h : Acc (edge c) n, h.rank ≤ ordOf i}

  have ordOf_lt {i j : Index} : ordOf i < ordOf j ↔ i < j :=
    Ordinal.ToType.mk.symm.lt_iff_lt


  have atMost_eq (i : Index) (n : ℕ) : atMost i n =
      ⋂ m : ℕ, {c : RelCode | edge c m n}ᶜ ∪ below i m := by
    ext c
    simp only [Set.mem_iInter, Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h, hi⟩ m
      by_cases hm : edge c m n
      · exact Or.inr ⟨h.inv hm, (h.rank_lt_of_rel hm).trans_le hi⟩
      · exact Or.inl hm
    · intro hh
      have pred (m : ℕ) (hm : edge c m n) : ∃ h : Acc (edge c) m, h.rank < ordOf i :=
        (hh m).resolve_left (not_not_intro hm)
      let h : Acc (edge c) n := Acc.intro n fun m hm => (pred m hm).choose
      refine ⟨h, ?_⟩
      rw [h.rank_eq]
      apply Ordinal.iSup_le
      intro m
      exact Order.succ_le_of_lt (pred m m.property).choose_spec

  have below_eq (j : Index) (n : ℕ) : below j n =
      ⋃ i : Set.Iio j, atMost i n := by
    ext c
    constructor
    · rintro ⟨h, hj⟩
      let s : Set.Iio (ℵ₁).ord := ⟨h.rank, hj.trans (j.toOrd).property⟩
      let i : Index := Ordinal.ToType.mk s
      have hi : i.toOrd = s := OrderIso.symm_apply_apply _ _
      have hij : i < j := ordOf_lt.mp (by simpa [ordOf, hi, s] using hj)
      apply Set.mem_iUnion.mpr
      exact ⟨⟨i, hij⟩, h, by simp [ordOf, hi, s]⟩
    · intro h
      obtain ⟨⟨i, hij⟩, hi⟩ := Set.mem_iUnion.mp h
      obtain ⟨a, ha⟩ := hi
      exact ⟨a, ha.trans_lt (ordOf_lt.mpr hij)⟩

  have measurable_atMost (i : Index) (h : ∀ m, MeasurableSet (below i m)) (n : ℕ) :
      MeasurableSet (atMost i n) := by
    rw [atMost_eq]
    refine MeasurableSet.iInter fun m => MeasurableSet.union (MeasurableSet.compl ?_) (h m)
    exact (measurableSet_singleton true).preimage ((measurable_pi_apply n).comp (measurable_pi_apply m))

  have measurable_below (j : Index) : ∀ n, MeasurableSet (below j n) := by
    induction j using WellFoundedLT.induction with
    | ind j ih =>
      letI : Countable (Set.Iio j) := Cardinal.mk_le_aleph0_iff.mp
        (Cardinal.lt_aleph_one_iff.mp (Cardinal.mk_Iio_toType_ord_lt j))
      intro n
      rw [below_eq]
      exact MeasurableSet.iUnion fun i => measurable_atMost i (ih i i.property) n


  let missing (j : Index) : Set RelCode := {c | ∀ n (h : Acc (edge c) n), h.rank ≠ ordOf j}

  have measurable_missing (j : Index) : MeasurableSet (missing j) := by
    have eq : missing j = ⋂ n : ℕ, (atMost j n \ below j n)ᶜ := by
      ext c
      simp only [Set.mem_iInter, Set.mem_compl_iff, Set.mem_sdiff]
      constructor
      · rintro hc n ⟨⟨h, hs⟩, hnot⟩
        exact hnot ⟨h, hs.lt_of_ne (hc n h)⟩
      · intro hc n h heq
        apply hc n
        refine ⟨⟨h, heq.le⟩, ?_⟩
        rintro ⟨_, hlt⟩
        exact hlt.ne heq
    rw [eq]
    exact MeasurableSet.iInter fun n =>
      ((measurable_atMost j (measurable_below j) n).diff (measurable_below j n)).compl

  have missing_mono : Monotone missing := by
    intro i j hij c hi n h heq
    have hle : ordOf i ≤ h.rank := by
      rw [heq]
      exact Ordinal.ToType.mk.symm.monotone hij
    obtain ⟨m, hm, he⟩ := h.mem_range_rank_of_le hle
    exact hi m hm he


  have missing_covers (c : RelCode) : ∃ j, c ∈ missing j := by
    classical
    by_contra! hh
    have available (j : Index) : ∃ n, ∃ h : Acc (edge c) n, h.rank = ordOf j := by
      have hj := hh j
      simpa [missing] using hj
    choose f hf he using available
    have inj : Function.Injective f := by
      intro i j eq
      have hr : ordOf i = ordOf j := by
        rw [← he i, ← he j]
        congr
      apply Ordinal.ToType.mk.symm.injective
      exact Subtype.ext hr
    have hcard := Cardinal.mk_le_of_injective inj
    simpa [Index, mk_ord_toType] using hcard
  letI : PolishSpace Bool :=
    ((show Continuous Bool.toNat from continuous_of_discreteTopology).isClosedEmbedding
      (by intro a b h; cases a <;> cases b <;> first | rfl | cases h)).polishSpace
  letI : Nonempty Index := Cardinal.nonempty_ord_toType (aleph_pos 1).ne'
  have hp (j : Index) : missing j ≠ Set.univ := by
    have hj : ordOf j < ω₁ := by
      rw [← ord_aleph]
      exact j.toOrd.property
    obtain ⟨r, n, h, he⟩ := rank_witness (ordOf j) hj
    intro huo
    have hm : r ∈ missing j := huo.symm ▸ Set.mem_univ r
    exact hm n h he
  have hbound (f : ℕ → Index) : ∃ j, ∀ n, f n ≤ j := by
    by_contra! hh
    have cover : (Set.univ : Set Index) ⊆ ⋃ n, Set.Iio (f n) :=
      fun j _ => Set.mem_iUnion.mpr (hh j)
    have hc (n : ℕ) : (Set.Iio (f n)).Countable :=
      Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (mk_Iio_toType_ord_lt _))
    have hwhole := (Set.countable_iUnion hc).mono cover
    have small := Cardinal.mk_le_aleph0_iff.mpr (Set.countable_univ_iff.mp hwhole)
    exact aleph0_lt_aleph_one.{0}.not_ge (by simpa [Index, mk_ord_toType] using small)
  have hcode : #(Set Index) ≤ #ℝ := by simpa [Index, mk_set, mk_ord_toType, mk_real] using hcard
  obtain ⟨e⟩ := (Cardinal.le_def (Set Index) ℝ).mp hcode
  exact conditional_counterexample_space missing missing_mono measurable_missing hp
    missing_covers hbound (Function.invFun e) (Function.invFun_surjective e.injective)

end CichonCover

open Cardinal in
theorem CichonCover.two_cardinal_cases :
    (continuum.{0} = ℵ₁ → type_of% @OMA.S_mo_313507.main) ∧
    ((2 : Cardinal.{0}) ^ ℵ₁ ≤ continuum → ¬ (type_of% @OMA.S_mo_313507.main)) :=
  ⟨CichonCover.conditional_answer, CichonCover.counterexample_of_power⟩

end OMA.R_mo_313507_R1
