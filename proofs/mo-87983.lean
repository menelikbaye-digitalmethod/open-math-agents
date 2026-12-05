import OMAStatements.S_mo_87983
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Data.List.Induction
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Finiteness
import Mathlib.Data.Set.Functor
import Mathlib.Order.Zorn
import Mathlib.Topology.Separation.Basic
import Mathlib.Topology.Baire.BaireMeasurable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Order
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.MeasureTheory.Measure.NullMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Topology.ContinuousMap.Basic

/-!
# Incompleteness of atomless regular Borel measures on compact Hausdorff spaces

George Lowther's 2013 answer to MathOverflow 87983 constructs a closed null subset
with a continuous surjection onto Cantor space. This proof uses that construction
together with a category argument. On an irreducible compact restriction of the
surjection, the Baire property descends for saturated sets. A free ultrafilter
provides a set in Cantor space without the Baire property, whose preimage would
be Borel if the measure were complete.

https://mathoverflow.net/questions/87983/completeness-of-borel-measure
-/

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace OMA.S_mo_87983.SmallCompact

variable {X : Type*} [MeasurableSpace X]

private theorem half_subset (μ : Measure X) [IsFiniteMeasure μ] (ha : IsAtomless μ)
    {s : Set X} (hs : MeasurableSet s) (hp : 0 < μ s) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ.real t ≤ μ.real s / 2 := by
  obtain ⟨t, ht, hts, htp, hlt⟩ := ha s hs hp
  by_cases h : μ.real t ≤ μ.real s / 2
  · exact ⟨t, hts, ht, htp, h⟩
  · have hd : 0 < μ (s \ t) := by
      rw [measure_sdiff hts ht.nullMeasurableSet (measure_ne_top μ t)]
      exact tsub_pos_of_lt hlt
    refine ⟨s \ t, sdiff_subset, hs.diff ht, hd, ?_⟩
    rw [measureReal_sdiff hts ht]
    linarith

/-- A positive measurable set has positive measurable subsets of arbitrarily small measure. -/
theorem small_subset (μ : Measure X) [IsFiniteMeasure μ] (ha : IsAtomless μ)
    {s : Set X} (hs : MeasurableSet s) (hp : 0 < μ s) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧ μ t ≤ ε := by
  by_cases het : ε = ∞
  · exact ⟨s, Subset.rfl, hs, hp, het ▸ le_top⟩
  have hεr := ENNReal.toReal_pos hε.ne' het
  have hsr : 0 < μ.real s := ENNReal.toReal_pos hp.ne' (measure_ne_top μ s)
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hεr hsr) (by norm_num : (1 / 2 : ℝ) < 1)
  have aux (m : ℕ) : ∃ t ⊆ s, MeasurableSet t ∧ 0 < μ t ∧
      μ.real t ≤ (1 / 2 : ℝ) ^ m * μ.real s := by
    induction m with
    | zero => exact ⟨s, Subset.rfl, hs, hp, by simp⟩
    | succ m ih =>
      obtain ⟨t,hts,ht,htp,hb⟩ := ih
      obtain ⟨u,hut,hu,hup,hv⟩ := half_subset μ ha ht htp
      refine ⟨u,hut.trans hts,hu,hup,?_⟩
      rw [pow_succ]
      linarith
  obtain ⟨t,hts,ht,htp,hb⟩ := aux n
  refine ⟨t,hts,ht,htp, (ENNReal.toReal_le_toReal (measure_ne_top μ t) het).mp ?_⟩
  exact hb.trans ((lt_div_iff₀ hsr).mp hn).le

variable [TopologicalSpace X]

theorem exists_compact_pos (μ : Measure X) [μ.InnerRegular] (hne : μ ≠ 0) :
    ∃ C : Set X, IsCompact C ∧ 0 < μ C := by
  have hp : 0 < μ Set.univ := pos_iff_ne_zero.mpr (Measure.measure_univ_ne_zero.mpr hne)
  obtain ⟨C, _, hC, h⟩ := MeasurableSet.univ.exists_lt_isCompact hp
  exact ⟨C, hC, h⟩

variable [T2Space X] [OpensMeasurableSpace X]

/-- Two disjoint positive compact children of a given positive compact set, with a
common upper bound on their measures. -/
theorem exists_split_compact (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegular]
    (ha : IsAtomless μ) {C : Set X} (hc : IsCompact C) (hp : 0 < μ C)
    {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ K₀ K₁ : Set X, IsCompact K₀ ∧ IsCompact K₁ ∧ K₀ ⊆ C ∧ K₁ ⊆ C ∧
      Disjoint K₀ K₁ ∧ 0 < μ K₀ ∧ 0 < μ K₁ ∧ μ K₀ ≤ ε ∧ μ K₁ ≤ ε := by
  obtain ⟨s,hsc,hs,hsp,hsε⟩ := small_subset μ ha hc.isClosed.measurableSet hp hε
  obtain ⟨t,ht,hts,htp,hlt⟩ := ha s hs hsp
  have hd : 0 < μ (s \ t) := by
    rw [measure_sdiff hts ht.nullMeasurableSet (measure_ne_top μ t)]
    exact tsub_pos_of_lt hlt
  obtain ⟨K₀,h₀,c₀,p₀⟩ := ht.exists_lt_isCompact htp
  obtain ⟨K₁,h₁,c₁,p₁⟩ := (hs.diff ht).exists_lt_isCompact hd
  have hs₀ := h₀.trans hts
  have hs₁ := h₁.trans sdiff_subset
  exact ⟨K₀,K₁,c₀,c₁,hs₀.trans hsc,hs₁.trans hsc,
    disjoint_sdiff_right.mono h₀ h₁,p₀,p₁,(measure_mono hs₀).trans hsε,
    (measure_mono hs₁).trans hsε⟩

end OMA.S_mo_87983.SmallCompact

end

section

namespace OMA.S_mo_87983.SmallCompact

open Set MeasureTheory
open scoped ENNReal

/-- Split each compact cell into two disjoint compact cells of positive mass.
The common budget is normalized at the root and decreases by a factor of four
per generation. -/
theorem exists_compact_tree {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (hroot : ∃ C : Set X, IsCompact C ∧ 0 < μ C)
    (hsplit : ∀ {C : Set X}, IsCompact C → 0 < μ C → ∀ {ε : ℝ≥0∞}, 0 < ε →
      ∃ K₀ K₁ : Set X, IsCompact K₀ ∧ IsCompact K₁ ∧ K₀ ⊆ C ∧ K₁ ⊆ C ∧
        Disjoint K₀ K₁ ∧ 0 < μ K₀ ∧ 0 < μ K₁ ∧ μ K₀ ≤ ε ∧ μ K₁ ≤ ε) :
    ∃ T : List Bool → Set X, (∀ w, IsCompact (T w)) ∧ (∀ w, (T w).Nonempty) ∧
      (∀ w b, T (w ++ [b]) ⊆ T w) ∧ (∀ w, Disjoint (T (w ++ [false])) (T (w ++ [true]))) ∧
      (∀ w, μ (T w) ≤ (1 / 4 : ℝ≥0∞) ^ w.length) := by
  classical
  let P := {C : Set X // IsCompact C ∧ 0 < μ C}
  have split (p : P) (n : ℕ) : ∃ ch : Bool → P,
      (∀ b, (ch b).val ⊆ p.val) ∧ Disjoint (ch false).val (ch true).val ∧
      ∀ b, μ (ch b).val ≤ (1 / 4 : ℝ≥0∞) ^ n := by
    have hq : 0 < (1 / 4 : ℝ≥0∞) ^ n :=
      pos_iff_ne_zero.mpr (pow_ne_zero _ (by simp))
    obtain ⟨C₀, C₁, hc₀, hc₁, hs₀, hs₁, hd, hp₀, hp₁, hb₀, hb₁⟩ :=
      hsplit p.property.1 p.property.2 hq
    refine ⟨fun b => if b then ⟨C₁, hc₁, hp₁⟩ else ⟨C₀, hc₀, hp₀⟩, ?_, hd, ?_⟩
    · intro b
      cases b
      · exact hs₀
      · exact hs₁
    · intro b
      cases b
      · exact hb₀
      · exact hb₁
  choose ch hsub hdisj hbound using split
  obtain ⟨C, hc, hp⟩ := hroot
  let root := ch ⟨C, hc, hp⟩ 0 false
  let step := fun (w : List Bool) (b : Bool) (p : P) => ch p (w.length + 1) b
  let cell := fun (w : List Bool) => List.reverseRecOn (motive := fun _ => P) w root step
  have hs (w : List Bool) (b : Bool) : cell (w ++ [b]) = ch (cell w) (w.length + 1) b := by
    simp [cell, step]
  refine ⟨fun w => (cell w).val, fun w => (cell w).property.1, ?_, ?_, ?_, ?_⟩
  · intro w
    by_contra hn
    have h := (cell w).property.2
    simp [Set.not_nonempty_iff_eq_empty.mp hn] at h
  · intro w b
    change (cell (w ++ [b])).val ⊆ (cell w).val
    rw [hs]
    exact hsub _ _ _
  · intro w
    change Disjoint (cell (w ++ [false])).val (cell (w ++ [true])).val
    rw [hs, hs]
    exact hdisj _ _
  · intro w
    induction w using List.reverseRecOn with
    | nil => simpa [cell, root] using hbound (⟨C, hc, hp⟩ : P) 0 false
    | append_singleton w b _ =>
      change μ (cell (w ++ [b])).val ≤ _
      rw [hs]
      simpa using hbound (cell w) (w.length + 1) b

end OMA.S_mo_87983.SmallCompact

end

section

open Set Filter MeasureTheory
open scoped Topology ENNReal BigOperators
namespace CantorTree

abbrev Branch := ℕ → Bool

def firstBits (z : Branch) (n : ℕ) : List Bool := List.ofFn (fun i : Fin n => z i.val)

theorem prefix_succ (z : Branch) (n : ℕ) : firstBits z (n+1) = firstBits z n ++ [z n] := by
  simp only [firstBits, List.ofFn_succ', List.concat_eq_append]
  rfl

private theorem unique_branch {X : Type*} (T : List Bool → Set X)
    (dis : ∀ w, Disjoint (T (w ++ [false])) (T (w ++ [true])))
    {x : X} {z z' : Branch} (hz : ∀ n, x ∈ T (firstBits z n))
    (hz' : ∀ n, x ∈ T (firstBits z' n)) : z = z' := by
  have diff (w : List Bool) (a b : Bool) (hab : a ≠ b) :
      Disjoint (T (w ++ [a])) (T (w ++ [b])) := by
    cases a <;> cases b
    · exact (hab rfl).elim
    · exact dis w
    · exact (dis w).symm
    · exact (hab rfl).elim
  funext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have pre : firstBits z n = firstBits z' n :=
      congrArg List.ofFn (funext (fun i : Fin n => ih i.val i.isLt))
    have h₁ := hz (n+1)
    have h₂ := hz' (n+1)
    rw [prefix_succ, pre] at h₁
    rw [prefix_succ] at h₂
    by_contra ne
    exact Set.disjoint_left.mp (diff (firstBits z' n) (z n) (z' n) ne) h₁ h₂

/-- A binary tree of nested disjoint nonempty compact sets, with a geometrically
small mass budget per node, yields a compact null set mapping onto Cantor space. -/
theorem compact_null_surjection {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [MeasurableSpace X] (μ : Measure X) (T : List Bool → Set X)
    (compact : ∀ w, IsCompact (T w)) (nonempty : ∀ w, (T w).Nonempty)
    (nested : ∀ w b, T (w ++ [b]) ⊆ T w)
    (dis : ∀ w, Disjoint (T (w ++ [false])) (T (w ++ [true])))
    (budget : ∀ w, μ (T w) ≤ (1/4 : ℝ≥0∞)^w.length) :
    ∃ K : Set X, IsCompact K ∧ μ K = 0 ∧ ∃ f : C(K, Branch), Function.Surjective f := by
  classical
  let G : Set (X × Branch) := {p | ∀ n, p.1 ∈ T (firstBits p.2 n)}
  have closedG : IsClosed G := by
    have desc : G = ⋂ n : ℕ, ⋃ w : Fin n → Bool,
        T (List.ofFn w) ×ˢ {z : Branch | (fun i : Fin n => z i.val) = w} := by
      ext ⟨x,z⟩
      constructor
      · intro hg
        exact mem_iInter.mpr fun n => mem_iUnion.mpr ⟨_, hg n, rfl⟩
      · intro hp n
        obtain ⟨w, hx, he⟩ := mem_iUnion.mp (mem_iInter.mp hp n)
        change (fun i : Fin n => z i.val) = w at he
        simpa [firstBits, he] using hx
    rw [desc]
    refine isClosed_iInter (fun n => isClosed_iUnion_of_finite fun w => (compact _).isClosed.prod ?_)
    exact isClosed_eq (continuous_pi fun i => continuous_apply i.val) continuous_const
  let K := Prod.fst '' G
  have compactK : IsCompact K := closedG.isCompact.image continuous_fst
  let proj (g : G) : K := ⟨g.val.1, mem_image_of_mem _ g.property⟩
  have projCont : Continuous proj := (continuous_fst.comp continuous_subtype_val).subtype_mk _
  have projBij : Function.Bijective proj := by
    constructor
    · intro a b he
      have hx : a.val.1 = b.val.1 := congrArg Subtype.val he
      apply Subtype.ext
      apply Prod.ext hx
      apply unique_branch T dis a.property
      intro n
      rw [hx]
      exact b.property n
    · rintro ⟨x, g, hg, rfl⟩
      exact ⟨⟨g,hg⟩,rfl⟩
  let _ : CompactSpace G := isCompact_iff_compactSpace.mp closedG.isCompact
  let e : G ≃ K := Equiv.ofBijective proj projBij
  let h : G ≃ₜ K := Continuous.homeoOfEquivCompactToT2 (f := e) projCont
  let f : C(K, Branch) := ⟨fun x => (h.symm x).val.2,
    continuous_snd.comp (continuous_subtype_val.comp h.symm.continuous)⟩
  have onto : Function.Surjective f := by
    intro z
    obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      (fun n => T (firstBits z n))
      (fun n => by rw [prefix_succ]; exact nested _ _)
      (fun _ => nonempty _) (compact _) (fun _ => (compact _).isClosed)
    let g : G := ⟨(x,z), mem_iInter.mp hx⟩
    refine ⟨h g, ?_⟩
    change (h.symm (h g)).val.2 = z
    rw [h.symm_apply_apply]
  have level (n : ℕ) : μ K ≤ (1/2 : ℝ≥0∞)^n := by
    have cov : K ⊆ ⋃ w : Fin n → Bool, T (List.ofFn w) := by
      rintro _ ⟨g, hg, rfl⟩
      exact mem_iUnion.mpr ⟨fun i => g.2 i.val,hg n⟩
    calc
      μ K ≤ μ (⋃ w : Fin n → Bool, T (List.ofFn w)) := measure_mono cov
      _ ≤ ∑ w : Fin n → Bool, μ (T (List.ofFn w)) := measure_iUnion_fintype_le _ _
      _ ≤ ∑ _w : Fin n → Bool, (1/4 : ℝ≥0∞)^n :=
        Finset.sum_le_sum fun w _ => by simpa using budget (List.ofFn w)
      _ = (1/2 : ℝ≥0∞)^n := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_pow]
        congr 1
        apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
        norm_num [ENNReal.toReal_mul, ENNReal.toReal_div]
  have lim := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (1/2 : ℝ≥0∞) < 1 by norm_num)
  exact ⟨K, compactK, le_antisymm (le_of_tendsto_of_tendsto' tendsto_const_nhds lim level)
    zero_le, f, onto⟩

end CantorTree

end

section

open Set

namespace Lowther

/-- Gleason's irreducible restriction lemma, with independent universes for
source and target. A nonempty descending chain of closed surjective sets has
surjective intersection, by applying compactness inside each fiber. -/
theorem exists_minimal_closed_surjective {K Y : Type*}
    [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [T1Space Y]
    {f : K → Y} (hf : Continuous f) (hs : Function.Surjective f) :
    ∃ C : Set K, IsClosed C ∧ CompactSpace C ∧ f '' C = univ ∧
      ∀ D : Set C, D ≠ univ → IsClosed D → C.domRestrict f '' D ≠ univ := by
  let covers : Set (Set K) := {C | IsClosed C ∧ f '' C = univ}
  have htop : (univ : Set K) ∈ covers := ⟨isClosed_univ, image_univ_of_surjective hs⟩
  have bounds (chain : Set (Set K)) (hsub : chain ⊆ covers) (hchain : IsChain (· ⊆ ·) chain)
      (hne : chain.Nonempty) : ∃ B ∈ covers, ∀ D ∈ chain, B ⊆ D := by
    let : Nonempty chain := hne.to_subtype
    refine ⟨⋂₀ chain, ⟨isClosed_sInter (fun D hD => (hsub hD).1), ?_⟩,
      fun D hD => sInter_subset_of_mem hD⟩
    apply eq_univ_of_forall
    intro y
    let fiber (D : chain) : Set K := D.1 ∩ f ⁻¹' {y}
    have hclosed (D : chain) : IsClosed (fiber D) :=
      (hsub D.2).1.inter (isClosed_singleton.preimage hf)
    have hdir : Directed (· ⊇ ·) fiber := by
      intro D E
      have descending : IsChain (· ⊇ ·) chain := hchain.symm
      obtain ⟨H, hH, hHD, hHE⟩ := descending.directedOn D.1 D.2 E.1 E.2
      exact ⟨⟨H, hH⟩, inter_subset_inter_left _ hHD, inter_subset_inter_left _ hHE⟩
    have hne' (D : chain) : (fiber D).Nonempty := by
      have hy : y ∈ f '' D.1 := (hsub D.2).2.symm ▸ mem_univ y
      obtain ⟨x, hx, hxy⟩ := hy
      exact ⟨x, hx, hxy⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
      fiber hdir hne' (fun D => (hclosed D).isCompact) hclosed
    have hxf := mem_iInter.mp hx
    exact ⟨x, mem_sInter.mpr (fun D hD => (hxf ⟨D,hD⟩).1), (hxf (Classical.choice inferInstance)).2⟩

  obtain ⟨C, _, hC⟩ := zorn_superset_nonempty covers bounds univ htop
  obtain ⟨hclosed, honto⟩ := hC.prop
  refine ⟨C, hclosed, isCompact_iff_compactSpace.mp hclosed.isCompact, honto, ?_⟩
  intro D hproper hD himage
  apply hproper
  apply eq_univ_of_image_val_eq
  apply hC.eq_of_subset ?_ image_val_subset
  exact ⟨hD.trans hclosed, by rwa [image_image_val_eq_domRestrict_image]⟩

end Lowther

end

section

open Set Filter Function
open scoped Topology

namespace Lowther

variable {K Y : Type*} [TopologicalSpace K] [CompactSpace K] [TopologicalSpace Y] [T2Space Y]

omit [CompactSpace K] [T2Space Y] in
/-- For an irreducible compact surjection, the fibers contained in a dense open
subset are indexed by a dense open subset of the range. -/
private theorem dense_fibers {f : K → Y} (hf : Continuous f) (hs : Surjective f)
    (irr : ∀ D : Set K, D ≠ univ → IsClosed D → f '' D ≠ univ)
    {G : Set K} (ho : IsOpen G) (hd : Dense G) : Dense (f '' Gᶜ)ᶜ := by
  apply dense_iff_inter_open.mpr
  intro W hW ⟨y, hy⟩
  obtain ⟨x,rfl⟩ := hs y
  have he : ((f ⁻¹' W) ∩ G).Nonempty := hd.inter_open_nonempty _ (hW.preimage hf) ⟨x,hy⟩
  let U := (f ⁻¹' W) ∩ G
  have hoU : IsOpen U := (hW.preimage hf).inter ho
  have hne : Uᶜ ≠ univ := by
    obtain ⟨v,hv⟩ := he
    exact (ne_univ_iff_exists_notMem _).mpr ⟨v,fun h => h hv⟩
  obtain ⟨b,hb⟩ := (ne_univ_iff_exists_notMem _).mp (irr Uᶜ hne hoU.isClosed_compl)
  have contained (a : K) (ha : f a = b) : a ∈ U := by
    by_contra hn
    exact hb ⟨a,hn,ha⟩
  obtain ⟨a,rfl⟩ := hs b
  refine ⟨f a, (contained a rfl).1, ?_⟩
  rintro ⟨a',h',heq⟩
  exact h' (contained a' heq).2

/-- A residual upstairs set contains every fiber over some residual downstairs set. -/
theorem fibers_mem_residual {f : K → Y} (hf : Continuous f) (hs : Surjective f)
    (irr : ∀ D : Set K, D ≠ univ → IsClosed D → f '' D ≠ univ)
    {S : Set K} (hS : S ∈ residual K) : (f '' Sᶜ)ᶜ ∈ residual Y := by
  obtain ⟨G, hopen, hdense, hcount, hsub⟩ := mem_residual_iff.mp hS
  have hV : (⋂ U ∈ G, (f '' Uᶜ)ᶜ) ∈ residual Y := by
    apply (countable_bInter_mem hcount).mpr
    intro U hu
    have hclosed := ((hopen U hu).isClosed_compl.isCompact.image hf).isClosed
    exact residual_of_dense_open hclosed.isOpen_compl (dense_fibers hf hs irr (hopen U hu) (hdense U hu))
  refine mem_of_superset hV ?_
  intro y hy
  rintro ⟨x,hx,hxy⟩
  apply hx <| hsub <| mem_sInter.mpr ?_
  intro U hu
  by_contra hxu
  exact (mem_iInter₂.mp hy U hu) ⟨x,hxu,hxy⟩

/-- Baire measurability of saturated sets descends along irreducible closed surjections. -/
theorem baireMeasurable_of_irreducible {f : K → Y} (hf : Continuous f) (hs : Surjective f)
    (irr : ∀ D : Set K, D ≠ univ → IsClosed D → f '' D ≠ univ)
    (A : Set Y) (hA : BaireMeasurableSet (f ⁻¹' A)) : BaireMeasurableSet A := by
  obtain ⟨U,hu,h⟩ := hA.residualEq_isOpen
  let E : Set K := {x | x ∈ f ⁻¹' A ↔ x ∈ U}
  have hE : E ∈ residual K := h.mem_iff
  refine BaireMeasurableSet.iff_residualEq_isOpen.mpr
    ⟨(f '' Uᶜ)ᶜ, (hu.isClosed_compl.isCompact.image hf).isClosed.isOpen_compl, ?_⟩
  apply Filter.eventuallyEq_set.mpr
  filter_upwards [fibers_mem_residual hf hs irr hE] with y hy
  have hall (x : K) (hx : f x = y) : y ∈ A ↔ x ∈ U := by
    have hxE : x ∈ E := by
      by_contra hn
      exact hy ⟨x,hn,hx⟩
    change f x ∈ A ↔ x ∈ U at hxE
    rwa [hx] at hxE
  constructor
  · rintro h ⟨x,hx,hxy⟩
    exact hx ((hall x hxy).mp h)
  · intro h
    obtain ⟨x,rfl⟩ := hs y
    apply (hall x rfl).mpr
    by_contra hn
    exact h ⟨x,hn,rfl⟩

end Lowther

end

section

open Set Function
namespace Lowther

/-- A saturated Borel subset of a compact space descends to a set with the
Baire property under every continuous surjection onto a Hausdorff space. -/
theorem baireMeasurable_of_borel_preimage {K Y : Type*} [TopologicalSpace K] [CompactSpace K]
    [TopologicalSpace Y] [T2Space Y] (f : K → Y) (hf : Continuous f)
    (hs : Surjective f) (A : Set Y) (hA : @MeasurableSet K (borel K) (f ⁻¹' A)) :
    BaireMeasurableSet A := by
  obtain ⟨C, _, hc, him, hmin⟩ := exists_minimal_closed_surjective hf hs
  let : CompactSpace C := hc
  have hsur : Surjective (C.domRestrict f) := by
    intro y
    have hy : y ∈ f '' C := him.symm ▸ Set.mem_univ _
    obtain ⟨x,hx,rfl⟩ := hy
    exact ⟨⟨x,hx⟩,rfl⟩
  apply baireMeasurable_of_irreducible (hf.comp continuous_subtype_val) hsur hmin
  let : MeasurableSpace K := borel K
  let : BorelSpace K := ⟨rfl⟩
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  have hsub : Measurable (Subtype.val : C → K) := continuous_subtype_val.measurable
  exact (hsub hA).baireMeasurableSet

end Lowther

end

noncomputable section
namespace Split87983
open Set Filter
open scoped Topology

/-- Flip the tail starting at `n`, leaving the initial segment fixed. -/
private def switch (n : ℕ) (x : ℕ → Bool) (i : ℕ) : Bool :=
  if n ≤ i then !(x i) else x i

private theorem switch_continuous (n : ℕ) : Continuous (switch n) := by
  apply continuous_pi
  intro i
  by_cases hn : n ≤ i
  · simpa [switch, hn, Function.comp_def] using
      ((continuous_of_discreteTopology : Continuous Bool.not).comp (continuous_apply i))
  · simpa [switch, hn] using (continuous_apply i : Continuous (fun x : ℕ → Bool => x i))

private def switchHomeomorph (n : ℕ) : (ℕ → Bool) ≃ₜ (ℕ → Bool) where
  toFun := switch n
  invFun := switch n
  left_inv x := by funext i; by_cases h : n ≤ i <;> simp [switch,h]
  right_inv x := by funext i; by_cases h : n ≤ i <;> simp [switch,h]
  continuous_toFun := switch_continuous n
  continuous_invFun := switch_continuous n

private theorem switch_tendsto (x : ℕ → Bool) :
    Tendsto (fun n => switch n x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop i] with n hn
  simp [switch, Nat.not_le_of_lt hn]

/-- The set coded by a free ultrafilter on the coordinates has no Baire property. -/
theorem exists_not_baireMeasurableSet :
    ∃ A : Set (ℕ → Bool), ¬ BaireMeasurableSet A := by
  let A : Set (ℕ → Bool) := {x | {i | x i = true} ∈ hyperfilter ℕ}
  have flip (n : ℕ) (x : ℕ → Bool) : switch n x ∈ A ↔ x ∉ A := by
    change ({i | switch n x i = true} ∈ hyperfilter ℕ) ↔
      ¬ {i | x i = true} ∈ hyperfilter ℕ
    rw [← Ultrafilter.compl_mem_iff_notMem]
    apply Filter.eventually_congr
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_ge_atTop n)] with i hi
    simp [switch,hi]
  refine ⟨A, fun ha => ?_⟩
  obtain ⟨U, ho, hu⟩ := ha.residualEq_isOpen
  have regular (n : ℕ) : ∀ᶠ x in residual (ℕ → Bool),
      (x ∈ A ↔ x ∈ U) ∧ (switch n x ∈ A ↔ switch n x ∈ U) :=
    hu.mem_iff.and ((tendsto_residual_of_isOpenMap (switch_continuous n)
      (switchHomeomorph n).isOpenMap) hu.mem_iff)
  rcases U.eq_empty_or_nonempty with he | ⟨x,hx⟩
  · obtain ⟨x,hx,hx'⟩ := (dense_of_mem_residual (regular 0)).nonempty
    simpa [he,flip] using (hx'.mp ((flip 0 x).mpr (fun h => by simpa [he] using hx.mp h)))
  · have hnhood : ∀ᶠ n in atTop, switch n x ∈ U := switch_tendsto x (ho.mem_nhds hx)
    obtain ⟨n,hn⟩ := hnhood.exists
    let D : Set (ℕ → Bool) := U ∩ switch n ⁻¹' U
    have hd : IsOpen D := ho.inter (ho.preimage (switch_continuous n))
    have hs := (dense_of_mem_residual (regular n)).inter_open_nonempty D hd ⟨x,hx,hn⟩
    obtain ⟨y,hy,hy'⟩ := hs
    exact ((flip n y).mp (hy'.2.mpr hy.2)) (hy'.1.mpr hy.1)

end Split87983

end

section

open Set MeasureTheory
namespace Lowther

/-- Completeness of a Borel measure makes every subset of a null subspace Borel. -/
theorem borel_of_null_subspace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [BorelSpace X] {μ : Measure X} (hμ : μ.IsComplete)
    {K : Set X} (hK : μ K = 0) (s : Set K) : @MeasurableSet K (borel K) s := by
  have hsubset : Subtype.val '' s ⊆ K := by rintro _ ⟨x, _, rfl⟩; exact x.property
  have h : MeasurableSet (Subtype.val '' s : Set X) :=
    hμ.out _ (measure_mono_null hsubset hK)
  have hr : MeasurableSet (Subtype.val ⁻¹' (Subtype.val '' s) : Set K) :=
    measurable_subtype_coe h
  rw [Set.preimage_image_eq _ Subtype.val_injective] at hr
  rwa [← BorelSpace.measurable_eq (α := K)]

/-- A compact null set which maps onto Cantor space would give the Baire property
to every set there if the original Borel measure were complete. -/
theorem not_complete_of_null_surjection
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X] {μ : Measure X}
    (hK : ∃ K : Set X, IsCompact K ∧ μ K = 0 ∧
      ∃ f : C(K, ℕ → Bool), Function.Surjective f)
    (reflects : ∀ (K : Set X) [CompactSpace K] (f : C(K, ℕ → Bool)),
      Function.Surjective f → ∀ A : Set (ℕ → Bool),
      @MeasurableSet K (borel K) (f ⁻¹' A) → BaireMeasurableSet A)
    (bad : ∃ A : Set (ℕ → Bool), ¬ BaireMeasurableSet A) : ¬ μ.IsComplete := by
  intro complete
  obtain ⟨K,hc,hn,f,hs⟩ := hK
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hc
  obtain ⟨A,hA⟩ := bad
  exact hA (reflects K f hs A (borel_of_null_subspace complete hn _))

end Lowther

end

section

open MeasureTheory OMA.S_mo_87983
/-- A nonzero atomless regular Borel measure on a compact Hausdorff space is incomplete. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_87983.main) := by
  rintro ⟨X, top, compactX, hausdorff, measurableX, borelX, μ, finiteμ, hμ, ha, _, innerμ, hc⟩
  obtain ⟨T, hT, hn, hm, hd, hbudget⟩ := SmallCompact.exists_compact_tree μ
    (SmallCompact.exists_compact_pos μ hμ) (SmallCompact.exists_split_compact μ ha)
  exact Lowther.not_complete_of_null_surjection
    (CantorTree.compact_null_surjection μ T hT hn hm hd hbudget)
    (fun K _ f hs A h => Lowther.baireMeasurable_of_borel_preimage f f.continuous hs A h)
    Split87983.exists_not_baireMeasurableSet hc

end
