import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1
import Mathlib

-- Step Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1.H1: hypothesis H1 of reduction
-- Erdos827.erdos_827.variants.n_five_le.R1.H3.R3.H1.R1.H2.R1
-- Credit: @mht77
--
-- REUSE. The radius colouring (Erdos827RefinedGeo.radius_coloring, after @ivillar and @Genbox)
-- and OMA.DenseMany.exchange / shadow_budget (after Marcus Buffett and @lettucrisp) come from
-- the imported reduction n_five_le.R1.H3.R3. link_budget_sum is the link budget of that
-- reduction with the class size in place of a uniform cap.

/-! # Erdős 827: the weighted link count

Let `D` be the four-sets with two faces of equal colour and `E` the five-sets that contain none
of them. If no five-set is rainbow, every member of `D ∪ E` is the union of two equal-coloured
triangles meeting in two points (for `D`) or one point (for `E`). Counting these pairs at the
vertices of the intersection gives `2 (2 |D| + |E|) ≤ E1`, where `E1` is the number of ordered
pairs of distinct equal-coloured triangles with a common vertex. The shadow bound
`|E| ≥ 435897 - 25 |D| - 46620` then gives `778554 ≤ 46 |D| + E1`. -/

namespace OMA.WeightedLink827
open Finset OMA.DenseMany
open scoped Classical
variable {α : Type*} [DecidableEq α]

lemma link_budget_sum (S : Finset (Finset α)) (c : Finset α → ℝ) (F : Finset (Finset α))
    (p q : Finset α → Finset α)
    (pair : ∀ Y∈F, p Y∈S ∧ q Y∈S ∧ p Y ≠ q Y ∧ c (p Y)=c (q Y) ∧ p Y ∪ q Y=Y) :
    2*F.card ≤ ∑ T ∈ S, ((S.filter fun U => c U = c T).card - 1) := by
  classical
  let R (Y T : Finset α) := T=p Y ∨ T=q Y
  have low (Y) (h : Y∈F) : 2 ≤ (S.filter (R Y)).card := by
    obtain ⟨hp,hq,ne,_,_⟩ := pair Y h
    have eq : S.filter (R Y)={p Y,q Y} := by ext T; simp [R]; aesop
    simp [eq,ne]
  have high (T) (hT : T ∈ S) : (F.filter (fun Y => R Y T)).card ≤
      (S.filter fun U => c U = c T).card - 1 := by
    let other (Y : Finset α) := if T=p Y then q Y else p Y
    have info {Y} (h : Y ∈ F.filter (fun Y => R Y T)) :
        other Y ∈ S ∧ other Y ≠ T ∧ c (other Y) = c T ∧ T ∪ other Y=Y := by
      obtain ⟨hY,rel⟩ := mem_filter.mp h
      obtain ⟨hp,hq,ne,col,un⟩ := pair Y hY
      rcases rel with e|e
      · simp only [other,e,ite_true]
        exact ⟨hq,ne.symm,col.symm,un⟩
      · simp only [other,e,if_neg ne.symm]
        exact ⟨hp,ne,col,(union_comm _ _).trans un⟩
    have cmp : (F.filter (fun Y => R Y T)).card ≤ ((S.filter fun U => c U=c T).erase T).card := by
      apply card_le_card_of_injOn other
      · intro Y h
        obtain ⟨hs,hn,hc,_⟩ := info h
        exact mem_erase.mpr ⟨hn,mem_filter.mpr ⟨hs,hc⟩⟩
      · intro Y hY Z hZ eq
        rw [←(info hY).2.2.2,←(info hZ).2.2.2,eq]
    have del := card_erase_add_one (mem_filter.mpr ⟨hT,rfl⟩ : T∈S.filter fun U => c U=c T)
    omega
  calc 2*F.card = ∑ _Y ∈ F, 2 := by simp [mul_comm]
    _ ≤ ∑ Y ∈ F, (S.filter (R Y)).card := sum_le_sum low
    _ = ∑ T ∈ S, (F.filter fun Y => R Y T).card := exchange F S R
    _ ≤ _ := sum_le_sum high


theorem rainbow_five_weighted (X : Finset α) (c : Finset α → ℝ) (hX : X.card=37)
    (energy : 46 * ((X.powersetCard 4).filter
        fun Y => ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))).card
      + ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·),
          ((((X.powersetCard 3).filter ({a} ⊆ ·)).filter fun U => c U = c T).card - 1)
      < 778554) :
    ∃ Y⊆X, Y.card=5 ∧ Set.InjOn c (Y.powersetCard 3 : Set (Finset α)) := by
  classical
  by_contra! no
  let bad (Y : Finset α) := ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset α))
  let D := (X.powersetCard 4).filter bad
  let E := (X.powersetCard 5).filter fun Y => ¬ ∃ d∈D,d⊆Y
  let F := D∪E
  have fd : D ⊆ F := subset_union_left
  have fe : E ⊆ F := subset_union_right
  have dX : D ⊆ X.powersetCard 4 := filter_subset _ _
  have eX : E ⊆ X.powersetCard 5 := filter_subset _ _
  have points {Y : Finset α} (hY : Y ∈ F) : Y⊆X := by
    rcases mem_union.mp hY with h|h
    · exact (mem_powersetCard.mp (dX h)).1
    · exact (mem_powersetCard.mp (eX h)).1
  have de : Disjoint D E := disjoint_left.mpr fun Y hd he => by
    have four := (mem_powersetCard.mp (dX hd)).2
    have five := (mem_powersetCard.mp (eX he)).2
    omega
  have pick (Y : Finset α) (hY : Y∈F) :
      ∃ p q : Finset α, p ∈ X.powersetCard 3 ∧ q ∈ X.powersetCard 3 ∧
        p≠q ∧ c p=c q ∧ p∪q=Y := by
    have hb : bad Y := by
      rcases mem_union.mp hY with h|h
      · exact (mem_filter.mp h).2
      · exact no Y (points hY) (mem_powersetCard.mp (eX h)).2
    change ¬ Set.InjOn _ _ at hb
    simp only [Set.InjOn,not_forall] at hb
    push Not at hb
    obtain ⟨p,hp,q,hq,col,ne⟩ := hb
    obtain ⟨py,sp⟩ := mem_powersetCard.mp hp
    obtain ⟨qy,sq⟩ := mem_powersetCard.mp hq
    have un : p∪q ⊆ Y := union_subset py qy
    have more : 3 < (p∪q).card := by
      by_contra! le
      have ep := eq_of_subset_of_card_le (subset_union_left (s₂ := q)) (show (p∪q).card ≤ p.card by omega)
      have eq := eq_of_subset_of_card_le (subset_union_right (s₁ := p)) (show (p∪q).card ≤ q.card by omega)
      exact ne (ep.trans eq.symm)
    refine ⟨p,q,mem_powersetCard.mpr ⟨py.trans (points hY),sp⟩,
      mem_powersetCard.mpr ⟨qy.trans (points hY),sq⟩,ne,col,?_⟩
    apply eq_of_subset_of_card_le un
    rcases mem_union.mp hY with hd|he
    · rw [(mem_powersetCard.mp (dX hd)).2]; omega
    · have sz := (mem_powersetCard.mp (eX he)).2
      by_contra! lt
      have su : (p∪q).card=4 := by omega
      apply (mem_filter.mp he).2
      refine ⟨p∪q,mem_filter.mpr ⟨mem_powersetCard.mpr ⟨un.trans (points hY),su⟩,?_⟩,un⟩
      intro injective
      exact ne (injective (mem_powersetCard.mpr ⟨subset_union_left,sp⟩)
        (mem_powersetCard.mpr ⟨subset_union_right,sq⟩) col)
  choose! p q pair using pick
  let I (Y : Finset α) := p Y ∩ q Y
  have iX (Y) (hy : Y∈F) : I Y ⊆ X :=
    inter_subset_left.trans (mem_powersetCard.mp (pair Y hy).1).1
  have ic (Y) (hy : Y∈F) : Y.card+(I Y).card=6 := by
    obtain ⟨hp,hq,_,_,un⟩ := pair Y hy
    simpa only [I,un,(mem_powersetCard.mp hp).2,(mem_powersetCard.mp hq).2] using card_union_add_card_inter (p Y) (q Y)
  let S (B : Finset α) := (X.powersetCard 3).filter (B⊆·)
  let L (B : Finset α) := F.filter fun Y => B⊆I Y
  have degree (a : α) (_ : a∈X) : 2*((L {a}).card) ≤
      ∑ T ∈ S {a}, (((S {a}).filter fun U => c U = c T).card - 1) := by
    apply link_budget_sum (S {a}) c (L {a}) p q
    intro Y hy
    obtain ⟨yf,bi⟩ := mem_filter.mp hy
    obtain ⟨hp,hq,ne,col,un⟩ := pair Y yf
    exact ⟨mem_filter.mpr ⟨hp,bi.trans inter_subset_left⟩,mem_filter.mpr ⟨hq,bi.trans inter_subset_right⟩,ne,col,un⟩
  have countV : (∑ a ∈ X, (L {a}).card)=2*D.card+E.card := by
    change (∑ a ∈ X, (F.filter (fun Y => {a}⊆I Y)).card)=_
    rw [exchange X F (fun a Y => {a}⊆I Y)]
    have each (Y) (hy : Y∈F) : (X.filter fun a => {a}⊆I Y).card = (I Y).card := by
      congr 1; ext a
      simp only [mem_filter,singleton_subset_iff]
      exact ⟨And.right,fun ha => ⟨iX Y hy ha,ha⟩⟩
    rw [sum_congr rfl each]
    change (∑ Y ∈ D∪E, (I Y).card)=_
    rw [sum_union de]
    have dcount (Y) (hy : Y∈D) : (I Y).card=2 := by
      have := ic Y (fd hy); have := (mem_powersetCard.mp (dX hy)).2; omega
    have ecount (Y) (hy : Y∈E) : (I Y).card=1 := by
      have := ic Y (fe hy); have := (mem_powersetCard.mp (eX hy)).2; omega
    rw [sum_congr rfl dcount,sum_congr rfl ecount]
    simp [mul_comm]
  have many := sum_le_sum degree
  rw [←mul_sum,countV] at many
  change 46 * D.card + ∑ a ∈ X, ∑ T ∈ S {a}, (((S {a}).filter fun U => c U = c T).card - 1)
    < 778554 at energy
  have shadow := shadow_budget X D hX dX
  have parts := card_filter_add_card_filter_not (s := X.powersetCard 5) (fun Y => ∃ d∈D,d⊆Y)
  change _ + E.card = _ at parts
  rw [card_powersetCard,hX] at parts
  rw [show Nat.choose 37 5 = 435897 by decide] at parts
  omega

end OMA.WeightedLink827

open Finset EuclideanGeometry Erdos827 in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R1_H3_R3_H1_R1_H2_R1.H1 := by
  intro X size gp
  obtain ⟨c, track, -⟩ := Erdos827RefinedGeo.radius_coloring X gp
  have same : ∀ T ∈ X.powersetCard 3, ∀ U ∈ X.powersetCard 3,
      ((∃ s, OnCircleOfRadius T s ∧ OnCircleOfRadius U s) ↔ c U = c T) := by
    intro T hT U hU
    obtain ⟨tx, t3⟩ := mem_powersetCard.mp hT
    obtain ⟨ux, u3⟩ := mem_powersetCard.mp hU
    constructor
    · rintro ⟨s, hs, hs'⟩
      exact ((track U ux u3 s).mpr hs').trans ((track T tx t3 s).mpr hs).symm
    · intro e
      exact ⟨c T, (track T tx t3 (c T)).mp rfl, (track U ux u3 (c T)).mp e⟩
  have rainbow_iff : ∀ Q ⊆ X, (HasDistinctCircumradii Q ↔
      Set.InjOn c (Q.powersetCard 3 : Set (Finset ℝ²))) := by
    intro Q qx
    constructor
    · intro hd T hT U hU e
      obtain ⟨tq, t3⟩ := mem_powersetCard.mp (mem_coe.mp hT)
      obtain ⟨uq, u3⟩ := mem_powersetCard.mp (mem_coe.mp hU)
      by_contra ne
      exact hd T tq U uq t3 u3 ne (c T) ((track T (tq.trans qx) t3 (c T)).mp rfl)
        ((track U (uq.trans qx) u3 (c T)).mp e.symm)
    · intro inj T tq U uq t3 u3 ne s hr hs
      apply ne
      exact inj (mem_powersetCard.mpr ⟨tq, t3⟩) (mem_powersetCard.mpr ⟨uq, u3⟩)
        (((track T (tq.trans qx) t3 s).mpr hr).trans ((track U (uq.trans qx) u3 s).mpr hs).symm)
  have dd : ((X.powersetCard 4).filter (fun Q => ¬ HasDistinctCircumradii Q)) =
      (X.powersetCard 4).filter
        (fun Y => ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))) := by
    apply filter_congr
    intro Q hQ
    rw [not_iff_not]
    exact rainbow_iff Q (mem_powersetCard.mp hQ).1
  have e1 : (∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter (a ∈ ·),
      (((X.powersetCard 3).filter (fun U => a ∈ U ∧
        ∃ r, OnCircleOfRadius T r ∧ OnCircleOfRadius U r)).card - 1)) =
      ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·),
        ((((X.powersetCard 3).filter ({a} ⊆ ·)).filter fun U => c U = c T).card - 1) := by
    apply sum_congr rfl
    intro b _
    have conv : (X.powersetCard 3).filter (b ∈ ·) = (X.powersetCard 3).filter ({b} ⊆ ·) :=
      filter_congr (fun T _ => singleton_subset_iff.symm)
    rw [← conv]
    apply sum_congr rfl
    intro T hT
    obtain ⟨hT3, -⟩ := mem_filter.mp hT
    congr 2
    ext U
    simp only [mem_filter]
    constructor
    · rintro ⟨hU, bU, h⟩
      exact ⟨⟨hU, bU⟩, (same T hT3 U hU).mp h⟩
    · rintro ⟨⟨hU, bU⟩, h⟩
      exact ⟨hU, bU, (same T hT3 U hU).mpr h⟩
  by_cases energy : 46 * ((X.powersetCard 4).filter
        fun Y => ¬ Set.InjOn c (Y.powersetCard 3 : Set (Finset ℝ²))).card
      + ∑ a ∈ X, ∑ T ∈ (X.powersetCard 3).filter ({a} ⊆ ·),
          ((((X.powersetCard 3).filter ({a} ⊆ ·)).filter fun U => c U = c T).card - 1)
      < 778554
  · left
    obtain ⟨Y, yx, sy, inj⟩ := OMA.WeightedLink827.rainbow_five_weighted X c size energy
    exact ⟨Y, yx, sy, (rainbow_iff Y yx).mpr inj⟩
  · right
    rw [dd, e1]
    omega
