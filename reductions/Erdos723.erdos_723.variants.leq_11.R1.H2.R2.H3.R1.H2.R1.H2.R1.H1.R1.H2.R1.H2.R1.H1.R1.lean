import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.Colex

/-!
The exterior point on heavy lines 4 and 5 gives a matching of eight coordinates.
The pinned point on lines 0 and 1 excludes matchings that reuse two of its rows.
The remaining matchings are grouped after a coordinate involution preserving the pins.
-/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H1
-- Credit: @denstu473

open Finset
open scoped Classical
open OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1 (saturated_col)

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1

private abbrev Pt := Fin 111
private abbrev Coord := Fin 16
private abbrev Heavy := Fin 8
private abbrev Med := Fin 72
private abbrev Line := Heavy ⊕ Med
private abbrev Foot := Finset Coord
private abbrev Block := Finset Foot

private def labels : List (Heavy × Heavy) :=
  [(0,4),(0,5),(0,6),(0,7),(1,2),(1,3),(1,4),(1,5),(2,3),(2,5),(2,6),
   (3,4),(3,7),(4,6),(5,7),(6,7)]

private def atCoord (i : Coord) : Finset Heavy := {labels[i.val]!.1, labels[i.val]!.2}
private def star (a : Heavy) : Foot := univ.filter fun i => a ∈ atCoord i
private def edge (e : Coord × Coord) : Foot := {e.1, e.2}
private def good (e : Coord × Coord) : Prop :=
  e.1 < e.2 ∧ Disjoint (atCoord e.1) (atCoord e.2)

private instance (e : Coord × Coord) : Decidable (good e) := by
  unfold good
  infer_instance

private def rows : Block :=
  (univ.image star) ∪ ((univ.filter good).image edge)

private def shape (hs : Finset Heavy) (ms : Finset (Coord × Coord)) : Block :=
  hs.image star ∪ ms.image edge

private def Cover (P : Finset Pt) (K : Pt → Block) : Prop :=
  P.card = 95 ∧
  (∀ p ∈ P, K p ⊆ rows ∧ ∀ i : Coord, ∃ v ∈ K p, i ∈ v) ∧
  ∀ v w : Foot, v ≠ w →
    (v ∈ rows → w ∈ rows → Disjoint v w → ∃! p, p ∈ P ∧ v ∈ K p ∧ w ∈ K p) ∧
    (∀ p ∈ P, v ∈ K p → w ∈ K p → Disjoint v w)

private def Has (P : Finset Pt) (K : Pt → Block) (b : Block) : Prop :=
  ∃ p ∈ P, K p = b

private def triple1 : Block := shape {2,4,7} {(1,5),(2,7)}
private def triple2 : Block := shape {3,5,6} {(0,4),(3,6)}
private def qShape (ms : Finset (Coord × Coord)) : Block := shape {0,1} ms

private def heavyAt (M : Line → Pt → Bool) (p : Pt) : Finset Heavy :=
  univ.filter fun a => M (.inl a) p = true
private def medAt (M : Line → Pt → Bool) (p : Pt) : Finset Med :=
  univ.filter fun b => M (.inr b) p = true

private theorem star_size (a : Heavy) : (star a).card = 4 := by
  have check : ∀ a : Heavy, (star a).card = 4 := by decide
  exact check a

private theorem distinct_stars : Function.Injective star := by
  intro a b h
  have check : ∀ a b : Heavy, star a = star b → a = b := by decide
  exact check a b h

private theorem distinct_edges {e f : Coord × Coord} (he : e.1 < e.2) (hf : f.1 < f.2)
    (h : edge e = edge f) : e = f := by
  have ha : e.1 ∈ edge f := h ▸ (by simp [edge])
  have hb : e.2 ∈ edge f := h ▸ (by simp [edge])
  simp only [edge, mem_insert, mem_singleton] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact False.elim (ne_of_lt he (ha.trans hb.symm))
  · exact Prod.ext ha hb
  · exact False.elim (lt_asymm he (ha.symm ▸ hb.symm ▸ hf))
  · exact False.elim (ne_of_lt he (ha.trans hb.symm))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem extract (M : Line → Pt → Bool) (S : Finset Pt) (c : Coord ≃ ↥S)
    (r : Med → Coord × Coord)
    (hS : S.card = 16)
    (hrows : ∀ l, (univ.filter fun p => M l p = true).card = 11)
    (hinside : ∀ p ∈ S, (heavyAt M p).card = 2 ∧ (medAt M p).card = 9)
    (hLL : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (hPP : ∀ p q, p ≠ q → ∀ l m, M l p = true → M l q = true →
      M m p = true → M m q = true → l = m)
    (hrinj : Function.Injective r) (hrlt : ∀ b, (r b).1 < (r b).2)
    (hc : ∀ i, heavyAt M (c i).val = atCoord i)
    (hr : ∀ b i, M (.inr b) (c i).val = true ↔ i = (r b).1 ∨ i = (r b).2) :
    let P := univ \ S
    let K := fun p => shape (heavyAt M p) ((medAt M p).image r)
    Cover P K := by
  dsimp only
  let foot : Line → Foot := fun l => univ.filter fun i => M l (c i).val = true
  have foot_spec (l : Line) (i : Coord) : i ∈ foot l ↔ M l (c i).val = true := by
    simp [foot]
  have heavy_foot (a : Heavy) : foot (.inl a) = star a := by
    ext i
    have hh : a ∈ atCoord i ↔ M (.inl a) (c i).val = true := by
      rw [← hc i]
      simp [heavyAt]
    simpa [star, foot_spec] using hh.symm
  have med_foot (b : Med) : foot (.inr b) = edge (r b) := by
    ext i
    simpa [edge, foot_spec] using hr b i
  have hv (l : Line) : foot l ∈ rows := by
    cases l with
    | inl a =>
        rw [heavy_foot]
        exact mem_union_left _ (mem_image_of_mem star (mem_univ a))
    | inr b =>
        rw [med_foot]
        refine mem_union_right _ (mem_image_of_mem edge (mem_filter.mpr ⟨mem_univ _, hrlt b, ?_⟩))
        rw [disjoint_left]
        intro a ha hb
        have hne : (c (r b).1).val ≠ (c (r b).2).val :=
          fun eq => (ne_of_lt (hrlt b)) (c.injective (Subtype.ext eq))
        rw [← hc] at ha hb
        have heq := (hPP _ _ hne (.inl a) (.inr b)
          (mem_filter.mp ha).2 (mem_filter.mp hb).2 ((hr b _).mpr (Or.inl rfl))
          ((hr b _).mpr (Or.inr rfl)))
        cases heq
  let f : Line → ↥rows := fun l => ⟨foot l, hv l⟩
  have hf : Function.Injective f := by
    intro l m h
    have heq : foot l = foot m := congrArg Subtype.val h
    cases l with
    | inl a =>
      cases m with
      | inl b =>
        rw [heavy_foot, heavy_foot] at heq
        exact congrArg Sum.inl (distinct_stars heq)
      | inr b =>
        rw [heavy_foot, med_foot] at heq
        have hh := congrArg Finset.card heq
        rw [star_size] at hh
        change 4 = ({(r b).1, (r b).2} : Foot).card at hh
        rw [card_pair (ne_of_lt (hrlt b))] at hh
        omega
    | inr a =>
      cases m with
      | inl b =>
        rw [med_foot, heavy_foot] at heq
        have hh := congrArg Finset.card heq
        rw [star_size] at hh
        change ({(r a).1, (r a).2} : Foot).card = 4 at hh
        rw [card_pair (ne_of_lt (hrlt a))] at hh
        omega
      | inr b =>
        rw [med_foot, med_foot] at heq
        exact congrArg Sum.inr (hrinj (distinct_edges (hrlt a) (hrlt b) heq))
  have hs : Function.Surjective f :=
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by rw [Fintype.card_coe]; decide⟩).2
  have mem_foot (p : Pt) (v : Foot) :
      v ∈ shape (heavyAt M p) ((medAt M p).image r) ↔
      ∃ l : Line, M l p = true ∧ foot l = v := by
    unfold shape
    simp only [mem_union, mem_image, heavyAt, medAt, mem_filter, mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨e, ⟨b, hb, rfl⟩, rfl⟩)
      · exact ⟨.inl a, ha, heavy_foot a⟩
      · exact ⟨.inr b, hb, med_foot b⟩
    · rintro ⟨a | b, h, rfl⟩
      · exact Or.inl ⟨a, h, (heavy_foot a).symm⟩
      · exact Or.inr ⟨r b, ⟨b, h, rfl⟩, (med_foot b).symm⟩
  have local_mem (l : Line) (p : Pt) :
      foot l ∈ shape (heavyAt M p) ((medAt M p).image r) ↔ M l p = true := by
    constructor
    · intro h
      obtain ⟨m, hm, eq⟩ := (mem_foot p _).mp h
      exact hf (Subtype.ext eq) ▸ hm
    · exact fun h => (mem_foot p _).mpr ⟨l, h, rfl⟩
  have deg (i : Coord) : (univ.filter fun l : Line => M l (c i).val = true).card = 11 := by
    have h := hinside (c i).val (c i).property
    have eq : (univ.filter fun l : Line => M l (c i).val = true) =
        (heavyAt M (c i).val).disjSum (medAt M (c i).val) := by
      ext l
      cases l <;> simp [heavyAt, medAt]
    rw [eq, card_disjSum, h.1, h.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ S), hS, card_univ, Fintype.card_fin]
  · intro p hp
    refine ⟨?_, ?_⟩
    · intro v h
      obtain ⟨l, _, rfl⟩ := (mem_foot p v).mp h
      exact hv l
    · intro i
      have hne : (c i).val ≠ p := fun eq => (mem_sdiff.mp hp).2 (eq ▸ (c i).property)
      obtain ⟨l, ⟨hl, hm⟩, _⟩ := saturated_col M hrows hPP (c i).val (deg i) p hne
      exact ⟨foot l, (local_mem l p).mpr hm, (foot_spec l i).mpr hl⟩
  · intro v w hne
    constructor
    · intro hv' hw' hdis
      obtain ⟨l, hl⟩ := hs ⟨v, hv'⟩
      obtain ⟨m, hm⟩ := hs ⟨w, hw'⟩
      have hl' : foot l = v := congrArg Subtype.val hl
      have hm' : foot m = w := congrArg Subtype.val hm
      subst v
      subst w
      obtain ⟨p, ⟨hp, hmp⟩, uniq⟩ := hLL l m (fun e => hne (congrArg foot e))
      have hout : p ∉ S := by
        intro hin
        let i := c.symm ⟨p, hin⟩
        have hi : (c i).val = p := congrArg Subtype.val (c.apply_symm_apply ⟨p, hin⟩)
        exact disjoint_left.mp hdis ((foot_spec l i).mpr (hi.symm ▸ hp))
          ((foot_spec m i).mpr (hi.symm ▸ hmp))
      refine ⟨p, ⟨mem_sdiff.mpr ⟨mem_univ _, hout⟩, (local_mem l p).mpr hp,
        (local_mem m p).mpr hmp⟩, ?_⟩
      intro q hq
      exact uniq q ⟨(local_mem l q).mp hq.2.1, (local_mem m q).mp hq.2.2⟩
    · intro p hp h1 h2
      obtain ⟨l, hl, rfl⟩ := (mem_foot p v).mp h1
      obtain ⟨m, hm, rfl⟩ := (mem_foot p w).mp h2
      rw [disjoint_left]
      intro i hil him
      have hne' : p ≠ (c i).val := fun e => (mem_sdiff.mp hp).2 (e.symm ▸ (c i).property)
      exact hne (congrArg foot (hPP _ _ hne' l m hl ((foot_spec l i).mp hil)
        hm ((foot_spec m i).mp him)))

private def pool : Block :=
  {{2,4},{2,5},{2,8},{2,12},{3,4},{3,5},{3,8},{3,10},
   {4,12},{4,15},{5,10},{5,15},{8,15},{10,12}}

private def remaining : Foot := {2,3,4,5,8,10,12,15}

private def Match45 (b : Block) : Prop :=
  (∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w) ∧ b.biUnion id = remaining

private theorem pool_size (v : Foot) (hv : v ∈ pool) : v.card = 2 := by
  have hh : ∀ w ∈ pool, w.card = 2 := by
    let : Decidable (∀ w ∈ pool, w.card = 2) := Finset.decidableDforallFinset
    decide
  exact hh v hv

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
private theorem matching45 {P : Finset Pt} {K : Pt → Block} (h : Cover P K) :
    ∃ b ∈ pool.powersetCard 4, Match45 b ∧ Has P K ({star 4, star 5} ∪ b) := by
  have hn : star 4 ≠ star 5 := by decide
  obtain ⟨p, ⟨hp, h4, h5⟩, _⟩ := (h.2.2 _ _ hn).1
    (by decide) (by decide) (by decide)
  have row_case : ∀ v ∈ K p, v = star 4 ∨ v = star 5 ∨ v ∈ pool := by
    intro v hv
    by_cases h4' : v = star 4
    · exact Or.inl h4'
    by_cases h5' : v = star 5
    · exact Or.inr (Or.inl h5')
    have d4 := (h.2.2 _ _ h4').2 p hp hv h4
    have d5 := (h.2.2 _ _ h5').2 p hp hv h5
    have hs : ∀ a : Heavy, Disjoint (star a) (star 4) → Disjoint (star a) (star 5) →
        False := by decide
    have hm : ∀ e : Coord × Coord, good e → Disjoint (edge e) (star 4) →
        Disjoint (edge e) (star 5) → edge e ∈ pool := by decide
    rcases mem_union.mp ((h.2.1 p hp).1 hv) with hrow | hrow
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hrow
      exact (hs a d4 d5).elim
    · obtain ⟨e, he, rfl⟩ := mem_image.mp hrow
      exact Or.inr (Or.inr (hm e (mem_filter.mp he).2 d4 d5))
  let b := K p ∩ pool
  have hb : b ⊆ pool := inter_subset_right
  have hp_eq : K p = {star 4, star 5} ∪ b := by
    ext v
    constructor
    · intro hv
      rcases row_case v hv with rfl | rfl | hv'
      · simp
      · simp
      · exact mem_union_right _ (mem_inter.mpr ⟨hv, hv'⟩)
    · simp only [mem_union, mem_insert, mem_singleton, b, mem_inter]
      rintro ((rfl | rfl) | hv)
      · exact h4
      · exact h5
      · exact hv.1
  have hdis : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w := by
    intro v hv w hw ne
    exact (h.2.2 _ _ ne).2 p hp (mem_inter.mp hv).1 (mem_inter.mp hw).1
  have hcover : b.biUnion id = remaining := by
    ext i
    constructor
    · intro hi
      obtain ⟨v, hv, hiv⟩ := mem_biUnion.mp hi
      have check : ∀ v ∈ pool, v ⊆ remaining := by
        let : Decidable (∀ v ∈ pool, v ⊆ remaining) := Finset.decidableDforallFinset
        decide
      exact check v (hb hv) hiv
    · intro hi
      obtain ⟨v, hv, hiv⟩ := (h.2.1 p hp).2 i
      have hd : Disjoint remaining (star 4 ∪ star 5) := by decide
      have hn4 : i ∉ star 4 :=
        fun hx => disjoint_left.mp hd hi (mem_union_left _ hx)
      have hn5 : i ∉ star 5 :=
        fun hx => disjoint_left.mp hd hi (mem_union_right _ hx)
      rcases row_case v hv with rfl | rfl | hv'
      · exact (hn4 hiv).elim
      · exact (hn5 hiv).elim
      · exact mem_biUnion.mpr ⟨v, mem_inter.mpr ⟨hv, hv'⟩, hiv⟩
  have hsize : b.card = 4 := by
    have hh : (↑b : Set Foot).PairwiseDisjoint id :=
      fun v hv w hw ne => hdis v hv w hw ne
    have hcard := card_biUnion hh
    rw [hcover] at hcard
    change remaining.card = ∑ v ∈ b, v.card at hcard
    rw [sum_congr rfl (fun v hv => pool_size v (hb hv)), sum_const, smul_eq_mul] at hcard
    have hr : remaining.card = 8 := by decide
    rw [hr] at hcard
    omega
  exact ⟨b, mem_powersetCard.mpr ⟨hb, hsize⟩, ⟨hdis, hcover⟩, p, hp, hp_eq⟩

private def enumerate45 : Nat → Foot → Finset Block
  | 0, todo => if todo = ∅ then {∅} else ∅
  | n + 1, todo =>
    if h : todo.Nonempty then
      (pool.filter fun v => todo.min' h ∈ v ∧ v ⊆ todo).biUnion
        fun v => (enumerate45 n (todo \ v)).image (insert v)
    else ∅

private theorem enumerate_complete (n : Nat) (todo : Foot) (b : Block)
    (hsub : b ⊆ pool) (hsize : b.card = n)
    (hpair : ∀ v ∈ b, ∀ w ∈ b, v ≠ w → Disjoint v w) (hcover : b.biUnion id = todo) :
    b ∈ enumerate45 n todo := by
  induction n generalizing todo b with
  | zero =>
    have hb := card_eq_zero.mp hsize
    subst b
    have ht : todo = ∅ := by simpa using hcover.symm
    simp [enumerate45, ht]
  | succ n ih =>
    have hne : todo.Nonempty := by
      obtain ⟨v, hv⟩ := card_pos.mp (by omega : 0 < b.card)
      obtain ⟨i, hi⟩ := card_pos.mp (by rw [pool_size v (hsub hv)]; decide : 0 < v.card)
      exact ⟨i, hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩⟩
    have hmin : todo.min' hne ∈ b.biUnion id := by
      rw [hcover]
      exact min'_mem todo hne
    obtain ⟨v, hv, hi⟩ := mem_biUnion.mp hmin
    have hv_sub : v ⊆ todo := by
      intro i hi
      exact hcover ▸ mem_biUnion.mpr ⟨v, hv, hi⟩
    have hs : (b.erase v).card = n := by rw [card_erase_of_mem hv, hsize]; rfl
    have he : (b.erase v).biUnion id = todo \ v := by
      ext i
      constructor
      · intro hi
        obtain ⟨w, hw, hiw⟩ := mem_biUnion.mp hi
        obtain ⟨hn, hw⟩ := mem_erase.mp hw
        exact mem_sdiff.mpr ⟨hcover ▸ mem_biUnion.mpr ⟨w, hw, hiw⟩,
          disjoint_left.mp (hpair w hw v hv hn) hiw⟩
      · intro hi
        obtain ⟨hit, hiv⟩ := mem_sdiff.mp hi
        obtain ⟨w, hw, hiw⟩ := mem_biUnion.mp (hcover.symm ▸ hit)
        have hn : w ≠ v := fun eq => hiv (eq ▸ hiw)
        exact mem_biUnion.mpr ⟨w, mem_erase.mpr ⟨hn, hw⟩, hiw⟩
    have hrec := ih (todo \ v) (b.erase v)
      (fun _ hw => hsub (mem_erase.mp hw).2) hs
      (fun w hw u hu ne => hpair w (mem_erase.mp hw).2 u (mem_erase.mp hu).2 ne) he
    rw [enumerate45, dif_pos hne]
    exact mem_biUnion.mpr ⟨v, mem_filter.mpr ⟨hsub hv, hi, hv_sub⟩,
      mem_image.mpr ⟨b.erase v, hrec, insert_erase hv⟩⟩

private theorem overlap_bound {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    {b Q : Block} (hm : Has P K ({star 4, star 5} ∪ b)) (hq : Has P K Q)
    (hne : star 4 ∉ Q) : (b ∩ Q).card ≤ 1 := by
  obtain ⟨p, hp, hm⟩ := hm
  obtain ⟨q, hq, hqeq⟩ := hq
  have hpq : p ≠ q := by
    rintro rfl
    apply hne
    rw [← hqeq, hm]
    simp
  by_contra! hbad
  obtain ⟨v, hv, w, hw, hvw⟩ := one_lt_card.mp hbad
  have vp : v ∈ K p := hm ▸ mem_union_right _ (mem_inter.mp hv).1
  have wp : w ∈ K p := hm ▸ mem_union_right _ (mem_inter.mp hw).1
  have vq : v ∈ K q := hqeq ▸ (mem_inter.mp hv).2
  have wq : w ∈ K q := hqeq ▸ (mem_inter.mp hw).2
  obtain ⟨_, _, unique⟩ := (h.2.2 _ _ hvw).1
    ((h.2.1 p hp).1 vp) ((h.2.1 p hp).1 wp) ((h.2.2 _ _ hvw).2 p hp vp wp)
  exact hpq ((unique p ⟨hp, vp, wp⟩).trans (unique q ⟨hq, vq, wq⟩).symm)

private def perm1 : Equiv.Perm Coord :=
  (Equiv.swap 0 1).trans ((Equiv.swap 2 3).trans ((Equiv.swap 4 5).trans
    ((Equiv.swap 6 7).trans ((Equiv.swap 9 11).trans ((Equiv.swap 10 12).trans
      (Equiv.swap 13 14))))))

private def perm2 : Equiv.Perm Coord :=
  (Equiv.swap 0 7).trans ((Equiv.swap 1 6).trans ((Equiv.swap 2 4).trans
    ((Equiv.swap 3 5).trans ((Equiv.swap 8 15).trans ((Equiv.swap 9 13).trans
      (Equiv.swap 11 14))))))

private def perm3 : Equiv.Perm Coord := perm1.trans perm2

private def moveFoot (f : Equiv.Perm Coord) (v : Foot) : Foot :=
  v.map f.toEmbedding

private def moveBlock (f : Equiv.Perm Coord) (b : Block) : Block :=
  b.image (moveFoot f)

private theorem moveFoot_inj (f : Equiv.Perm Coord) : Function.Injective (moveFoot f) := by
  intro v w h
  ext i
  have h' := congrArg (fun s : Foot => f i ∈ s) h
  simpa [moveFoot] using Iff.of_eq h'

private def moveEdge (f : Equiv.Perm Coord) (e : Coord × Coord) : Coord × Coord :=
  if f e.1 < f e.2 then (f e.1, f e.2) else (f e.2, f e.1)

private theorem move_rows (f : Equiv.Perm Coord)
    (hs : ∀ a : Heavy, ∃ b : Heavy, moveFoot f (star a) = star b)
    (he : ∀ e : Coord × Coord, good e → good (moveEdge f e)) : moveBlock f rows = rows := by
  apply eq_of_subset_of_card_le
  · intro v hv
    obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
    rcases mem_union.mp hw with hh | hm
    · obtain ⟨a, _, rfl⟩ := mem_image.mp hh
      obtain ⟨b, hb⟩ := hs a
      rw [hb]
      exact mem_union_left _ (mem_image_of_mem star (mem_univ b))
    · obtain ⟨e, hgood, rfl⟩ := mem_image.mp hm
      have hh : moveFoot f (edge e) = edge (moveEdge f e) := by
        unfold moveFoot edge moveEdge
        split_ifs
        · simp
        · simp [pair_comm]
      rw [hh]
      exact mem_union_right _ (mem_image_of_mem edge (mem_filter.mpr
        ⟨mem_univ _, he e (mem_filter.mp hgood).2⟩))
  · unfold moveBlock
    rw [card_image_of_injective _ (moveFoot_inj f)]

private theorem cover_move {P : Finset Pt} {K : Pt → Block} (h : Cover P K)
    (f : Equiv.Perm Coord) (hrows : moveBlock f rows = rows) :
    Cover P (fun p => moveBlock f (K p)) := by
  have hm (v : Foot) : moveFoot f v ∈ rows ↔ v ∈ rows := by
    conv_lhs => rw [← hrows]
    exact mem_image.trans ⟨fun ⟨w, hw, eq⟩ => moveFoot_inj f eq ▸ hw,
      fun hv => ⟨v, hv, rfl⟩⟩
  have lift (v : Foot) : ∃ w, moveFoot f w = v := by
    refine ⟨v.map f.symm.toEmbedding, ?_⟩
    ext i
    simp [moveFoot]
  have atPt (p : Pt) (v : Foot) :
      moveFoot f v ∈ moveBlock f (K p) ↔ v ∈ K p :=
    mem_image.trans ⟨fun ⟨w, hw, eq⟩ => moveFoot_inj f eq ▸ hw, fun hv => ⟨v, hv, rfl⟩⟩
  refine ⟨h.1, ?_, ?_⟩
  · intro p hp
    constructor
    · intro v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.mp hv
      exact (hm w).mpr ((h.2.1 p hp).1 hw)
    · intro i
      obtain ⟨v, hv, hi⟩ := (h.2.1 p hp).2 (f.symm i)
      exact ⟨moveFoot f v, (atPt p v).mpr hv, mem_map.mpr ⟨f.symm i, hi, f.apply_symm_apply i⟩⟩
  · intro a b hab
    obtain ⟨v, rfl⟩ := lift a
    obtain ⟨w, rfl⟩ := lift b
    have hvw : v ≠ w := fun eq => hab (congrArg (moveFoot f) eq)
    have hd := disjoint_map (s := v) (t := w) f.toEmbedding
    constructor
    · intro hv hw dis
      simpa only [atPt] using (h.2.2 _ _ hvw).1 ((hm v).mp hv) ((hm w).mp hw) (hd.mp dis)
    · intro p hp hv hw
      exact hd.mpr ((h.2.2 _ _ hvw).2 p hp ((atPt p v).mp hv) ((atPt p w).mp hw))

private theorem has_move {P : Finset Pt} {K : Pt → Block} {b : Block}
    (h : Has P K b) (f : Equiv.Perm Coord) :
    Has P (fun p => moveBlock f (K p)) (moveBlock f b) := by
  obtain ⟨p, hp, eq⟩ := h
  exact ⟨p, hp, congrArg (moveBlock f) eq⟩

private def allMatches : Finset Block :=
  {{{2,4},{3,5},{8,15},{10,12}},{{2,4},{3,8},{5,15},{10,12}},{{2,5},{3,4},{8,15},{10,12}},{{2,5},{3,8},{4,15},{10,12}},{{2,5},{3,10},{4,12},{8,15}},{{2,8},{3,4},{5,15},{10,12}},{{2,8},{3,5},{4,15},{10,12}},{{2,8},{3,10},{4,12},{5,15}},{{2,12},{3,4},{5,10},{8,15}},{{2,12},{3,8},{4,15},{5,10}}}

private theorem all_matches :
    enumerate45 4 remaining = allMatches := by
  decide

private def qCases : Finset Block :=
  {qShape {(8,13),(9,12),(10,14),(11,15)}}

private def symmetry : Equiv.Perm Coord := perm3

private def group1 : Finset Block := {{{2,4},{3,5},{8,15},{10,12}},{{2,5},{3,4},{8,15},{10,12}}}
private def group2 : Finset Block := {{{2,4},{3,8},{5,15},{10,12}},{{2,5},{3,8},{4,15},{10,12}},{{2,8},{3,4},{5,15},{10,12}}}
private def group3 : Finset Block := {{{2,5},{3,10},{4,12},{8,15}},{{2,12},{3,4},{5,10},{8,15}}}
private def group4 : Finset Block := {{{2,8},{3,10},{4,12},{5,15}},{{2,12},{3,8},{4,15},{5,10}}}

private def Chosen (b : Block) : Prop :=
  b ∈ group1 ∨ b ∈ group2 ∨ b ∈ group3 ∨ b ∈ group4

private instance (b : Block) : Decidable (Chosen b) := by
  unfold Chosen
  infer_instance

private theorem classify :
    ∀ b ∈ allMatches, ∀ Q ∈ qCases, (b ∩ Q).card ≤ 1 →
      Chosen b ∨ Chosen (moveBlock symmetry b) := by
  let : ∀ b : Block, Decidable (∀ Q ∈ qCases, (b ∩ Q).card ≤ 1 →
      Chosen b ∨ Chosen (moveBlock symmetry b)) := fun _ => Finset.decidableDforallFinset
  let : Decidable (∀ b ∈ allMatches, ∀ Q ∈ qCases, (b ∩ Q).card ≤ 1 →
      Chosen b ∨ Chosen (moveBlock symmetry b)) := Finset.decidableDforallFinset
  decide

private def Child (bs : Finset Block) : Prop :=
  ¬ ∃ (P : Finset Pt) (K : Pt → Block),
    Cover P K ∧ Has P K triple1 ∧ Has P K triple2 ∧
    (∃ Q ∈ qCases, Has P K Q) ∧
    (∃ b ∈ bs, Has P K ({star 4, star 5} ∪ b))

def H1 : Prop := Child group1
def H2 : Prop := Child group2
def H3 : Prop := Child group3
def H4 : Prop := Child group4

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  dsimp only [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1]
  rintro ⟨M, S, c, r, t1, t2, q, hS, hrows, _, _, hinside, _, hLL, hPP, _, _, _,
    hrinj, hrlt, hc, hr, ht1S, ht1A, ht1B, ht2S, ht2A, ht2B, hqS, hqA, hqB⟩
  let P : Finset Pt := univ \ S
  let K (p : Pt) : Block := shape (heavyAt M p) ((medAt M p).image r)
  have hc' (i : Coord) : heavyAt M (c i).val = atCoord i := hc i
  have h : Cover P K := extract M S c r hS hrows hinside hLL hPP hrinj hrlt hc' hr
  have outside {p : Pt} (hp : p ∉ S) : p ∈ P := mem_sdiff.mpr ⟨mem_univ _, hp⟩
  change heavyAt M t1 = {2,4,7} at ht1A
  change heavyAt M t2 = {3,5,6} at ht2A
  change heavyAt M q = {0,1} at hqA
  have med_eq {p : Pt} {es : Finset (Coord × Coord)}
      (he : (univ.filter fun b : Med => M (.inr b) p = true).image r = es) :
      (medAt M p).image r = es := he
  have ht1 : Has P K triple1 := ⟨t1, outside ht1S, by dsimp [K]; rw [ht1A, med_eq ht1B]; rfl⟩
  have ht2 : Has P K triple2 := ⟨t2, outside ht2S, by dsimp [K]; rw [ht2A, med_eq ht2B]; rfl⟩
  have hq : ∃ Q ∈ qCases, Has P K Q := by
    exact ⟨qShape {(8,13),(9,12),(10,14),(11,15)}, by decide, q, outside hqS, by dsimp [K]; rw [hqA, med_eq hqB]; rfl⟩
  obtain ⟨Q, hQ, hq⟩ := hq
  obtain ⟨b, hb, hm, hpin⟩ := matching45 h
  have hb' : b ∈ allMatches := by
    rw [← all_matches]
    obtain ⟨hsub, hsize⟩ := mem_powersetCard.mp hb
    exact enumerate_complete 4 remaining b hsub hsize hm.1 hm.2
  have excl : ∀ Q ∈ qCases, star 4 ∉ Q := by
    let : Decidable (∀ Q ∈ qCases, star 4 ∉ Q) := Finset.decidableDforallFinset
    decide
  have finish {J : Pt → Block} {m : Block} (hcJ : Cover P J)
      (ht1J : Has P J triple1) (ht2J : Has P J triple2) (hqJ : Has P J Q)
      (hmJ : Has P J ({star 4, star 5} ∪ m)) (hmC : Chosen m) : False := by
    rcases hmC with hC | hC | hC | hC
    · exact h1 ⟨P, J, hcJ, ht1J, ht2J, ⟨Q, hQ, hqJ⟩, ⟨m, hC, hmJ⟩⟩
    · exact h2 ⟨P, J, hcJ, ht1J, ht2J, ⟨Q, hQ, hqJ⟩, ⟨m, hC, hmJ⟩⟩
    · exact h3 ⟨P, J, hcJ, ht1J, ht2J, ⟨Q, hQ, hqJ⟩, ⟨m, hC, hmJ⟩⟩
    · exact h4 ⟨P, J, hcJ, ht1J, ht2J, ⟨Q, hQ, hqJ⟩, ⟨m, hC, hmJ⟩⟩
  rcases classify b hb' Q hQ (overlap_bound h hpin hq (excl Q hQ)) with hC | hC
  · exact finish h ht1 ht2 hq hpin hC
  · apply finish (cover_move h symmetry (move_rows symmetry (by decide) (by decide))) _ _ _ _ hC
    · simpa only [show moveBlock symmetry triple1 = triple1 by decide] using
        has_move ht1 symmetry
    · simpa only [show moveBlock symmetry triple2 = triple2 by decide] using
        has_move ht2 symmetry
    · have hfix : ∀ Q ∈ qCases, moveBlock symmetry Q = Q := by
        let : Decidable (∀ Q ∈ qCases, moveBlock symmetry Q = Q) := Finset.decidableDforallFinset
        decide
      simpa only [hfix Q hQ] using has_move hq symmetry
    · have hfix : moveBlock symmetry ({star 4, star 5} : Block) = {star 4, star 5} := by decide
      have hmove : moveBlock symmetry ({star 4, star 5} ∪ b) =
          {star 4, star 5} ∪ moveBlock symmetry b := by
        unfold moveBlock at *
        rw [image_union, hfix]
      simpa only [hmove] using has_move hpin symmetry


end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
