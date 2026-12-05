import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases

/-! Finite partition checks for the fixed 16-point support. -/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped BigOperators
open scoped Classical

private abbrev Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
private abbrev P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
private def pt (i j : Fin 8) (h : i < j := by decide) : P := .inl (.inl ⟨(i,j),h⟩)
private def S : Finset P := ((univ : Finset Q).filter (fun e =>
    (0x3da1087 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
private def star (a : Fin 8) : Finset P := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
private def C : Finset (Finset P) :=
  S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
private abbrev Row := Fin 8 ⊕ ↥C
private abbrev Block := Finset Row
private def row : Row → Finset P := Sum.elim star Subtype.val
private def B : Finset P := {pt 0 4, pt 1 5}

private def Cover (F : Finset Block) : Prop :=
  F.card = 95 ∧
  (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
  (∀ t ∈ F, ∀ u ∈ F, t ≠ u → (t ∩ u).card ≤ 1) ∧
  (∀ l m, l ≠ m → Disjoint (row l) (row m) → ∃! t, t ∈ F ∧ l ∈ t ∧ m ∈ t) ∧
  (F.filter (fun t => t.card = 6)).card = 12 ∧
  (F.filter (fun t => t.card = 7)).card = 32 ∧
  (F.filter (fun t => t.card = 8)).card = 51

private def HasSix (F : Finset Block) (r : ↥C) : Prop :=
  ∃ t ∈ F, t.card = 6 ∧ Sum.inr r ∈ t

private def Chords (t : Block) : Finset (Finset P) := (t.filter (fun r => r.isRight)).image row

private def At (F : Finset Block) (a d : Fin 8) (cs : Finset (Finset P)) : Prop :=
  ∃ t ∈ F, Sum.inl a ∈ t ∧ Sum.inl d ∈ t ∧ Chords t = cs

private lemma row_subset (r : Row) : row r ⊆ S := by
  cases r with
  | inl a => exact filter_subset _ _
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).1

private lemma row_card (r : Row) : (row r).card = 2 + if r.isLeft then 2 else 0 := by
  cases r with
  | inl a =>
    change (star a).card = 4
    revert a
    decide +kernel
  | inr c => exact (mem_powersetCard.mp (mem_sdiff.mp c.property).1).2

private lemma unique_row_disjoint {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    (t : Set Row).PairwiseDisjoint row := by
  intro l hl m hm hne
  refine disjoint_left.mpr fun s hs hms => hne ?_
  obtain ⟨r, _, hu⟩ := h.2.1 t ht s (row_subset l hs)
  exact (hu l ⟨hl, hs⟩).trans (hu m ⟨hm, hms⟩).symm

private lemma row_union {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.biUnion row = S := by
  ext s
  constructor
  · intro hs
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hs
    exact row_subset l hl
  · intro hs
    obtain ⟨l, hl, _⟩ := h.2.1 t ht s hs
    exact mem_biUnion.mpr ⟨l, hl.1, hl.2⟩

private lemma block_weight {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card + (t.filter (fun r => r.isLeft)).card = 8 := by
  have size := card_biUnion (unique_row_disjoint h ht)
  rw [row_union h ht, show S.card = 16 by decide +kernel] at size
  simp only [row_card, sum_add_distrib, sum_const, smul_eq_mul] at size
  rw [← sum_filter, sum_const, smul_eq_mul] at size
  omega

private lemma all_sizes {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F) :
    t.card = 6 ∨ t.card = 7 ∨ t.card = 8 := by
  let g := F.filter fun t => t.card = 6 ∨ t.card = 7 ∨ t.card = 8
  have hg : g = ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7))) ∪
      (F.filter (fun t => t.card = 8)) := by ext; simp [g]; tauto
  have d1 : Disjoint (F.filter (fun t => t.card = 6)) (F.filter (fun t => t.card = 7)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    simp only [mem_filter] at hu hv
    omega
  have d2 : Disjoint ((F.filter (fun t => t.card = 6)) ∪ (F.filter (fun t => t.card = 7)))
      (F.filter (fun t => t.card = 8)) := by
    refine disjoint_left.mpr fun u hu hv => ?_
    rw [mem_union] at hu
    rcases hu with hu | hu <;> simp only [mem_filter] at hu hv <;> omega
  have hcard : g.card = F.card := by
    rw [hg, card_union_of_disjoint d2, card_union_of_disjoint d1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2, h.1]
  have eq : g = F := eq_of_subset_of_card_le (filter_subset _ _) hcard.ge
  exact (mem_filter.mp (show t ∈ g by rwa [eq])).2

private lemma forced_six {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F)
    {a d : Fin 8} (hne : a ≠ d) (ha : Sum.inl a ∈ t) (hd : Sum.inl d ∈ t) : t.card = 6 := by
  have pair : ({Sum.inl a, Sum.inl d} : Block) ⊆ t.filter (fun r => r.isLeft) := by
    simp [insert_subset_iff, ha, hd]
  have hc := card_le_card pair
  rw [card_pair (Sum.inl_injective.ne hne)] at hc
  rcases all_sizes h ht with hs | hs | hs <;> have hw := block_weight h ht <;> omega

private def candidates (a d : Fin 8) (extra : Finset P) (n : ℕ) : Finset (Finset (Finset P)) :=
  let used := star a ∪ star d ∪ extra
  ((C.filter fun c => Disjoint c used).powersetCard n).filter
    (fun cs => cs.biUnion id = S \ used)

private lemma chord_mem {t : Block} {c : Finset P} : c ∈ Chords t ↔
    ∃ r : ↥C, Sum.inr r ∈ t ∧ r.val = c := by
  rw [Chords, mem_image]
  constructor
  · rintro ⟨r, hr, hc⟩
    cases r with
    | inl a => simp at hr
    | inr q => exact ⟨q, (mem_filter.mp hr).1, hc⟩
  · rintro ⟨r, hr, rfl⟩
    exact ⟨Sum.inr r, mem_filter.mpr ⟨hr, rfl⟩, rfl⟩

private lemma classified {F : Finset Block} (h : Cover F) {t : Block} (ht : t ∈ F)
    (h6 : t.card = 6) {a d : Fin 8} (hne : a ≠ d) (ha : Sum.inl a ∈ t) (hd : Sum.inl d ∈ t)
    (q : Option ↥C) (hq : ∀ c ∈ q, Sum.inr c ∈ t) :
    Chords t \ (q.toList.map Subtype.val).toFinset ∈
      candidates a d ((q.toList.map Subtype.val).toFinset.biUnion id) (4 - q.toList.length) := by
  have hleft : t.filter (fun r => r.isLeft) = {Sum.inl a, Sum.inl d} := by
    apply (eq_of_subset_of_card_le (s := ({Sum.inl a, Sum.inl d} : Block)) ?_ ?_).symm
    · simp [insert_subset_iff, ha, hd]
    · rw [card_pair (Sum.inl_injective.ne hne)]
      have hw := block_weight h ht
      omega
  have hright : (t.filter (fun r => r.isRight)).card = 4 := by
    have hsplit := card_filter_add_card_filter_not (s := t) (fun r : Row => r.isLeft = true)
    have heq : t.filter (fun r => ¬r.isLeft = true) = t.filter (fun r => r.isRight) := by
      ext r
      cases r <;> simp
    rw [hleft, heq, card_pair (Sum.inl_injective.ne hne), h6] at hsplit
    omega
  have hcc : (Chords t).card = 4 := by
    rw [Chords, card_image_of_injOn, hright]
    intro r hr s hs heq
    cases r with
    | inl i => simp at hr
    | inr r =>
      cases s with
      | inl i => simp at hs
      | inr s => exact congrArg Sum.inr (Subtype.ext heq)
  let chosen := (q.toList.map Subtype.val).toFinset
  have hchosen : chosen ⊆ Chords t := by
    intro c hc
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hc)
    exact chord_mem.mpr ⟨r, hq r (by simpa using hr), rfl⟩
  have hchosenCard : chosen.card = q.toList.length := by cases q <;> simp [chosen]
  have hmt (r : Row) (hr : r ∈ t) : r ∈ t.filter (fun r => r.isLeft) ∨ ∃ c : ↥C, r = Sum.inr c := by
    cases r with
    | inl i => exact Or.inl (mem_filter.mpr ⟨hr, rfl⟩)
    | inr c => exact Or.inr ⟨c, rfl⟩
  have hsep {c : Finset P} (hc : c ∈ Chords t \ chosen) :
      Disjoint c (star a ∪ star d ∪ chosen.biUnion id) := by
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp (mem_sdiff.mp hc).1
    apply disjoint_left.mpr
    intro x hxr hx
    rcases mem_union.mp hx with hx | hx
    · rcases mem_union.mp hx with hx | hx
      · exact disjoint_left.mp (unique_row_disjoint h ht hr ha (by simp)) hxr hx
      · exact disjoint_left.mp (unique_row_disjoint h ht hr hd (by simp)) hxr hx
    · obtain ⟨s, hs, hxs⟩ := mem_biUnion.mp hx
      obtain ⟨r', hr', rfl⟩ := chord_mem.mp (hchosen hs)
      have hne' : Sum.inr r ≠ (Sum.inr r' : Row) := by
        intro heq
        exact (mem_sdiff.mp hc).2 (by cases heq; exact hs)
      exact disjoint_left.mp (unique_row_disjoint h ht hr hr' hne') hxr hxs
  apply mem_filter.mpr
  constructor
  · apply mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro c hc
      obtain ⟨r, _, rfl⟩ := chord_mem.mp (mem_sdiff.mp hc).1
      exact mem_filter.mpr ⟨r.property, hsep hc⟩
    · rw [card_sdiff_of_subset hchosen, hcc, hchosenCard]
  · ext x
    constructor
    · intro hx
      obtain ⟨c, hc, hxc⟩ := mem_biUnion.mp hx
      obtain ⟨r, _, rfl⟩ := chord_mem.mp (mem_sdiff.mp hc).1
      exact mem_sdiff.mpr ⟨row_subset (Sum.inr r) hxc, disjoint_left.mp (hsep hc) hxc⟩
    · intro hx
      obtain ⟨hs, hnot⟩ := mem_sdiff.mp hx
      obtain ⟨r, ⟨hr, hxr⟩, _⟩ := h.2.1 t ht x hs
      rcases hmt r hr with hl | ⟨c, rfl⟩
      · rw [hleft, mem_insert, mem_singleton] at hl
        rcases hl with rfl | rfl
        · exact (hnot (mem_union_left _ (mem_union_left _ hxr))).elim
        · exact (hnot (mem_union_left _ (mem_union_right _ hxr))).elim
      · refine mem_biUnion.mpr ⟨c.val, mem_sdiff.mpr ⟨chord_mem.mpr ⟨c, hr, rfl⟩, ?_⟩, hxr⟩
        exact fun hc => hnot (mem_union_right _ (mem_biUnion.mpr ⟨c.val, hc, hxr⟩))

private def moveA : Equiv.Perm (Fin 8) :=
  (((Equiv.swap 0 4).trans (Equiv.swap 1 5)).trans (Equiv.swap 2 6)).trans (Equiv.swap 3 7)

private def moveP : Equiv.Perm P :=
  (((((Equiv.swap (pt 0 5) (pt 1 4)).trans (Equiv.swap (pt 0 6) (pt 2 4))).trans
    (Equiv.swap (pt 0 7) (pt 3 4))).trans (Equiv.swap (pt 1 3) (pt 5 7))).trans
    (Equiv.swap (pt 1 6) (pt 2 5))).trans (Equiv.swap (pt 2 3) (pt 6 7))

private lemma moveP_involutive : Function.Involutive moveP := by
  change ∀ p : P, moveP (moveP p) = p
  decide +kernel

private lemma moveP_emb_involutive (s : Finset P) :
    (s.map moveP.toEmbedding).map moveP.toEmbedding = s := by
  ext p
  simp only [mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨q, ⟨r, hr, rfl⟩, rfl⟩
    rwa [moveP_involutive]
  · intro hp
    exact ⟨moveP p, ⟨p, hp, rfl⟩, moveP_involutive p⟩

private lemma move_S : S.map moveP.toEmbedding = S := by decide +kernel
private lemma move_star : ∀ a, (star a).map moveP.toEmbedding = star (moveA a) := by
  decide +kernel
private lemma move_B : B.map moveP.toEmbedding = B := by decide +kernel

private lemma mem_C (s : Finset P) : s ∈ C ↔
    s ⊆ S ∧ s.card = 2 ∧ ∀ a, ¬s ⊆ star a := by
  constructor
  · intro hs
    obtain ⟨hp, hn⟩ := mem_sdiff.mp hs
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hp
    exact ⟨hsub, hcard, fun a ha => hn (mem_biUnion.mpr ⟨a, mem_univ _, mem_powersetCard.mpr ⟨ha, hcard⟩⟩)⟩
  · rintro ⟨hsub, hcard, hn⟩
    refine mem_sdiff.mpr ⟨mem_powersetCard.mpr ⟨hsub, hcard⟩, ?_⟩
    intro hs
    obtain ⟨a, _, ha⟩ := mem_biUnion.mp hs
    exact hn a (mem_powersetCard.mp ha).1

private def movedChord (c : ↥C) : ↥C := ⟨c.val.map moveP.toEmbedding, by
  obtain ⟨hc, h2, hn⟩ := (mem_C _).mp c.property
  apply (mem_C _).mpr
  refine ⟨?_, by simpa using h2, ?_⟩
  · rw [← move_S]
    exact map_subset_map.mpr hc
  · intro a ha
    obtain ⟨i, rfl⟩ := moveA.surjective a
    rw [← move_star i] at ha
    exact hn i (map_subset_map.mp ha)⟩

private def moveChord : Equiv.Perm ↥C where
  toFun := movedChord
  invFun := movedChord
  left_inv c := Subtype.ext (moveP_emb_involutive c.val)
  right_inv c := Subtype.ext (moveP_emb_involutive c.val)

private def moveRow : Equiv.Perm Row := Equiv.sumCongr moveA moveChord
private def moveBlock : Block ↪ Block := (Finset.mapEmbedding moveRow.toEmbedding).toEmbedding
private def moveFamily (F : Finset Block) : Finset Block := F.map moveBlock
private def moveChords (cs : Finset (Finset P)) : Finset (Finset P) :=
  cs.image (fun c => c.map moveP.toEmbedding)

private lemma move_row (r : Row) : row (moveRow r) = (row r).map moveP.toEmbedding := by
  cases r with
  | inl a => exact (move_star a).symm
  | inr c => rfl

private lemma p_move_mem (p : P) (s : Finset P) :
    moveP p ∈ s.map moveP.toEmbedding ↔ p ∈ s := mem_map' moveP.toEmbedding

private lemma r_move_mem (r : Row) (t : Block) : moveRow r ∈ moveBlock t ↔ r ∈ t :=
  mem_map' moveRow.toEmbedding

private lemma t_move_mem (t : Block) (F : Finset Block) : moveBlock t ∈ moveFamily F ↔ t ∈ F :=
  mem_map' moveBlock

private lemma moveBlock_surj : Function.Surjective moveBlock := by
  intro t
  refine ⟨t.map moveRow.symm.toEmbedding, ?_⟩
  change (t.map moveRow.symm.toEmbedding).map moveRow.toEmbedding = t
  rw [map_map]
  have : moveRow.symm.toEmbedding.trans moveRow.toEmbedding = Function.Embedding.refl Row := by
    ext r
    exact moveRow.apply_symm_apply r
  rw [this, map_refl]

private lemma move_size (t : Block) : (moveBlock t).card = t.card := card_map _

private lemma move_cover {F : Finset Block} (h : Cover F) : Cover (moveFamily F) := by
  obtain ⟨h95, hu, hi, he, h6, h7, h8⟩ := h
  have count (k : ℕ) : ((moveFamily F).filter (fun t => t.card = k)).card =
      (F.filter (fun t => t.card = k)).card := by
    rw [moveFamily, filter_map]
    simp only [card_map, Function.comp_apply, move_size]
  refine ⟨(card_map _).trans h95, ?_, ?_, ?_, (count 6).trans h6, (count 7).trans h7, (count 8).trans h8⟩
  · intro t htf p hp
    obtain ⟨u, huf, rfl⟩ := mem_map.mp htf
    obtain ⟨q, rfl⟩ := moveP.surjective p
    rw [← move_S, p_move_mem] at hp
    obtain ⟨r, ⟨hrt, hrq⟩, huniq⟩ := hu u huf q hp
    refine ⟨moveRow r, ⟨(r_move_mem _ _).mpr hrt, ?_⟩, ?_⟩
    · rwa [move_row, p_move_mem]
    · intro l hl
      obtain ⟨m, rfl⟩ := moveRow.surjective l
      rw [r_move_mem] at hl
      rw [move_row, p_move_mem] at hl
      exact congrArg moveRow (huniq m hl)
  · intro t htf u huf hne
    obtain ⟨t', ht', rfl⟩ := mem_map.mp htf
    obtain ⟨u', hu', rfl⟩ := mem_map.mp huf
    change ((t'.map moveRow.toEmbedding) ∩ (u'.map moveRow.toEmbedding)).card ≤ 1
    rw [← map_inter, card_map]
    exact hi t' ht' u' hu' (fun eq => hne (congrArg moveBlock eq))
  · intro l m hne hd
    obtain ⟨l', rfl⟩ := moveRow.surjective l
    obtain ⟨m', rfl⟩ := moveRow.surjective m
    rw [move_row, move_row, disjoint_map] at hd
    obtain ⟨t, ⟨htf, htl, htm⟩, huniq⟩ := he l' m' (fun eq => hne (congrArg moveRow eq)) hd
    refine ⟨moveBlock t, ⟨(t_move_mem _ _).mpr htf, (r_move_mem _ _).mpr htl,
      (r_move_mem _ _).mpr htm⟩, ?_⟩
    intro u hu
    obtain ⟨v, rfl⟩ := moveBlock_surj u
    rw [t_move_mem] at hu
    rw [r_move_mem, r_move_mem] at hu
    exact congrArg moveBlock (huniq v hu)

private lemma move_chords (t : Block) : Chords (moveBlock t) = moveChords (Chords t) := by
  ext c
  rw [chord_mem, moveChords, mem_image]
  constructor
  · rintro ⟨r, hr, rfl⟩
    obtain ⟨r', rfl⟩ := moveChord.surjective r
    exact ⟨r'.val, chord_mem.mpr ⟨r', (r_move_mem (Sum.inr r') t).mp hr, rfl⟩, rfl⟩
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨r, hr, rfl⟩ := chord_mem.mp hd
    exact ⟨moveChord r, (r_move_mem (Sum.inr r) t).mpr hr, rfl⟩

private lemma moveChords_involutive (cs : Finset (Finset P)) : moveChords (moveChords cs) = cs := by
  simp [moveChords, image_image, Function.comp_def, moveP_emb_involutive]

private lemma move_at {F : Finset Block} {a d : Fin 8} {cs : Finset (Finset P)}
    (h : At F a d cs) : At (moveFamily F) (moveA a) (moveA d) (moveChords cs) := by
  obtain ⟨t, ht, ha, hd, heq⟩ := h
  exact ⟨moveBlock t, (t_move_mem _ _).mpr ht, (r_move_mem (Sum.inl a) _).mpr ha,
    (r_move_mem (Sum.inl d) _).mpr hd, (move_chords t).trans (congrArg moveChords heq)⟩

private lemma move_hasSix {F : Finset Block} {b : ↥C} :
    HasSix (moveFamily F) (moveChord b) ↔ HasSix F b := by
  constructor
  · rintro ⟨t, htf, ht6, htb⟩
    obtain ⟨u, rfl⟩ := moveBlock_surj t
    exact ⟨u, (t_move_mem _ _).mp htf, (move_size u).symm.trans ht6, (r_move_mem (Sum.inr b) u).mp htb⟩
  · rintro ⟨t, htf, ht6, htb⟩
    exact ⟨moveBlock t, (t_move_mem _ _).mpr htf, (move_size t).trans ht6, (r_move_mem (Sum.inr b) t).mpr htb⟩

private lemma move_pivot {b : ↥C} (hb : b.val = B) : (moveChord b).val = B := by
  change b.val.map moveP.toEmbedding = B
  rw [hb, move_B]

private def pattern (i : Fin 3) : Finset (Finset P) :=
  if i = 0 then
    {{pt 0 4, pt 3 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}
  else if i = 1 then
    {{pt 0 4, pt 5 7}, {pt 0 5, pt 6 7}, {pt 0 6, pt 3 7}, {pt 0 7, pt 3 4}}
  else
    {{pt 0 4, pt 6 7}, {pt 0 5, pt 3 7}, {pt 0 6, pt 5 7}, {pt 0 7, pt 3 4}}

private lemma table_left : candidates 1 2 ∅ 4 = {pattern 0, pattern 1, pattern 2} := by
  decide +kernel

private lemma table_right : candidates 5 6 ∅ 4 =
    {moveChords (pattern 0), moveChords (pattern 1), moveChords (pattern 2)} := by
  decide +kernel

private lemma at_pair {F : Finset Block} (h : Cover F) (a d : Fin 8) (hne : a ≠ d)
    (hdisj : Disjoint (star a) (star d)) (f : Fin 3 → Finset (Finset P))
    (hlist : candidates a d ∅ 4 = {f 0, f 1, f 2}) : ∃ i, At F a d (f i) := by
  obtain ⟨t, ⟨ht, ha, hd⟩, _⟩ := h.2.2.2.1 (Sum.inl a) (Sum.inl d) (Sum.inl_injective.ne hne) hdisj
  have h6 := forced_six h ht hne ha hd
  have ht' : Chords t ∈ candidates a d ∅ 4 := by
    have hc := classified h ht h6 hne ha hd none (by simp)
    simpa using hc
  rw [hlist, mem_insert, mem_insert, mem_singleton] at ht'
  rcases ht' with h0 | h1 | h2
  · exact ⟨0, t, ht, ha, hd, h0⟩
  · exact ⟨1, t, ht, ha, hd, h1⟩
  · exact ⟨2, t, ht, ha, hd, h2⟩

private lemma reflect_at_left {F : Finset Block} {i : Fin 3} (h : At F 1 2 (pattern i)) :
    At (moveFamily F) 5 6 (moveChords (pattern i)) := move_at h

private lemma reflect_at_right {F : Finset Block} {i : Fin 3} (h : At F 5 6 (moveChords (pattern i))) :
    At (moveFamily F) 1 2 (pattern i) := by
  have hm := move_at h
  change At (moveFamily F) 1 2 (moveChords (moveChords (pattern i))) at hm
  rwa [moveChords_involutive] at hm

private lemma shared_chord {t u : Block} {p : Finset P} (ht : p ∈ Chords t) (hu : p ∈ Chords u) :
    ∃ r : ↥C, r.val = p ∧ (Sum.inr r : Row) ∈ t ∩ u := by
  obtain ⟨r, hr, rfl⟩ := chord_mem.mp ht
  obtain ⟨q, hq, heq⟩ := chord_mem.mp hu
  have : q = r := Subtype.ext heq
  subst q
  exact ⟨r, rfl, mem_inter.mpr ⟨hr, hq⟩⟩

private lemma incompatible_zero {F : Finset Block} (h : Cover F) (ha : At F 1 2 (pattern 0))
    (hd : At F 5 6 (moveChords (pattern 0))) : False := by
  obtain ⟨t, ht, h1, _, hct⟩ := ha
  obtain ⟨u, hu, h5, _, hcu⟩ := hd
  have ne : t ≠ u := by
    intro eq
    subst u
    have hd' := unique_row_disjoint h ht h1 h5 (by decide : (Sum.inl (1 : Fin 8) : Row) ≠ Sum.inl 5)
    exact disjoint_left.mp hd' (by decide +kernel : pt 1 5 ∈ star 1) (by decide +kernel : pt 1 5 ∈ star 5)
  let p : Finset P := {pt 0 4, pt 3 7}
  let q : Finset P := {pt 0 7, pt 3 4}
  obtain ⟨r, hr, hrt⟩ := shared_chord (by rw [hct]; decide +kernel : p ∈ Chords t)
    (by rw [hcu]; decide +kernel : p ∈ Chords u)
  obtain ⟨s, hs, hst⟩ := shared_chord (by rw [hct]; decide +kernel : q ∈ Chords t)
    (by rw [hcu]; decide +kernel : q ∈ Chords u)
  have heq := (card_le_one.mp (h.2.2.1 t ht u hu ne)) (Sum.inr r) hrt (Sum.inr s) hst
  have hpq : p ≠ q := by decide +kernel
  exact hpq (hr.symm.trans ((congrArg Subtype.val (Sum.inr_injective heq)).trans hs))

private def Exclude (i : Fin 3) (js : Finset (Fin 3)) : Prop :=
  ¬ ∃ b : ↥C, b.val = B ∧ ∃ F : Finset Block, Cover F ∧ (¬HasSix F b) ∧
    At F 1 2 (pattern i) ∧ ∃ j ∈ js, At F 5 6 (moveChords (pattern j))

/-- Normalized star-pair patterns 0 and 1. -/
def H1 : Prop := Exclude 0 {1}

/-- Normalized star-pair patterns 0 and 2. -/
def H2 : Prop := Exclude 0 {2}

/-- Normalized pattern 1 followed by pattern 1 or 2. -/
def H3 : Prop := Exclude 1 {1, 2}

/-- Both normalized star pairs use pattern 2. -/
def H4 : Prop := Exclude 2 {2}

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h01 h02 h1 h22
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
  dsimp only
  rintro ⟨b, hb, F, h95, hu, hi, he, hc6, hc7, hc8, hnone⟩
  have h : Cover F := ⟨h95, hu, hi, he, hc6, hc7, hc8⟩
  have absent : ¬HasSix F b := by
    rintro ⟨t, ht, h6, hbt⟩
    exact hnone t ht h6 hbt
  obtain ⟨i, hi⟩ := at_pair h 1 2 (by decide) (by decide +kernel) pattern table_left
  obtain ⟨j, hj⟩ := at_pair h 5 6 (by decide) (by decide +kernel) (fun j => moveChords (pattern j)) table_right
  have close {G : Finset Block} {c : ↥C} (hc : c.val = B) (hg : Cover G) (hh : ¬HasSix G c)
      {i j : Fin 3} (hij : i ≤ j) (hi : At G 1 2 (pattern i)) (hj : At G 5 6 (moveChords (pattern j))) : False := by
    fin_cases i <;> fin_cases j
    · exact incompatible_zero hg hi hj
    · exact h01 ⟨c, hc, G, hg, hh, hi, 1, by decide, hj⟩
    · exact h02 ⟨c, hc, G, hg, hh, hi, 2, by decide, hj⟩
    · exact (by decide : ¬ (1 : Fin 3) ≤ 0) hij
    · exact h1 ⟨c, hc, G, hg, hh, hi, 1, by decide, hj⟩
    · exact h1 ⟨c, hc, G, hg, hh, hi, 2, by decide, hj⟩
    · exact (by decide : ¬ (2 : Fin 3) ≤ 0) hij
    · exact (by decide : ¬ (2 : Fin 3) ≤ 1) hij
    · exact h22 ⟨c, hc, G, hg, hh, hi, 2, by decide, hj⟩
  rcases le_total i j with hij | hji
  · exact close hb h absent hij hi hj
  · exact close (move_pivot hb) (move_cover h) (absent ∘ move_hasSix.mp) hji
      (reflect_at_right hj) (reflect_at_left hi)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
