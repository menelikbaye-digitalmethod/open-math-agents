import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Classify the five 3-secants through point 8. The third points for
the partners 0, 3, 4, 6, and 7 must be distinct and at least 9.
The cases record which of 0, 6, and 7 shares a 3-secant with 8 and 13.
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def layout (p : Fin 19) : Finset (Fin 6) :=
  (([[0,1],[0,2],[1,2],[0,3],[1,3],[2,3],[0,4],[1,4],[2,5],[3,4,5],
     [0],[1],[2],[3],[4],[4],[5],[5],[5]] : List (List (Fin 6)))[p.val]!).toFinset

private def A (M : Model) (p : Points) : Finset (Fin 6) :=
  univ.filter fun a => M (.inl a) p = true

private def B (M : Model) (p : Points) : Finset (Fin 37) :=
  univ.filter fun b => M (.inr (.inl b)) p = true

private def Valid (M : Model) : Prop :=
  (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
  (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
  (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
  (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
  (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
  (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
  (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
  (∀ p : Fin 19, (B M (.inl p)).card + 2 * (A M (.inl p)).card = 9) ∧
  (∀ p : Fin 92, (B M (.inr p)).card + 2 * (A M (.inr p)).card = 4)

private abbrev L (M : Model) (c : Fin 68) : Points → Bool := M (.inr (.inr c))
private abbrev T (M : Model) (b : Fin 37) : Points → Bool := M (.inr (.inl b))

private def Triple (M : Model) (p q r : Fin 19) : Prop :=
  ∃ b : Fin 37, T M b (.inl p) = true ∧ T M b (.inl q) = true ∧ T M b (.inl r) = true

private lemma mem_A {M : Model} {p : Points} {a : Fin 6} :
    a ∈ A M p ↔ M (.inl a) p = true := by simp [A]

private lemma triple_symm23 {M : Model} {p q r : Fin 19} (h : Triple M p q r) :
    Triple M p r q := by
  rcases h with ⟨b, hp, hq, hr⟩
  exact ⟨b, hp, hr, hq⟩

private lemma triple_unique {M : Model} (valid : Valid M) {p q r s : Fin 19}
    (pq : p ≠ q) (rp : r ≠ p) (rq : r ≠ q) (sp : s ≠ p) (sq : s ≠ q)
    (h1 : Triple M p q r) (h2 : Triple M p q s) : r = s := by
  obtain ⟨b1, h1p, h1q, h1r⟩ := h1
  obtain ⟨b2, h2p, h2q, h2s⟩ := h2
  obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => pq (Sum.inl.inj eq))
  have hb : b1 = b2 :=
    Sum.inl.inj (Sum.inr.inj ((only (.inr (.inl b1)) ⟨h1p, h1q⟩).trans
      (only (.inr (.inl b2)) ⟨h2p, h2q⟩).symm))
  subst hb
  by_contra rs
  let S := univ.filter fun t : Fin 19 => T M b1 (.inl t) = true
  have hsub : ({p, q, r, s} : Finset (Fin 19)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r, s} : Finset (Fin 19)).card = 4 := by
    rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
    · simp [rs]
    · simp [rq.symm, sq.symm]
    · simp [pq, rp.symm, sp.symm]
  have hle := card_le_card hsub
  have hS : S.card = 3 := valid.2.2.2.2.2.1 b1
  omega

private lemma triangle {D : Fin 19 → Finset (Fin 6)} (M : Model) (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (p q : Fin 19)
    (neq : p ≠ q) (apart : Disjoint (D p) (D q)) :
    ∃ r : Fin 19, r ≠ p ∧ r ≠ q ∧ Disjoint (D r) (D p) ∧
      Disjoint (D r) (D q) ∧ Triple M p q r := by
  obtain ⟨l, hits, _⟩ := valid.2.2.2.1 (.inl p) (.inl q) (fun eq => neq (Sum.inl.inj eq))
  rcases l with a | (b | c)
  · exact (disjoint_left.mp apart (fixed p ▸ mem_A.mpr hits.1)
      (fixed q ▸ mem_A.mpr hits.2)).elim
  · let S := univ.filter fun s : Fin 19 => T M b (.inl s) = true
    have size : S.card = 3 := valid.2.2.2.2.2.1 b
    have sub : ∃ s ∈ S, s ≠ p ∧ s ≠ q := by
      by_contra! no
      have incl : S ⊆ {p, q} := by
        intro s hs
        by_cases sp : s = p
        · simp [sp]
        · simp [no s hs sp]
      have le := card_le_card incl
      simp [neq, size] at le
    obtain ⟨s, hs, sp, sq⟩ := sub
    have sh := (mem_filter.mp hs).2
    have sep (t : Fin 19) (ne : s ≠ t) (ht : T M b (.inl t) = true) :
        Disjoint (D s) (D t) := by
      apply disjoint_left.mpr
      intro d hds hdt
      obtain ⟨_, _, only⟩ := valid.2.2.2.1 (.inl s) (.inl t) (fun eq => ne (Sum.inl.inj eq))
      have eq := (only (.inl d) ⟨mem_A.mp (fixed s ▸ hds), mem_A.mp (fixed t ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private def Base (M : Model) : Prop :=
  Valid M ∧ (∀ p : Fin 19, A M (.inl p) = layout p) ∧
  Triple M 0 9 12 ∧ Triple M 1 9 11 ∧ Triple M 2 9 10

private lemma samePartner {M : Model} (v : Valid M) {p q r : Fin 19}
    (ro : r ≠ 8) (po : p ≠ 8) (qo : q ≠ 8) (pr : p ≠ r) (qr : q ≠ r)
    (pq : p ≠ q) :
    ¬ (Triple M 8 p r ∧ Triple M 8 q r) := by
  rintro ⟨hp, hq⟩
  exact pq (triple_unique v (Ne.symm ro) po pr qo qr
    (triple_symm23 hp) (triple_symm23 hq))

private theorem choices0 {M : Model} (base : Base M) :
    Triple M 8 0 13 ∨ Triple M 8 0 14 ∨ Triple M 8 0 15 := by
  obtain ⟨r, hr8, hrp, hd8, hdp, ht⟩ :=
    triangle M base.1 base.2.1 8 0 (by decide) (by decide)
  have hc : ∀ t : Fin 19, t ≠ 8 → t ≠ 0 → Disjoint (layout t) (layout 8) →
      Disjoint (layout t) (layout 0) → t = 13 ∨ t = 14 ∨ t = 15 := by decide
  rcases hc r hr8 hrp hd8 hdp with rfl | rfl | rfl <;> tauto

private theorem choices3 {M : Model} (base : Base M) :
    Triple M 8 3 7 ∨ Triple M 8 3 11 ∨ Triple M 8 3 14 ∨ Triple M 8 3 15 := by
  obtain ⟨r, hr8, hrp, hd8, hdp, ht⟩ :=
    triangle M base.1 base.2.1 8 3 (by decide) (by decide)
  have hc : ∀ t : Fin 19, t ≠ 8 → t ≠ 3 → Disjoint (layout t) (layout 8) →
      Disjoint (layout t) (layout 3) → t = 7 ∨ t = 11 ∨ t = 14 ∨ t = 15 := by decide
  rcases hc r hr8 hrp hd8 hdp with rfl | rfl | rfl | rfl <;> tauto

private theorem choices4 {M : Model} (base : Base M) :
    Triple M 8 4 6 ∨ Triple M 8 4 10 ∨ Triple M 8 4 14 ∨ Triple M 8 4 15 := by
  obtain ⟨r, hr8, hrp, hd8, hdp, ht⟩ :=
    triangle M base.1 base.2.1 8 4 (by decide) (by decide)
  have hc : ∀ t : Fin 19, t ≠ 8 → t ≠ 4 → Disjoint (layout t) (layout 8) →
      Disjoint (layout t) (layout 4) → t = 6 ∨ t = 10 ∨ t = 14 ∨ t = 15 := by decide
  rcases hc r hr8 hrp hd8 hdp with rfl | rfl | rfl | rfl <;> tauto

private theorem choices6 {M : Model} (base : Base M) :
    Triple M 8 6 4 ∨ Triple M 8 6 11 ∨ Triple M 8 6 13 := by
  obtain ⟨r, hr8, hrp, hd8, hdp, ht⟩ :=
    triangle M base.1 base.2.1 8 6 (by decide) (by decide)
  have hc : ∀ t : Fin 19, t ≠ 8 → t ≠ 6 → Disjoint (layout t) (layout 8) →
      Disjoint (layout t) (layout 6) → t = 4 ∨ t = 11 ∨ t = 13 := by decide
  rcases hc r hr8 hrp hd8 hdp with rfl | rfl | rfl <;> tauto

private theorem choices7 {M : Model} (base : Base M) :
    Triple M 8 7 3 ∨ Triple M 8 7 10 ∨ Triple M 8 7 13 := by
  obtain ⟨r, hr8, hrp, hd8, hdp, ht⟩ :=
    triangle M base.1 base.2.1 8 7 (by decide) (by decide)
  have hc : ∀ t : Fin 19, t ≠ 8 → t ≠ 7 → Disjoint (layout t) (layout 8) →
      Disjoint (layout t) (layout 7) → t = 3 ∨ t = 10 ∨ t = 13 := by decide
  rcases hc r hr8 hrp hd8 hdp with rfl | rfl | rfl <;> tauto

private def NoSmall (M : Model) : Prop :=
  ∀ b : Fin 37,
    (univ.filter fun p : Fin 9 => T M b (.inl ⟨p.val, by omega⟩) = true).card ≤ 2

private theorem excludesSmall {M : Model} (h : NoSmall M)
    {p q r : Fin 9} (pq : p ≠ q) (pr : p ≠ r) (qr : q ≠ r) :
    ¬ Triple M (Fin.castLE (by decide) p) (Fin.castLE (by decide) q)
      (Fin.castLE (by decide) r) := by
  rintro ⟨b, hp, hq, hr⟩
  let S := univ.filter fun t : Fin 9 => T M b (.inl ⟨t.val, by omega⟩) = true
  have hs : ({p, q, r} : Finset (Fin 9)) ⊆ S := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨mem_univ _, ‹_›⟩
  have hcard : ({p, q, r} : Finset (Fin 9)).card = 3 := by
    rw [card_insert_of_notMem, card_pair qr]
    simp [pq, pr]
  have hle := card_le_card hs
  rw [hcard] at hle
  have hb : S.card ≤ 2 := h b
  omega

private def Pattern1 (M : Model) : Prop :=
  (Triple M 8 0 13 ∧ Triple M 8 3 14 ∧ Triple M 8 4 15 ∧ Triple M 8 6 11 ∧ Triple M 8 7 10) ∨
  (Triple M 8 0 13 ∧ Triple M 8 3 15 ∧ Triple M 8 4 14 ∧ Triple M 8 6 11 ∧ Triple M 8 7 10)

private def Pattern2 (M : Model) : Prop :=
  (Triple M 8 0 14 ∧ Triple M 8 3 11 ∧ Triple M 8 4 15 ∧ Triple M 8 6 13 ∧ Triple M 8 7 10) ∨
  (Triple M 8 0 15 ∧ Triple M 8 3 11 ∧ Triple M 8 4 14 ∧ Triple M 8 6 13 ∧ Triple M 8 7 10)

private def Pattern3 (M : Model) : Prop :=
  (Triple M 8 0 14 ∧ Triple M 8 3 15 ∧ Triple M 8 4 10 ∧ Triple M 8 6 11 ∧ Triple M 8 7 13) ∨
  (Triple M 8 0 15 ∧ Triple M 8 3 14 ∧ Triple M 8 4 10 ∧ Triple M 8 6 11 ∧ Triple M 8 7 13)

def H1 : Prop :=
  ∀ M : Model, Base M → NoSmall M → Pattern1 M → False

def H2 : Prop :=
  ∀ M : Model, Base M → NoSmall M → Pattern2 M → False

def H3 : Prop :=
  ∀ M : Model, Base M → NoSmall M → Pattern3 M → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3
  rintro ⟨M, v, cols, f0, f1, f2, hsmall⟩
  have base : Base M := ⟨v, cols, f0, f1, f2⟩
  have no37 : ¬ Triple M 8 3 7 :=
    excludesSmall hsmall (p := 8) (q := 3) (r := 7) (by decide) (by decide) (by decide)
  have no46 : ¬ Triple M 8 4 6 :=
    excludesSmall hsmall (p := 8) (q := 4) (r := 6) (by decide) (by decide) (by decide)
  have c0 := choices0 base
  have c3 := (choices3 base).resolve_left no37
  have c4 := (choices4 base).resolve_left no46
  have c6 := (choices6 base).resolve_left (fun h => no46 (triple_symm23 h))
  have c7 := (choices7 base).resolve_left (fun h => no37 (triple_symm23 h))
  have clash0_3_14 : ¬ (Triple M 8 0 14 ∧ Triple M 8 3 14) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash0_3_15 : ¬ (Triple M 8 0 15 ∧ Triple M 8 3 15) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash0_4_14 : ¬ (Triple M 8 0 14 ∧ Triple M 8 4 14) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash0_4_15 : ¬ (Triple M 8 0 15 ∧ Triple M 8 4 15) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash0_6_13 : ¬ (Triple M 8 0 13 ∧ Triple M 8 6 13) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash0_7_13 : ¬ (Triple M 8 0 13 ∧ Triple M 8 7 13) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash3_4_14 : ¬ (Triple M 8 3 14 ∧ Triple M 8 4 14) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash3_4_15 : ¬ (Triple M 8 3 15 ∧ Triple M 8 4 15) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash3_6_11 : ¬ (Triple M 8 3 11 ∧ Triple M 8 6 11) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash4_7_10 : ¬ (Triple M 8 4 10 ∧ Triple M 8 7 10) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have clash6_7_13 : ¬ (Triple M 8 6 13 ∧ Triple M 8 7 13) :=
    samePartner base.1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rcases c6 with t6 | t6
  · rcases c7 with t7 | t7
    · rcases c0 with t0 | t0 | t0
      · rcases c3 with t3 | t3 | t3
        · exact (clash3_6_11 ⟨t3, t6⟩).elim
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact (clash3_4_14 ⟨t3, t4⟩).elim
          · exact h1 M base hsmall (Or.inl ⟨t0, t3, t4, t6, t7⟩)
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact h1 M base hsmall (Or.inr ⟨t0, t3, t4, t6, t7⟩)
          · exact (clash3_4_15 ⟨t3, t4⟩).elim
      · rcases c3 with t3 | t3 | t3
        · exact (clash3_6_11 ⟨t3, t6⟩).elim
        · exact (clash0_3_14 ⟨t0, t3⟩).elim
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact (clash0_4_14 ⟨t0, t4⟩).elim
          · exact (clash3_4_15 ⟨t3, t4⟩).elim
      · rcases c3 with t3 | t3 | t3
        · exact (clash3_6_11 ⟨t3, t6⟩).elim
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact (clash3_4_14 ⟨t3, t4⟩).elim
          · exact (clash0_4_15 ⟨t0, t4⟩).elim
        · exact (clash0_3_15 ⟨t0, t3⟩).elim
    · rcases c0 with t0 | t0 | t0
      · exact (clash0_7_13 ⟨t0, t7⟩).elim
      · rcases c3 with t3 | t3 | t3
        · exact (clash3_6_11 ⟨t3, t6⟩).elim
        · exact (clash0_3_14 ⟨t0, t3⟩).elim
        · rcases c4 with t4 | t4 | t4
          · exact h3 M base hsmall (Or.inl ⟨t0, t3, t4, t6, t7⟩)
          · exact (clash0_4_14 ⟨t0, t4⟩).elim
          · exact (clash3_4_15 ⟨t3, t4⟩).elim
      · rcases c3 with t3 | t3 | t3
        · exact (clash3_6_11 ⟨t3, t6⟩).elim
        · rcases c4 with t4 | t4 | t4
          · exact h3 M base hsmall (Or.inr ⟨t0, t3, t4, t6, t7⟩)
          · exact (clash3_4_14 ⟨t3, t4⟩).elim
          · exact (clash0_4_15 ⟨t0, t4⟩).elim
        · exact (clash0_3_15 ⟨t0, t3⟩).elim
  · rcases c7 with t7 | t7
    · rcases c0 with t0 | t0 | t0
      · exact (clash0_6_13 ⟨t0, t6⟩).elim
      · rcases c3 with t3 | t3 | t3
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact (clash0_4_14 ⟨t0, t4⟩).elim
          · exact h2 M base hsmall (Or.inl ⟨t0, t3, t4, t6, t7⟩)
        · exact (clash0_3_14 ⟨t0, t3⟩).elim
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact (clash0_4_14 ⟨t0, t4⟩).elim
          · exact (clash3_4_15 ⟨t3, t4⟩).elim
      · rcases c3 with t3 | t3 | t3
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact h2 M base hsmall (Or.inr ⟨t0, t3, t4, t6, t7⟩)
          · exact (clash0_4_15 ⟨t0, t4⟩).elim
        · rcases c4 with t4 | t4 | t4
          · exact (clash4_7_10 ⟨t4, t7⟩).elim
          · exact (clash3_4_14 ⟨t3, t4⟩).elim
          · exact (clash0_4_15 ⟨t0, t4⟩).elim
        · exact (clash0_3_15 ⟨t0, t3⟩).elim
    · exact (clash6_7_13 ⟨t6, t7⟩).elim

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
