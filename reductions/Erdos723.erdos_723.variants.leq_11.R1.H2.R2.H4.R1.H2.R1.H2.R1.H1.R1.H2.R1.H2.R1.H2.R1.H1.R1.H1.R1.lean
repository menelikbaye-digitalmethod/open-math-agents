import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Classify the 3-secant through points 8 and 6. The third point is
4, 11, or 13. In each case, uniqueness also restricts the 3-secants
through the pairs (8, 0) and (8, 4).
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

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

def H1 : Prop :=
  ∀ M : Model, Base M → Triple M 3 7 8 → Triple M 8 6 4 → (Triple M 8 0 13 ∨ Triple M 8 0 14 ∨ Triple M 8 0 15) → False

def H2 : Prop :=
  ∀ M : Model, Base M → Triple M 3 7 8 → Triple M 8 6 11 → (Triple M 8 4 10 ∨ Triple M 8 4 14 ∨ Triple M 8 4 15) → False

def H3 : Prop :=
  ∀ M : Model, Base M → Triple M 3 7 8 → Triple M 8 6 13 → (Triple M 8 0 14 ∨ Triple M 8 0 15) →
    (Triple M 8 4 10 ∨ Triple M 8 4 14 ∨ Triple M 8 4 15) → False

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 h3
  rintro ⟨M, v, cols, f0, f1, f2, f3⟩
  have base : Base M := ⟨v, cols, f0, f1, f2⟩
  have c0 := choices0 base
  have c4 := choices4 base
  have c6 := choices6 base
  have share13 : ¬ (Triple M 8 0 13 ∧ Triple M 8 6 13) :=
    samePartner v (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have other4 (r : Fin 19) (hr8 : r ≠ 8) (hr6 : r ≠ 6) (hr4 : r ≠ 4)
      (h : Triple M 8 6 r) : Triple M 8 4 10 ∨ Triple M 8 4 14 ∨ Triple M 8 4 15 := by
    rcases c4 with bad | good
    · exact (hr4 (triple_unique v (by decide) hr8 hr6 (by decide) (by decide)
        h (triple_symm23 bad))).elim
    · exact good
  rcases c6 with a | b | c
  · exact h1 M base f3 a c0
  · exact h2 M base f3 b (other4 11 (by decide) (by decide) (by decide) b)
  · have c0' : Triple M 8 0 14 ∨ Triple M 8 0 15 := by
      rcases c0 with bad | good
      · exact (share13 ⟨bad, c⟩).elim
      · exact good
    exact h3 M base f3 c c0' (other4 13 (by decide) (by decide) (by decide) c)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
