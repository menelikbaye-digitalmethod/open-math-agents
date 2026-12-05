import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
import Mathlib.Data.Fintype.Fin

/-!
The three 3-secants through point 8 have two possible internal configurations.
-/

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H3
-- Credit: @denstu473

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1

open Finset
open scoped Classical

private abbrev Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
private abbrev Points := Fin 19 ⊕ Fin 92
private abbrev Model := Rows → Points → Bool

private def D (p : Fin 19) : Finset (Fin 6) :=
  (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5],
     [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset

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
      have eq := (only (.inl d) ⟨mem_A.mp ((fixed s).symm ▸ hds), mem_A.mp ((fixed t).symm ▸ hdt)⟩).trans
        (only (.inr (.inl b)) ⟨sh, ht⟩).symm
      cases eq
    exact ⟨s, sp, sq, sep p sp hits.1, sep q sq hits.2, b, hits.1, hits.2, sh⟩
  · let S := univ.filter fun s : Fin 19 => L M c (.inl s) = true
    have size : S.card = 1 := valid.2.2.2.2.2.2.1 c
    have hp : p ∈ S := mem_filter.mpr ⟨mem_univ _, hits.1⟩
    have hq : q ∈ S := mem_filter.mpr ⟨mem_univ _, hits.2⟩
    exact (neq (card_le_one.mp (by omega : S.card ≤ 1) p hp q hq)).elim

private def Layout (M : Model) : Prop :=
  (∀ p, A M (.inl p) = D p) ∧
  ∀ b : Fin 37,
    (univ.filter fun p : Fin 10 =>
      T M b (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

private lemma through {M : Model} (valid : Valid M)
    (fixed : ∀ p, A M (.inl p) = D p) (o a : Fin 19) (choices : List (Fin 19))
    (ne : o ≠ a) (apart : Disjoint (D o) (D a))
    (exhaust : ∀ b : Fin 19, b ≠ o → b ≠ a → Disjoint (D b) (D o) →
      Disjoint (D b) (D a) → b ∈ choices) :
    ∃ b ∈ choices, Triple M o a b := by
  obtain ⟨b, bo, ba, ho, ha, hit⟩ := triangle M valid fixed o a ne apart
  exact ⟨b, exhaust b bo ba ho ha, hit⟩

private lemma incompatible {M : Model} (valid : Valid M) (o a b c : Fin 19)
    (distinct : o ≠ a ∧ b ≠ o ∧ b ≠ a ∧ c ≠ o ∧ c ≠ a ∧ b ≠ c)
    (left : Triple M o a b) (right : Triple M o a c) : False := by
  obtain ⟨oa, bo, ba, co, ca, bc⟩ := distinct
  exact bc (triple_unique valid oa bo ba co ca left right)

private def Pattern1 (M : Model) : Prop :=
  (Triple M 8 5 11 ∧ Triple M 8 0 15 ∧ Triple M 8 10 16)
private def Pattern2 (M : Model) : Prop :=
  (Triple M 8 5 11 ∧ Triple M 8 0 16 ∧ Triple M 8 10 15)

private lemma patterns {M : Model} (valid : Valid M) (layout : Layout M) :
    Pattern1 M ∨ Pattern2 M := by
  have at0 : Triple M 8 0 15 ∨ Triple M 8 0 16 := by
    obtain ⟨r, mem, hit⟩ := through valid layout.1 8 0 [15, 16] (by decide) (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Or.inl (hit)
    · exact Or.inr (hit)
  have at5 : Triple M 8 5 11 := by
    obtain ⟨r, mem, hit⟩ := through valid layout.1 8 5 [11] (by decide) (by decide) (by decide)
    have eq := List.mem_singleton.mp mem
    subst r
    exact hit
  have at10 : Triple M 8 10 11 ∨ Triple M 8 10 15 ∨ Triple M 8 10 16 := by
    obtain ⟨r, mem, hit⟩ := through valid layout.1 8 10 [11, 15, 16] (by decide) (by decide) (by decide)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact Or.inl (hit)
    · exact Or.inr (Or.inl (hit))
    · exact Or.inr (Or.inr (hit))
  rcases at0 with edge0_15 | edge0_16
  · rcases at10 with edge10_11 | edge10_15 | edge10_16
    · exact (incompatible valid 8 11 5 10
        (by decide) (triple_symm23 at5) (triple_symm23 edge10_11)).elim
    · exact (incompatible valid 8 15 0 10
        (by decide) (triple_symm23 edge0_15) (triple_symm23 edge10_15)).elim
    · exact Or.inl (⟨at5, edge0_15, edge10_16⟩)
  · rcases at10 with edge10_11 | edge10_15 | edge10_16
    · exact (incompatible valid 8 11 5 10
        (by decide) (triple_symm23 at5) (triple_symm23 edge10_11)).elim
    · exact Or.inr (⟨at5, edge0_16, edge10_15⟩)
    · exact (incompatible valid 8 16 0 10
        (by decide) (triple_symm23 edge0_16) (triple_symm23 edge10_16)).elim

def H1 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern1 M

def H2 : Prop := ¬ ∃ M : Model, Valid M ∧ Layout M ∧ Pattern2 M

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H3 := by
  intro h1 h2
  change ¬ ∃ M : Model, Valid M ∧ Layout M
  rintro ⟨M, valid, layout⟩
  rcases patterns valid layout with hit | hit
  · exact h1 ⟨M, valid, layout, hit⟩
  · exact h2 ⟨M, valid, layout, hit⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H3_R1
