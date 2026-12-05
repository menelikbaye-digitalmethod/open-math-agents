import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-! The six-row covers through the distinguished secant contain one of two pairs of four-secants. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

def H1 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ¬ ∃ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
    let pivot : Fin 8 ⊕ ↥C := .inr b
    ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)),
    let group (i j : Fin 8) : Prop :=
      ∃ t ∈ F, t.card = 6 ∧ pivot ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t
    (F.filter (fun t => t.card = 6)).card = 12 ∧
    (F.filter (fun t => t.card = 7)).card = 32 ∧
    (F.filter (fun t => t.card = 8)).card = 5 ∧
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ pivot ∈ t)) ∧
    (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
    (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
      ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
    (group 2 3 ∧ group 6 7)

def H2 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ¬ ∃ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
    let pivot : Fin 8 ⊕ ↥C := .inr b
    ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)),
    let group (i j : Fin 8) : Prop :=
      ∃ t ∈ F, t.card = 6 ∧ pivot ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t
    (F.filter (fun t => t.card = 6)).card = 12 ∧
    (F.filter (fun t => t.card = 7)).card = 32 ∧
    (F.filter (fun t => t.card = 8)).card = 5 ∧
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ pivot ∈ t)) ∧
    (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
    (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
      ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
    (group 2 3 ∧ ¬ group 6 7)

def H3 : Prop :=
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ¬ ∃ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} ∧
    let pivot : Fin 8 ⊕ ↥C := .inr b
    ∃ F : Finset (Finset (Fin 8 ⊕ ↥C)),
    let group (i j : Fin 8) : Prop :=
      ∃ t ∈ F, t.card = 6 ∧ pivot ∈ t ∧ Sum.inl i ∈ t ∧ Sum.inl j ∈ t
    (F.filter (fun t => t.card = 6)).card = 12 ∧
    (F.filter (fun t => t.card = 7)).card = 32 ∧
    (F.filter (fun t => t.card = 8)).card = 5 ∧
    (∀ t ∈ F, t.card = 6 ∨ t.card = 7 ∨ (t.card = 8 ∧ pivot ∈ t)) ∧
    (∀ t ∈ F, ∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) ∧
    (∀ t ∈ F, ∀ u ∈ F, t ≠ u → ∀ l ∈ t, ∀ m ∈ t, l ∈ u → m ∈ u → l = m) ∧
    (∀ a l, Sum.inl a ≠ l → Disjoint (star a) (row l) →
      ∃! t, t ∈ F ∧ Sum.inl a ∈ t ∧ l ∈ t) ∧
    (¬ group 2 3 ∧ group 6 7)

lemma card_biUnion_of_exact_cover {α β : Type*} [DecidableEq β] {s : Finset β} {t : Finset α}
    (row : α → Finset β) (small : ∀ l ∈ t, row l ⊆ s)
    (cover : ∀ p ∈ s, ∃! l, l ∈ t ∧ p ∈ row l) :
    ∑ l ∈ t, (row l).card = s.card := by
  classical
  have union : t.biUnion row = s := by
    ext p
    constructor
    · intro hp
      obtain ⟨l, hl, hm⟩ := mem_biUnion.mp hp
      exact small l hl hm
    · intro hp
      obtain ⟨l, ⟨hl, hm⟩, _⟩ := cover p hp
      exact mem_biUnion.mpr ⟨l, hl, hm⟩
  rw [← union]
  exact (Finset.card_biUnion fun l hl m hm hne => disjoint_left.mpr fun p hp hq =>
    hne ((cover p (small l hl hp)).unique ⟨hl, hp⟩ ⟨hm, hq⟩)).symm

lemma two_heavy_rows {α β : Type*} [DecidableEq β] {s : Finset β} {t : Finset α}
    (row : α → Finset β) (heavy : α → Bool)
    (hS : s.card = 16) (ht : t.card = 6)
    (sizes : ∀ l ∈ t, (row l).card = 2 + (if heavy l then 2 else 0))
    (small : ∀ l ∈ t, row l ⊆ s)
    (cover : ∀ p ∈ s, ∃! l, l ∈ t ∧ p ∈ row l) :
    (t.filter fun l => heavy l = true).card = 2 := by
  have h := card_biUnion_of_exact_cover row small cover
  rw [hS] at h
  have htally := Finset.sum_congr (s₁ := t) rfl sizes
  rw [h, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ht, ← Finset.sum_filter] at htally
  simp only [Finset.sum_const, nsmul_eq_mul] at htally
  change 16 = 6 * 2 + (t.filter fun l => heavy l = true).card * 2 at htally
  omega

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private lemma pivot_pair :
  let Q := {e : Fin 8 × Fin 8 // e.1 < e.2}
  let P := (Q ⊕ (Fin 8 × Fin 4)) ⊕ Fin 51
  let pt (i j : Fin 8) (h : i < j) : P := .inl (.inl ⟨(i,j),h⟩)
  let S := ((univ : Finset Q).filter (fun e =>
    (0xfc02187 : ℕ).testBit (e.1.1.val*(15-e.1.1.val)/2+e.1.2.val-e.1.1.val-1) = false)).image
    (fun e => (Sum.inl (Sum.inl e) : P))
  let star (a : Fin 8) := S.filter (fun p => Sum.elim (Sum.elim
    (fun e : Q => decide (a = e.1.1 ∨ a = e.1.2))
    (fun t : Fin 8 × Fin 4 => decide (a = t.1))) (fun _ => false) p = true)
  let C := S.powersetCard 2 \ (univ : Finset (Fin 8)).biUnion (fun a => (star a).powersetCard 2)
  let row : Fin 8 ⊕ ↥C → Finset P := Sum.elim star Subtype.val
  ∀ b : ↥C, b.val = {pt 0 4 (by decide), pt 1 5 (by decide)} →
  ∀ t : Finset (Fin 8 ⊕ ↥C), t.card = 6 → Sum.inr b ∈ t →
    (∀ s ∈ S, ∃! l, l ∈ t ∧ s ∈ row l) →
    (Sum.inl 2 ∈ t ∧ Sum.inl 3 ∈ t) ∨ (Sum.inl 6 ∈ t ∧ Sum.inl 7 ∈ t) := by
  intro Q P pt S star C row b hb t ht hp cover
  have sCard : S.card = 16 := by decide
  have starsCard : ∀ a, (star a).card = 4 := by decide
  have pairTypes : ∀ a c : Fin 8, a ≠ c →
      (star a ∩ {pt 0 4 (by decide), pt 1 5 (by decide)}).card = 0 →
      (star c ∩ {pt 0 4 (by decide), pt 1 5 (by decide)}).card = 0 →
      (star a ∩ star c).card = 0 →
      (a = 2 ∧ c = 3) ∨ (a = 3 ∧ c = 2) ∨ (a = 6 ∧ c = 7) ∨ (a = 7 ∧ c = 6) := by decide
  classical
  have subset (l : Fin 8 ⊕ ↥C) : row l ⊆ S := by
    rcases l with a | x
    · exact Finset.filter_subset _ _
    · exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp x.property).1).1
  have no_overlap (l m : Fin 8 ⊕ ↥C) (hl : l ∈ t) (hm : m ∈ t) (hne : l ≠ m) :
      Disjoint (row l) (row m) := by
    apply Finset.disjoint_left.mpr
    intro p hlp hmp
    exact hne ((cover p (subset l hlp)).unique ⟨hl, hlp⟩ ⟨hm, hmp⟩)
  let heavy : Fin 8 ⊕ ↥C → Bool := Sum.elim (fun _ => true) (fun _ => false)
  have sizes : ∀ l ∈ t, (row l).card = 2 + (if heavy l then 2 else 0) := by
    intro l _
    rcases l with a | x
    · exact starsCard a
    · exact (Finset.mem_powersetCard.mp (Finset.mem_sdiff.mp x.property).1).2
  have two := two_heavy_rows row heavy sCard ht sizes (fun l _ => subset l) cover
  obtain ⟨l, hl, m, hm, hne⟩ := Finset.one_lt_card.mp (show 1 < (t.filter fun l => heavy l = true).card by omega)
  obtain ⟨hlt, hlh⟩ := Finset.mem_filter.mp hl
  obtain ⟨hmt, hmh⟩ := Finset.mem_filter.mp hm
  rcases l with a | l
  · rcases m with c | m
    · have dAc : Disjoint (star a) (star c) := no_overlap _ _ hlt hmt hne
      have dAp : Disjoint (star a) b.val := no_overlap (.inl a) (.inr b) hlt hp (by simp)
      have dCp : Disjoint (star c) b.val := no_overlap (.inl c) (.inr b) hmt hp (by simp)
      rw [hb] at dAp dCp
      rcases pairTypes a c (fun eq => hne (congrArg Sum.inl eq))
        (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp dAp))
        (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp dCp))
        (Finset.card_eq_zero.mpr (Finset.disjoint_iff_inter_eq_empty.mp dAc)) with h | h | h | h
      · exact Or.inl ⟨h.1 ▸ hlt, h.2 ▸ hmt⟩
      · exact Or.inl ⟨h.2 ▸ hmt, h.1 ▸ hlt⟩
      · exact Or.inr ⟨h.1 ▸ hlt, h.2 ▸ hmt⟩
      · exact Or.inr ⟨h.2 ▸ hmt, h.1 ▸ hlt⟩
    · cases hmh
  · cases hlh

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro excludeBoth excludeLeft excludeRight
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1
  dsimp only
  rintro ⟨b, hb, F, n6, n7, n8, sizes, cover, inter, joins, t, ht, ht6, hp⟩
  let group (i j : Fin 8) : Prop :=
    ∃ u ∈ F, u.card = 6 ∧ Sum.inr b ∈ u ∧ Sum.inl i ∈ u ∧ Sum.inl j ∈ u
  have oneGroup : group 2 3 ∨ group 6 7 := by
    rcases pivot_pair b hb t ht6 hp (cover t ht) with h | h
    · exact Or.inl ⟨t, ht, ht6, hp, h.1, h.2⟩
    · exact Or.inr ⟨t, ht, ht6, hp, h.1, h.2⟩
  by_cases left : group 2 3
  · by_cases right : group 6 7
    · exact excludeBoth ⟨b, hb, F, n6, n7, n8, sizes, cover, inter, joins, left, right⟩
    · exact excludeLeft ⟨b, hb, F, n6, n7, n8, sizes, cover, inter, joins, left, right⟩
  · exact excludeRight ⟨b, hb, F, n6, n7, n8, sizes, cover, inter, joins, left, oneGroup.resolve_left left⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
