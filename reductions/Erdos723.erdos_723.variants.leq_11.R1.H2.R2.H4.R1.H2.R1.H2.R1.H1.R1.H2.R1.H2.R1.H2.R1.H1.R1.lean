import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Equiv.Basic

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1
-- Credit: @prestoncoleman96

/-!
Symmetry-reduced split of layout 1 (`excludesLayout 1`) with forced medium lines through point 9.

In layout 1:
1. Point 9 has heavy-line column `{3, 4, 5}`. The unique medium lines joining point 9 to points
   0 (`{0, 1}`), 1 (`{0, 2}`), and 2 (`{1, 2}`) have their third point in `Fin 19` uniquely
   forced to be 12 (`{2}`), 11 (`{1}`), and 10 (`{0}`), respectively.
2. Among the nine weight-two points (`Fin 9`), the only pairwise-disjoint triples are `{3, 7, 8}`
   and `{4, 6, 8}`.
3. Swapping heavy lines `0 ↔ 1` together with point pairs `(1, 2)`, `(3, 4)`, `(6, 7)`, `(10, 11)`
   is an automorphism of `Valid` and layout 1 carrying `{4, 6, 8}` to `{3, 7, 8}`.

This reduces `excludesLayout 1` to two clean cases, both carrying the three forced lines through
point 9: `H1` (a medium line contains `{3, 7, 8}`) and `H2` (every medium line meets `Fin 9` in
at most two points).
-/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1

open Finset

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
lemma layout1_triples :
    let layout : Fin 19 → Finset (Fin 6) := fun p =>
      (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5],
        [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
    ∀ s : Finset (Fin 9),
      (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        Disjoint (layout ⟨p.val, by omega⟩) (layout ⟨q.val, by omega⟩)) →
      3 ≤ s.card → s = {3, 7, 8} ∨ s = {4, 6, 8} := by
  decide

lemma forced_third_09 :
    let layout : Fin 19 → Finset (Fin 6) := fun p =>
      (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5],
        [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
    ∀ q : Fin 19, Disjoint (layout q) (layout 0) → Disjoint (layout q) (layout 9) → q = 12 := by
  decide

lemma forced_third_19 :
    let layout : Fin 19 → Finset (Fin 6) := fun p =>
      (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5],
        [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
    ∀ q : Fin 19, Disjoint (layout q) (layout 1) → Disjoint (layout q) (layout 9) → q = 11 := by
  decide

lemma forced_third_29 :
    let layout : Fin 19 → Finset (Fin 6) := fun p =>
      (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5],
        [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
    ∀ q : Fin 19, Disjoint (layout q) (layout 2) → Disjoint (layout q) (layout 9) → q = 10 := by
  decide

lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (P : β → Prop) [DecidablePred P] [DecidablePred (fun x => P (e x))] :
    (univ.filter (fun x => P (e x))).card = (univ.filter P).card := by
  refine Finset.card_bij (fun x _ => e x) ?_ ?_ ?_
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
  · intro x _ y _ hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, mem_filter.mpr ⟨mem_univ _, ?_⟩, e.apply_symm_apply y⟩
    simpa [e.apply_symm_apply] using (mem_filter.mp hy).2

lemma swap01_layout :
    let layout : Fin 19 → Finset (Fin 6) := fun p =>
      (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5],
        [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
    let σA : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1
    let σP : Equiv.Perm (Fin 19) :=
      Equiv.swap (1 : Fin 19) 2 * Equiv.swap 3 4 * Equiv.swap 6 7 * Equiv.swap 10 11
    ∀ p : Fin 19, ∀ a : Fin 6, σA a ∈ layout (σP p) ↔ a ∈ layout p := by
  decide

lemma medium_disjoint_cols
    {M : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool}
    (huniqL : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (b : Fin 37) {p q : Fin 19} (hpq : p ≠ q)
    (hp : M (.inr (.inl b)) (.inl p) = true) (hq : M (.inr (.inl b)) (.inl q) = true) :
    Disjoint (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true)
      (univ.filter fun a : Fin 6 => M (.inl a) (.inl q) = true) := by
  rw [Finset.disjoint_left]
  intro a hap haq
  have hpM : M (.inl a) (.inl p) = true := (mem_filter.mp hap).2
  have hqM : M (.inl a) (.inl q) = true := (mem_filter.mp haq).2
  obtain ⟨x, _, hu⟩ := huniqL (.inl a) (.inr (.inl b)) (by simp)
  have heq := (hu _ ⟨hpM, hp⟩).trans (hu _ ⟨hqM, hq⟩).symm
  exact hpq (Sum.inl.inj heq)

lemma forced_medium_line
    {M : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool}
    (huniqL : ∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true)
    (huniqP : ∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true)
    (hB3 : ∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3)
    (hC1 : ∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1)
    {layout : Fin 19 → Finset (Fin 6)}
    (hCols : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = layout p)
    {p₁ p₂ r : Fin 19} (h12 : p₁ ≠ p₂)
    (hdisj : Disjoint (layout p₁) (layout p₂))
    (hforce : ∀ q : Fin 19, Disjoint (layout q) (layout p₁) → Disjoint (layout q) (layout p₂) → q = r) :
    ∃ b : Fin 37, M (.inr (.inl b)) (.inl p₁) = true ∧
      M (.inr (.inl b)) (.inl p₂) = true ∧ M (.inr (.inl b)) (.inl r) = true := by
  obtain ⟨l, ⟨hl1, hl2⟩, _⟩ := huniqP (.inl p₁) (.inl p₂) (by intro h; exact h12 (Sum.inl.inj h))
  rcases l with a | b | c
  · exfalso
    have ha1 : a ∈ layout p₁ := by rw [← hCols p₁]; exact mem_filter.mpr ⟨mem_univ _, hl1⟩
    have ha2 : a ∈ layout p₂ := by rw [← hCols p₂]; exact mem_filter.mpr ⟨mem_univ _, hl2⟩
    exact Finset.disjoint_left.mp hdisj ha1 ha2
  · have hsub : ({p₁, p₂} : Finset (Fin 19)) ⊆
        univ.filter (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hl1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hl2⟩
    have hcard2 : ({p₁, p₂} : Finset (Fin 19)).card = 2 := Finset.card_pair h12
    have hdiff : ((univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) \ {p₁, p₂}).Nonempty := by
      apply Finset.card_pos.mp
      rw [Finset.card_sdiff_of_subset hsub, hB3 b, hcard2]
      omega
    obtain ⟨q, hq⟩ := hdiff
    obtain ⟨hqM, hqnot⟩ := mem_sdiff.mp hq
    have hqtrue : M (.inr (.inl b)) (.inl q) = true := (mem_filter.mp hqM).2
    have hq1 : q ≠ p₁ := fun h => hqnot (by simp [h])
    have hq2 : q ≠ p₂ := fun h => hqnot (by simp [h])
    have hd1 : Disjoint (layout q) (layout p₁) := by
      rw [← hCols q, ← hCols p₁]
      exact medium_disjoint_cols huniqL b hq1 hqtrue hl1
    have hd2 : Disjoint (layout q) (layout p₂) := by
      rw [← hCols q, ← hCols p₂]
      exact medium_disjoint_cols huniqL b hq2 hqtrue hl2
    have hqr : q = r := hforce q hd1 hd2
    subst hqr
    exact ⟨b, hl1, hl2, hqtrue⟩
  · exfalso
    have hsub : ({p₁, p₂} : Finset (Fin 19)) ⊆
        univ.filter (fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true) := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact mem_filter.mpr ⟨mem_univ _, hl1⟩
      · exact mem_filter.mpr ⟨mem_univ _, hl2⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_pair h12, hC1 c] at hle
    omega

def H1 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let L : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0,1],[0,2],[1,2],[0,3],[1,3],[2,3],[0,4],[1,4],[2,5],[3,4,5],[0],[1],[2],[3],[4],[4],[5],[5],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let V : (R → P → Bool) → Prop := fun M =>
    let A (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ M : R → P → Bool, V M ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = L p) ∧
    (∃ b : Fin 37, M (.inr (.inl b)) (.inl 0) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 12) = true) ∧
    (∃ b : Fin 37, M (.inr (.inl b)) (.inl 1) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 11) = true) ∧
    (∃ b : Fin 37, M (.inr (.inl b)) (.inl 2) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 10) = true) ∧
    ∃ b : Fin 37, M (.inr (.inl b)) (.inl 3) = true ∧ M (.inr (.inl b)) (.inl 7) = true ∧ M (.inr (.inl b)) (.inl 8) = true

def H2 : Prop :=
  let R := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let P := Fin 19 ⊕ Fin 92
  let L : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0,1],[0,2],[1,2],[0,3],[1,3],[2,3],[0,4],[1,4],[2,5],[3,4,5],[0],[1],[2],[3],[4],[4],[5],[5],[5]] : List (List (Fin 6)))[p.val]!).toFinset
  let V : (R → P → Bool) → Prop := fun M =>
    let A (p : P) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (p : P) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ M : R → P → Bool, V M ∧
    (∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = L p) ∧
    (∃ b : Fin 37, M (.inr (.inl b)) (.inl 0) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 12) = true) ∧
    (∃ b : Fin 37, M (.inr (.inl b)) (.inl 1) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 11) = true) ∧
    (∃ b : Fin 37, M (.inr (.inl b)) (.inl 2) = true ∧ M (.inr (.inl b)) (.inl 9) = true ∧ M (.inr (.inl b)) (.inl 10) = true) ∧
    ∀ b : Fin 37, (univ.filter fun p : Fin 9 => M (.inr (.inl b)) (.inl ⟨p.val, by omega⟩) = true).card ≤ 2

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 w
  rcases w with ⟨M, hValid, hCols⟩
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 5], [3, 4, 5],
      [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  have hCols' : ∀ p : Fin 19, (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = layout p := by
    intro p
    exact hCols p
  have getForced : ∀ (N : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool),
      ((∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
       (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
       (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
       (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
       (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
       (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
       (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
       (∀ p : Fin 19, (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inl p) = true).card +
         2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true).card = 9) ∧
       (∀ p : Fin 92, (univ.filter fun b : Fin 37 => N (.inr (.inl b)) (.inr p) = true).card +
         2 * (univ.filter fun a : Fin 6 => N (.inl a) (.inr p) = true).card = 4)) →
      (∀ p : Fin 19, (univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true) = layout p) →
      (∃ b0 : Fin 37,
        N (.inr (.inl b0)) (.inl 0) = true ∧
        N (.inr (.inl b0)) (.inl 9) = true ∧
        N (.inr (.inl b0)) (.inl 12) = true) ∧
      (∃ b1 : Fin 37,
        N (.inr (.inl b1)) (.inl 1) = true ∧
        N (.inr (.inl b1)) (.inl 9) = true ∧
        N (.inr (.inl b1)) (.inl 11) = true) ∧
      (∃ b2 : Fin 37,
        N (.inr (.inl b2)) (.inl 2) = true ∧
        N (.inr (.inl b2)) (.inl 9) = true ∧
        N (.inr (.inl b2)) (.inl 10) = true) := by
    intro N hVN hCN
    refine ⟨?_, ?_, ?_⟩
    · exact forced_medium_line hVN.2.2.1 hVN.2.2.2.1 hVN.2.2.2.2.2.1 hVN.2.2.2.2.2.2.1 hCN
        (by decide) (by decide) forced_third_09
    · exact forced_medium_line hVN.2.2.1 hVN.2.2.2.1 hVN.2.2.2.2.2.1 hVN.2.2.2.2.2.2.1 hCN
        (by decide) (by decide) forced_third_19
    · exact forced_medium_line hVN.2.2.1 hVN.2.2.2.1 hVN.2.2.2.2.2.1 hVN.2.2.2.2.2.2.1 hCN
        (by decide) (by decide) forced_third_29
  by_cases low : ∀ b : Fin 37,
      (univ.filter fun p : Fin 9 =>
        M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2
  · obtain ⟨hb0, hb1, hb2⟩ := getForced M hValid hCols'
    exact h2 ⟨M, hValid, hCols', hb0, hb1, hb2, low⟩
  · push Not at low
    obtain ⟨b, hb⟩ := low
    let s : Finset (Fin 9) := univ.filter fun p : Fin 9 =>
      M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true
    have hs : 3 ≤ s.card := by dsimp only [s]; omega
    have compat : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        Disjoint (layout ⟨p.val, by omega⟩) (layout ⟨q.val, by omega⟩) := by
      intro p hp q hq hpq
      rw [← hCols' ⟨p.val, by omega⟩, ← hCols' ⟨q.val, by omega⟩]
      exact medium_disjoint_cols hValid.2.2.1 b
        (fun h => hpq (Fin.ext (congrArg (fun x : Fin 19 => x.val) h)))
        (mem_filter.mp hp).2 (mem_filter.mp hq).2
    rcases layout1_triples s compat hs with hcase | hcase
    · obtain ⟨hb0, hb1, hb2⟩ := getForced M hValid hCols'
      have hm3 : (3 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm7 : (7 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm8 : (8 : Fin 9) ∈ s := by rw [hcase]; decide
      exact h1 ⟨M, hValid, hCols', hb0, hb1, hb2, b,
        (mem_filter.mp hm3).2, (mem_filter.mp hm7).2, (mem_filter.mp hm8).2⟩
    · let σA : Equiv.Perm (Fin 6) := Equiv.swap (0 : Fin 6) 1
      let σP : Equiv.Perm (Fin 19) :=
        Equiv.swap (1 : Fin 19) 2 * Equiv.swap 3 4 * Equiv.swap 6 7 * Equiv.swap 10 11
      let eR : Equiv.Perm (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) := Equiv.sumCongr σA (Equiv.refl _)
      let eP : Equiv.Perm (Fin 19 ⊕ Fin 92) := Equiv.sumCongr σP (Equiv.refl _)
      let M' : (Fin 6 ⊕ (Fin 37 ⊕ Fin 68)) → (Fin 19 ⊕ Fin 92) → Bool :=
        fun l p => M (eR l) (eP p)
      have hValid' :
          (∀ l, (univ.filter fun p => M' l p = true).card = 11) ∧
          (∀ p, (univ.filter fun l => M' l p = true).card = 11) ∧
          (∀ l m, l ≠ m → ∃! p, M' l p = true ∧ M' m p = true) ∧
          (∀ p q, p ≠ q → ∃! l, M' l p = true ∧ M' l q = true) ∧
          (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M' (.inl a) (.inl p) = true).card = 5) ∧
          (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M' (.inr (.inl b)) (.inl p) = true).card = 3) ∧
          (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M' (.inr (.inr c)) (.inl p) = true).card = 1) ∧
          (∀ p : Fin 19, (univ.filter fun b : Fin 37 => M' (.inr (.inl b)) (.inl p) = true).card +
            2 * (univ.filter fun a : Fin 6 => M' (.inl a) (.inl p) = true).card = 9) ∧
          (∀ p : Fin 92, (univ.filter fun b : Fin 37 => M' (.inr (.inl b)) (.inr p) = true).card +
            2 * (univ.filter fun a : Fin 6 => M' (.inl a) (.inr p) = true).card = 4) := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · intro l
          rw [show (univ.filter fun p => M' l p = true).card =
            (univ.filter fun p => M (eR l) p = true).card from
            card_filter_equiv eP (fun p => M (eR l) p = true)]
          exact hValid.1 (eR l)
        · intro p
          rw [show (univ.filter fun l => M' l p = true).card =
            (univ.filter fun l => M l (eP p) = true).card from
            card_filter_equiv eR (fun l => M l (eP p) = true)]
          exact hValid.2.1 (eP p)
        · intro l m hlm
          exact eP.existsUnique_congr (fun _ => Iff.rfl) |>.mpr
            (hValid.2.2.1 (eR l) (eR m) (fun h => hlm (eR.injective h)))
        · intro p q hpq
          exact eR.existsUnique_congr (fun _ => Iff.rfl) |>.mpr
            (hValid.2.2.2.1 (eP p) (eP q) (fun h => hpq (eP.injective h)))
        · intro a
          rw [show (univ.filter fun p : Fin 19 => M' (.inl a) (.inl p) = true).card =
            (univ.filter fun p : Fin 19 => M (.inl (σA a)) (.inl p) = true).card from
            card_filter_equiv σP (fun p : Fin 19 => M (.inl (σA a)) (.inl p) = true)]
          exact hValid.2.2.2.2.1 (σA a)
        · intro b'
          rw [show (univ.filter fun p : Fin 19 => M' (.inr (.inl b')) (.inl p) = true).card =
            (univ.filter fun p : Fin 19 => M (.inr (.inl b')) (.inl p) = true).card from
            card_filter_equiv σP (fun p : Fin 19 => M (.inr (.inl b')) (.inl p) = true)]
          exact hValid.2.2.2.2.2.1 b'
        · intro c
          rw [show (univ.filter fun p : Fin 19 => M' (.inr (.inr c)) (.inl p) = true).card =
            (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card from
            card_filter_equiv σP (fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true)]
          exact hValid.2.2.2.2.2.2.1 c
        · intro p
          have hA : (univ.filter fun a : Fin 6 => M' (.inl a) (.inl p) = true).card =
              (univ.filter fun a : Fin 6 => M (.inl a) (.inl (σP p)) = true).card :=
            card_filter_equiv σA (fun a : Fin 6 => M (.inl a) (.inl (σP p)) = true)
          rw [hA]
          exact hValid.2.2.2.2.2.2.2.1 (σP p)
        · intro p
          have hA : (univ.filter fun a : Fin 6 => M' (.inl a) (.inr p) = true).card =
              (univ.filter fun a : Fin 6 => M (.inl a) (.inr p) = true).card :=
            card_filter_equiv σA (fun a : Fin 6 => M (.inl a) (.inr p) = true)
          rw [hA]
          exact hValid.2.2.2.2.2.2.2.2 p
      have hColsM' : ∀ p : Fin 19,
          (univ.filter fun a : Fin 6 => M' (.inl a) (.inl p) = true) = layout p := by
        intro p
        ext a
        simp only [mem_filter, mem_univ, true_and, M', eR, eP, Equiv.sumCongr_apply, Sum.map_inl]
        have h1 : M (.inl (σA a)) (.inl (σP p)) = true ↔ σA a ∈ layout (σP p) := by
          rw [← hCols' (σP p)]
          simp
        exact h1.trans (swap01_layout p a)
      obtain ⟨hb0, hb1, hb2⟩ := getForced M' hValid' hColsM'
      have hm4 : (4 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm6 : (6 : Fin 9) ∈ s := by rw [hcase]; decide
      have hm8 : (8 : Fin 9) ∈ s := by rw [hcase]; decide
      have hσ3 : σP (3 : Fin 19) = 4 := by decide
      have hσ7 : σP (7 : Fin 19) = 6 := by decide
      have hσ8 : σP (8 : Fin 19) = 8 := by decide
      refine h1 ⟨M', hValid', hColsM', hb0, hb1, hb2, b, ?_, ?_, ?_⟩
      · simpa [M', eR, eP, hσ3] using (mem_filter.mp hm4).2
      · simpa [M', eR, eP, hσ7] using (mem_filter.mp hm6).2
      · simpa [M', eR, eP, hσ8] using (mem_filter.mp hm8).2

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1
