import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1
import Mathlib.Data.Fintype.Powerset

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.R1.H2

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5], [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun M p =>
    univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun M =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ (∀ p : Fin 19, column M p = layout p) ∧
    (∀ b : Fin 37,
      (univ.filter fun p : Fin 9 =>
        M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2) ∧
    ∃ b : Fin 37,
      M (.inr (.inl b)) (.inl (9 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (0 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (14 : Fin 19)) = true

def H2 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5], [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun M p =>
    univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun M =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => M (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => M (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => M l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, M l p = true ∧ M m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, M l p = true ∧ M l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => M (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ (∀ p : Fin 19, column M p = layout p) ∧
    (∀ b : Fin 37,
      (univ.filter fun p : Fin 9 =>
        M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2) ∧
    ∃ b : Fin 37,
      M (.inr (.inl b)) (.inl (9 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (0 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (15 : Fin 19)) = true

def H3 : Prop :=
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5], [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  ∀ p : Fin 19,
    Disjoint (layout p) (layout (9 : Fin 19)) →
    Disjoint (layout p) (layout (0 : Fin 19)) →
    p = (14 : Fin 19) ∨ p = (15 : Fin 19)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 h3
  rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1.H2]
  intro w
  rcases w with ⟨M, hValid, hCols, hlow⟩
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [3, 4], [1, 5], [2, 3, 5], [0], [1], [2], [3], [4], [4], [5], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  obtain ⟨l, hl, huniq⟩ := hValid.2.2.2.1 (.inl (9 : Fin 19)) (.inl (0 : Fin 19)) (by simp)
  have hdisj90 : Disjoint (layout (9 : Fin 19)) (layout (0 : Fin 19)) := by
    dsimp only [layout]
    decide
  rcases l with a | bc
  · have ha9 : a ∈ layout (9 : Fin 19) := by
      have hc := hCols (9 : Fin 19)
      change (univ.filter fun a : Fin 6 => M (.inl a) (.inl (9 : Fin 19)) = true) = _ at hc
      have hm : a ∈ univ.filter (fun a : Fin 6 => M (.inl a) (.inl (9 : Fin 19)) = true) := by
        simp [hl.1]
      rw [hc] at hm
      simpa [layout] using hm
    have ha0 : a ∈ layout (0 : Fin 19) := by
      have hc := hCols (0 : Fin 19)
      change (univ.filter fun a : Fin 6 => M (.inl a) (.inl (0 : Fin 19)) = true) = _ at hc
      have hm : a ∈ univ.filter (fun a : Fin 6 => M (.inl a) (.inl (0 : Fin 19)) = true) := by
        simp [hl.2]
      rw [hc] at hm
      simpa [layout] using hm
    exact (Finset.disjoint_left.mp hdisj90 ha9 ha0).elim
  rcases bc with b | c
  · have hgt : (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card = 3 :=
      hValid.2.2.2.2.2.1 b
    have hex : ∃ x : Fin 19,
        x ∈ univ.filter (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) ∧
        x ≠ (9 : Fin 19) ∧ x ≠ (0 : Fin 19) := by
      by_contra hnone
      have hsub : univ.filter (fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true) ⊆
          ({(9 : Fin 19), (0 : Fin 19)} : Finset (Fin 19)) := by
        intro x hx
        by_cases hx9 : x = (9 : Fin 19)
        · simp [hx9]
        · have hx0 : x = (0 : Fin 19) := by
            by_contra hx0
            exact hnone ⟨x, hx, hx9, hx0⟩
          simp [hx0]
      have hc2 : (univ.filter fun p : Fin 19 => M (.inr (.inl b)) (.inl p) = true).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub) (by decide)
      rw [hgt] at hc2
      omega
    obtain ⟨x, hxmem, hxne9, hxne0⟩ := hex
    have hxBool : M (.inr (.inl b)) (.inl x) = true := (Finset.mem_filter.mp hxmem).2
    have colOf (p : Fin 19) (a : Fin 6)
        (ha : a ∈ layout p) : M (.inl a) (.inl p) = true := by
      have hc := hCols p
      change (univ.filter fun a : Fin 6 => M (.inl a) (.inl p) = true) = _ at hc
      have hm : a ∈ univ.filter (fun a : Fin 6 => M (.inl a) (.inl p) = true) := by
        rw [hc]
        simpa [layout] using ha
      exact (Finset.mem_filter.mp hm).2
    obtain ⟨_, _, huniq9x⟩ := hValid.2.2.2.1 (.inl (9 : Fin 19)) (.inl x) (by
      intro heq
      exact hxne9 ((Sum.inl.inj heq).symm))
    have hdx9 : Disjoint (layout x) (layout (9 : Fin 19)) := by
      apply Finset.disjoint_left.mpr
      intro a hax ha9
      have hp : M (.inl a) (.inl x) = true := colOf x a hax
      have hq : M (.inl a) (.inl (9 : Fin 19)) = true := colOf 9 a ha9
      have heq := (huniq9x (.inl a) ⟨hq, hp⟩).trans
        (huniq9x (.inr (.inl b)) ⟨hl.1, hxBool⟩).symm
      cases heq
    obtain ⟨_, _, huniq0x⟩ := hValid.2.2.2.1 (.inl (0 : Fin 19)) (.inl x) (by
      intro heq
      exact hxne0 ((Sum.inl.inj heq).symm))
    have hdx0 : Disjoint (layout x) (layout (0 : Fin 19)) := by
      apply Finset.disjoint_left.mpr
      intro a hax ha0
      have hp : M (.inl a) (.inl x) = true := colOf x a hax
      have hq : M (.inl a) (.inl (0 : Fin 19)) = true := colOf 0 a ha0
      have heq := (huniq0x (.inl a) ⟨hq, hp⟩).trans
        (huniq0x (.inr (.inl b)) ⟨hl.2, hxBool⟩).symm
      cases heq
    rw [H3] at h3
    rcases h3 x hdx9 hdx0 with hx14 | hx15
    · rw [H1] at h1
      apply h1
      refine ⟨M, hValid, hCols, hlow, b, hl.1, hl.2, ?_⟩
      simpa [hx14] using (Finset.mem_filter.mp hxmem).2
    · rw [H2] at h2
      apply h2
      refine ⟨M, hValid, hCols, hlow, b, hl.1, hl.2, ?_⟩
      simpa [hx15] using (Finset.mem_filter.mp hxmem).2
  · have hc1 : (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card = 1 :=
      hValid.2.2.2.2.2.2.1 c
    have hm9 : (9 : Fin 19) ∈ univ.filter (fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true) := by
      simp [hl.1]
    have hm0 : (0 : Fin 19) ∈ univ.filter (fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true) := by
      simp [hl.2]
    have hle : (univ.filter fun p : Fin 19 => M (.inr (.inr c)) (.inl p) = true).card ≤ 1 := by omega
    have h90 : (9 : Fin 19) = 0 := Finset.card_le_one.mp hle (9 : Fin 19) hm9 (0 : Fin 19) hm0
    exact (by omega : (9 : Fin 19) ≠ 0) h90

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1
