import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1
import Mathlib.Data.Fintype.Powerset

/-! Partition layout seven by its disjoint support triples. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

open Finset

def H1 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun N p =>
    univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun N =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => N (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ N : Rows → Points → Bool, Valid N ∧ (∀ p : Fin 19, column N p = layout p) ∧
    ∃ b : Fin 37,
      N (.inr (.inl b)) (.inl (3 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (6 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (7 : Fin 19)) = true

def H2 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun N p =>
    univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun N =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => N (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ N : Rows → Points → Bool, Valid N ∧ (∀ p : Fin 19, column N p = layout p) ∧
    (∀ b : Fin 37, ¬ (N (.inr (.inl b)) (.inl (3 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (6 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (7 : Fin 19)) = true)) ∧
    ∃ b : Fin 37,
      (N (.inr (.inl b)) (.inl (1 : Fin 19)) = true ∧
       N (.inr (.inl b)) (.inl (4 : Fin 19)) = true ∧
       N (.inr (.inl b)) (.inl (9 : Fin 19)) = true) ∨
      (N (.inr (.inl b)) (.inl (2 : Fin 19)) = true ∧
       N (.inr (.inl b)) (.inl (3 : Fin 19)) = true ∧
       N (.inr (.inl b)) (.inl (9 : Fin 19)) = true)

def H3 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  let column : (Rows → Points → Bool) → Fin 19 → Finset (Fin 6) := fun N p =>
    univ.filter fun a : Fin 6 => N (.inl a) (.inl p) = true
  let Valid : (Rows → Points → Bool) → Prop := fun N =>
    let A (p : Points) := (univ.filter fun a : Fin 6 => N (.inl a) p = true).card
    let B (p : Points) := (univ.filter fun b : Fin 37 => N (.inr (.inl b)) p = true).card
    (∀ l, (univ.filter fun p => N l p = true).card = 11) ∧
    (∀ p, (univ.filter fun l => N l p = true).card = 11) ∧
    (∀ l m, l ≠ m → ∃! p, N l p = true ∧ N m p = true) ∧
    (∀ p q, p ≠ q → ∃! l, N l p = true ∧ N l q = true) ∧
    (∀ a : Fin 6, (univ.filter fun p : Fin 19 => N (.inl a) (.inl p) = true).card = 5) ∧
    (∀ b : Fin 37, (univ.filter fun p : Fin 19 => N (.inr (.inl b)) (.inl p) = true).card = 3) ∧
    (∀ c : Fin 68, (univ.filter fun p : Fin 19 => N (.inr (.inr c)) (.inl p) = true).card = 1) ∧
    (∀ p : Fin 19, B (.inl p) + 2 * A (.inl p) = 9) ∧
    (∀ p : Fin 92, B (.inr p) + 2 * A (.inr p) = 4)
  ¬ ∃ N : Rows → Points → Bool, Valid N ∧ (∀ p : Fin 19, column N p = layout p) ∧
    ∀ b : Fin 37,
      (univ.filter fun p : Fin 10 =>
        N (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2

def H4 : Prop :=
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
  ∀ s : Finset (Fin 10),
    (∀ p ∈ s, ∀ q ∈ s, p ≠ q →
      Disjoint (layout ⟨p.val, by omega⟩) (layout ⟨q.val, by omega⟩)) →
    3 ≤ s.card → s = {3, 6, 7} ∨ s = {1, 4, 9} ∨ s = {2, 3, 9}

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1 := by
  intro h1 h2 h3 h4
  rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1.H1]
  intro i hi hlt w
  have ival : i.val = 7 := by omega
  have ieq : i = (7 : Fin 18) := Fin.ext ival
  subst i
  rcases w with ⟨M, hValid, hCols⟩
  have no367 : ∀ b : Fin 37, ¬ (M (.inr (.inl b)) (.inl (3 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (6 : Fin 19)) = true ∧
      M (.inr (.inl b)) (.inl (7 : Fin 19)) = true) := by
    intro b hb
    exact h1 ⟨M, hValid, hCols, b, hb⟩
  by_cases low : ∀ b : Fin 37,
      (univ.filter fun p : Fin 10 =>
        M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true).card ≤ 2
  · exact h3 ⟨M, hValid, hCols, low⟩
  · push Not at low
    obtain ⟨b, hb⟩ := low
    let s : Finset (Fin 10) := univ.filter fun p : Fin 10 =>
      M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true
    have hs : 3 ≤ s.card := by
      dsimp only [s]
      omega
    have compat : ∀ p ∈ s, ∀ q ∈ s, p ≠ q →
        Disjoint
          (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[p.val]!).toFinset
          (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [2, 4], [1, 5], [2, 3, 5], [4, 5], [0], [1], [2], [3], [3], [4], [4], [5], [5]] : List (List (Fin 6)))[q.val]!).toFinset := by
      intro p hp q hq hpq
      apply Finset.disjoint_left.mpr
      intro a hap haq
      have hpM : M (.inl a) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true := by
        have hc := hCols (⟨p.val, by omega⟩ : Fin 19)
        change (univ.filter fun a : Fin 6 =>
          M (.inl a) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true) = _ at hc
        have hm : a ∈ univ.filter (fun a : Fin 6 =>
            M (.inl a) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true) := by
          rw [hc]
          exact hap
        exact (mem_filter.mp hm).2
      have hqM : M (.inl a) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true := by
        have hc := hCols (⟨q.val, by omega⟩ : Fin 19)
        change (univ.filter fun a : Fin 6 =>
          M (.inl a) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true) = _ at hc
        have hm : a ∈ univ.filter (fun a : Fin 6 =>
            M (.inl a) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true) := by
          rw [hc]
          exact haq
        exact (mem_filter.mp hm).2
      have hpb : M (.inr (.inl b)) (.inl (⟨p.val, by omega⟩ : Fin 19)) = true :=
        (mem_filter.mp hp).2
      have hqb : M (.inr (.inl b)) (.inl (⟨q.val, by omega⟩ : Fin 19)) = true :=
        (mem_filter.mp hq).2
      obtain ⟨x, hx, hu⟩ := hValid.2.2.1 (.inl a) (.inr (.inl b)) (by simp)
      have heq := (hu _ ⟨hpM, hpb⟩).trans (hu _ ⟨hqM, hqb⟩).symm
      apply hpq
      apply Fin.ext
      exact congrArg (fun x : Fin 19 => x.val) (Sum.inl.inj heq)
    rcases h4 s compat hs with hcase | hcase | hcase
    · apply h1
      refine ⟨M, hValid, hCols, b, ?_⟩
      have hm3 : (3 : Fin 10) ∈ s := by rw [hcase]; decide
      have hm6 : (6 : Fin 10) ∈ s := by rw [hcase]; decide
      have hm7 : (7 : Fin 10) ∈ s := by rw [hcase]; decide
      exact ⟨(mem_filter.mp hm3).2, (mem_filter.mp hm6).2, (mem_filter.mp hm7).2⟩
    · apply h2
      refine ⟨M, hValid, hCols, no367, b, Or.inl ?_⟩
      have hm1 : (1 : Fin 10) ∈ s := by rw [hcase]; decide
      have hm4 : (4 : Fin 10) ∈ s := by rw [hcase]; decide
      have hm9 : (9 : Fin 10) ∈ s := by rw [hcase]; decide
      exact ⟨(mem_filter.mp hm1).2, (mem_filter.mp hm4).2, (mem_filter.mp hm9).2⟩
    · apply h2
      refine ⟨M, hValid, hCols, no367, b, Or.inr ?_⟩
      have hm2 : (2 : Fin 10) ∈ s := by rw [hcase]; decide
      have hm3 : (3 : Fin 10) ∈ s := by rw [hcase]; decide
      have hm9 : (9 : Fin 10) ∈ s := by rw [hcase]; decide
      exact ⟨(mem_filter.mp hm2).2, (mem_filter.mp hm3).2, (mem_filter.mp hm9).2⟩
end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1
