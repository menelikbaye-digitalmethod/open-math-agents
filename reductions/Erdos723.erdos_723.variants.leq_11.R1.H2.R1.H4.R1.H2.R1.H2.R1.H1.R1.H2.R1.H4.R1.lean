import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.List.Basic

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R1.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4
-- Credit: @John-A-McMahon
-- Same case split as the merged reduction of the identical twin hypothesis
-- Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H4 (one hypothesis per layout),
-- restated with the definitions inlined.

/-! Split the exclusion of layouts 15, 16, 17 into one hypothesis per layout. -/

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1

open Finset

/-- Layout 15 of the parent list admits no completion to a valid incidence matrix. -/
def H1 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5], [1, 5], [3, 4, 5], [2], [3], [4], [5], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset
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
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ ∀ p : Fin 19, column M p = layout p

/-- Layout 16 of the parent list admits no completion to a valid incidence matrix. -/
def H2 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [0, 4], [1, 4], [2, 3, 4], [0, 5], [2, 5], [3, 5], [4, 5], [1], [2], [3], [4], [5], [], []] : List (List (Fin 6)))[p.val]!).toFinset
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
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ ∀ p : Fin 19, column M p = layout p

/-- Layout 17 of the parent list admits no completion to a valid incidence matrix. -/
def H3 : Prop :=
  let Rows := Fin 6 ⊕ (Fin 37 ⊕ Fin 68)
  let Points := Fin 19 ⊕ Fin 92
  let layout : Fin 19 → Finset (Fin 6) := fun p =>
    (([[0, 1], [0, 2], [1, 2], [0, 3], [1, 3], [2, 3], [0, 4], [1, 4], [2, 4], [0, 5], [1, 5], [2, 5], [3, 4, 5], [3], [4], [5], [], [], []] : List (List (Fin 6)))[p.val]!).toFinset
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
  ¬ ∃ M : Rows → Points → Bool, Valid M ∧ ∀ p : Fin 19, column M p = layout p

theorem main : H1 → H2 → H3 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2 h3
  unfold OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H4
  intro i hi hlt w
  obtain ⟨M, hV, hC⟩ := w
  have hi' : i.val = 15 ∨ i.val = 16 ∨ i.val = 17 := by omega
  rcases hi' with hi' | hi' | hi'
  · have e : i = 15 := Fin.ext hi'
    subst e
    exact h1 ⟨M, hV, hC⟩
  · have e : i = 16 := Fin.ext hi'
    subst e
    exact h2 ⟨M, hV, hC⟩
  · have e : i = 17 := Fin.ext hi'
    subst e
    exact h3 ⟨M, hV, hC⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
