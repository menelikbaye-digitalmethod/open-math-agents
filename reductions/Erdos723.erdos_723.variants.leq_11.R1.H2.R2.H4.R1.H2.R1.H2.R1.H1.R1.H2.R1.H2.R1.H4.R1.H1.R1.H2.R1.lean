import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1

-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H4.R1.H2.R1.H2.R1.H1.R1.H2.R1.H2.R1.H4.R1.H1.R1.H2
-- Credit: @John-A-McMahon
-- Case split on the full-transversal b-line: through 1 4 9 (H1), or only through 2 3 9 (H2).

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1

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
    (∀ b : Fin 37, ¬ (N (.inr (.inl b)) (.inl (3 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (6 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (7 : Fin 19)) = true)) ∧
    ∃ b : Fin 37,
      N (.inr (.inl b)) (.inl (1 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (4 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (9 : Fin 19)) = true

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
    (∀ b : Fin 37, ¬ (N (.inr (.inl b)) (.inl (1 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (4 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (9 : Fin 19)) = true)) ∧
    ∃ b : Fin 37,
      N (.inr (.inl b)) (.inl (2 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (3 : Fin 19)) = true ∧
      N (.inr (.inl b)) (.inl (9 : Fin 19)) = true

theorem main : H1 → H2 → OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2 := by
  intro h1 h2
  rw [OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1.H2]
  rintro ⟨N, hValid, hCols, no367, b, hb | hb⟩
  · exact h1 ⟨N, hValid, hCols, no367, b, hb⟩
  · by_cases h149 : ∃ b' : Fin 37,
        N (.inr (.inl b')) (.inl (1 : Fin 19)) = true ∧
        N (.inr (.inl b')) (.inl (4 : Fin 19)) = true ∧
        N (.inr (.inl b')) (.inl (9 : Fin 19)) = true
    · exact h1 ⟨N, hValid, hCols, no367, h149⟩
    · exact h2 ⟨N, hValid, hCols, no367, fun b' hb' => h149 ⟨b', hb'⟩, b, hb⟩

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1
