import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1
import Mathlib

/-!
Separate the 5 six-vertex graphs of H2 against G16_H2 into lighter subgoals.
-/

namespace OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ rows : Fin 6 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 6)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (2112 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H2 : Prop :=
  ∀ rows : Fin 6 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 6)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (14400 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H3 : Prop :=
  ∀ rows : Fin 6 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin 6)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → (4232 : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

def H4 : Prop :=
  ∀ p ∈ ([(6,3136),(6,6208)] : List (ℕ × ℕ)), ∀ rows : Fin p.1 → Fin 16 → Bool,
    ∃ (c : Bool) (s : Finset (Fin p.1)) (t : Finset (Fin 16)),
      s.card + t.card = (if c then 4 else 5) ∧
      (∀ i ∈ s, ∀ j ∈ s, i < j → p.2.testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      (∀ i ∈ t, ∀ j ∈ t, i < j →
        (0xcb94e332f53ae143a3b6933356490b : ℕ).testBit (j.val * (j.val - 1) / 2 + i.val) = c) ∧
      ∀ i ∈ s, ∀ j ∈ t, rows i j = c

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 p hp rows
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact h1 rows
  · exact h4 (6,3136) (by decide) rows
  · exact h3 rows
  · exact h4 (6,6208) (by decide) rows
  · exact h2 rows

end OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H1_R1_H2_R1_H2_R1
