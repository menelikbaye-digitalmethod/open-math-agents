import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib.Data.Finset.Card
import Mathlib.Order.Fin.Basic

-- Reduction Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1 of step Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3
-- Credit: @paulogeyer

/-!
Quotients `(g 4 5 7, g 8 10 11)` and `(g 4 5 6, g 9 10 11)` by order-reversing reflection
`Fin.rev` on `Fin 16` (which fixes all six anchors of `H2.R1.H3`, swaps `(4, 5, 7) ↔ (8, 10, 11)`,
and swaps `(4, 5, 6) ↔ (9, 10, 11)`), cutting `H2.R1.H3` into four compact SAT-tractable
leaves (each under 4,100 trimmed RUP lemmas).
-/

namespace OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

/-- Branch `g 4 5 7 = true ∧ g 8 10 11 = true`. -/
def H1 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = true ∧ g 8 10 11 = true) →
  joined 4 4 ∨ joined 5 3

/-- Branch `g 4 5 7 = false ∧ g 8 10 11 = true` (covers `(true, false)` by `Fin.rev`). -/
def H2 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = false ∧ g 8 10 11 = true) →
  joined 4 4 ∨ joined 5 3

/-- Branch `g 4 5 7 = false ∧ g 8 10 11 = false ∧ g 4 5 6 = false` (covers `g 9 10 11 = false` by `Fin.rev`). -/
def H3 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = false ∧ g 8 10 11 = false ∧ g 4 5 6 = false) →
  joined 4 4 ∨ joined 5 3

/-- Branch `g 4 5 7 = false ∧ g 8 10 11 = false ∧ g 4 5 6 = true ∧ g 9 10 11 = true`. -/
def H4 : Prop :=
  ∀ g : Fin 16 → Fin 16 → Fin 16 → Bool,
  let packet : Prop := ∀ a b c d, a < b → b < c → c < d →
    (g a b c = g a b d ∧ g a b d = g a c d) ∨
    (g a b c = g a b d ∧ g a c d = g b c d) ∨
    (g a b d = g a c d ∧ g a c d = g b c d)
  let mono (t : Bool) (n : Nat) : Prop := ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → g a b c = t
  let chain (S : Finset (Fin 16)) (t : Bool) : Prop :=
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
      (∀ x ∈ S, a < x → x < c → x = b) → g a b c = t
  let joined (n m : Nat) : Prop := ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    chain A false ∧ chain B true ∧ A.card = n ∧ B.card = m
  packet → ¬ mono true 5 → mono false 5 → ¬ mono false 6 →
  (g 6 7 8 = true ∧ g 7 8 9 = true) →
  (g 5 6 7 = false ∧ g 8 9 10 = false ∧ g 2 3 4 = true ∧ g 11 12 13 = true) →
  (g 4 5 7 = false ∧ g 8 10 11 = false ∧ g 4 5 6 = true ∧ g 9 10 11 = true) →
  joined 4 4 ∨ joined 5 3

open OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1
  (packet_rev mono_rev mono_of_rev joined_of_rev)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 g
  dsimp only
  intro hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩
  let q : Fin 16 → Fin 16 → Fin 16 → Bool := fun a b c => g c.rev b.rev a.rev
  have hq678 : q 6 7 8 = true := by simpa [q] using h789
  have hq789 : q 7 8 9 = true := by simpa [q] using h678
  have hq567 : q 5 6 7 = false := by simpa [q] using h89A
  have hq89A : q 8 9 10 = false := by simpa [q] using h567
  have hq234 : q 2 3 4 = true := by simpa [q] using hBCD
  have hqBCD : q 11 12 13 = true := by simpa [q] using h234
  cases h457 : g 4 5 7 <;> cases h8AB : g 8 10 11
  · cases h456 : g 4 5 6
    · exact h3 g hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩ ⟨h457, h8AB, h456⟩
    · cases h9AB : g 9 10 11
      · have hq457 : q 4 5 7 = false := by simpa [q] using h8AB
        have hq8AB : q 8 10 11 = false := by simpa [q] using h457
        have hq456 : q 4 5 6 = false := by simpa [q] using h9AB
        rcases h3 q (packet_rev g hp) (fun h => hnoT5 (mono_of_rev g true 5 h))
            (mono_rev g false 5 hF5) (fun h => hnoF6 (mono_of_rev g false 6 h))
            ⟨hq678, hq789⟩ ⟨hq567, hq89A, hq234, hqBCD⟩ ⟨hq457, hq8AB, hq456⟩ with hj | hj
        · exact Or.inl (joined_of_rev g 4 4 hj)
        · exact Or.inr (joined_of_rev g 5 3 hj)
      · exact h4 g hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩
          ⟨h457, h8AB, h456, h9AB⟩
  · exact h2 g hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩ ⟨h457, h8AB⟩
  · have hq457 : q 4 5 7 = false := by simpa [q] using h8AB
    have hq8AB : q 8 10 11 = true := by simpa [q] using h457
    rcases h2 q (packet_rev g hp) (fun h => hnoT5 (mono_of_rev g true 5 h))
        (mono_rev g false 5 hF5) (fun h => hnoF6 (mono_of_rev g false 6 h))
        ⟨hq678, hq789⟩ ⟨hq567, hq89A, hq234, hqBCD⟩ ⟨hq457, hq8AB⟩ with hj | hj
    · exact Or.inl (joined_of_rev g 4 4 hj)
    · exact Or.inr (joined_of_rev g 5 3 hj)
  · exact h1 g hp hnoT5 hF5 hnoF6 ⟨h678, h789⟩ ⟨h567, h89A, h234, hBCD⟩ ⟨h457, h8AB⟩

end OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1
