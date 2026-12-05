import OMAReductions.R_Green14_W_3_13_R1_H2_R1

-- Reduction Green14.W_3_13.R1.H2.R1.H2.R1 of step Green14.W_3_13.R1.H2.R1.H2
-- Credit: @YutaViriato

/-!
# Balanced three-way split of the left-endpoint obstruction for the four-blue gap

Splits `Green14.W_3_13.R1.H2.R1.H2` (`c 77 = true` and `78..81` blue on `1..158`,
proving that a red endpoint at `0` is obstructed by some `d, 2d`) across adjacent
sites `76`, then `82, 75, 83`. Each resulting subcase has between ~36k and ~70k
branches, fitting comfortably within the Lean kernel time and memory limits.
-/

namespace OMA.R_Green14_W_3_13_R1_H2_R1_H2_R1

/-- Site 76 is red alongside red 77. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 77 = true →
    (∀ i, 77 < i → i < 82 → c i = false) →
    (∀ (b : Bool) (a d : ℕ), 0 < a → 0 < d → a + (if b then 2 else 12) * d < 159 →
      ∃ t : Fin 13, t.val ≤ (if b then 2 else 12) ∧ c (a + t.val * d) ≠ b) →
    c 76 = true →
    ∃ d : ℕ, 0 < d ∧ 2*d < 159 ∧ c d = true ∧ c (2*d) = true

/-- Site 76 is blue, and at least one of 82, 75, or 83 is red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 77 = true →
    (∀ i, 77 < i → i < 82 → c i = false) →
    (∀ (b : Bool) (a d : ℕ), 0 < a → 0 < d → a + (if b then 2 else 12) * d < 159 →
      ∃ t : Fin 13, t.val ≤ (if b then 2 else 12) ∧ c (a + t.val * d) ≠ b) →
    c 76 = false → (c 82 = true ∨ c 75 = true ∨ c 83 = true) →
    ∃ d : ℕ, 0 < d ∧ 2*d < 159 ∧ c d = true ∧ c (2*d) = true

/-- Sites 75, 76, 78..83 around red site 77 are all blue. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 77 = true →
    (∀ i, 77 < i → i < 82 → c i = false) →
    (∀ (b : Bool) (a d : ℕ), 0 < a → 0 < d → a + (if b then 2 else 12) * d < 159 →
      ∃ t : Fin 13, t.val ≤ (if b then 2 else 12) ∧ c (a + t.val * d) ≠ b) →
    c 76 = false → c 82 = false → c 75 = false → c 83 = false →
    ∃ d : ℕ, 0 < d ∧ 2*d < 159 ∧ c d = true ∧ c (2*d) = true

theorem main : H1 → H2 → H3 → OMA.R_Green14_W_3_13_R1_H2_R1.H2 := by
  intro h1 h2 h3 c h77 hgap hno
  cases h76 : c 76
  · cases h82 : c 82
    · cases h75 : c 75
      · cases h83 : c 83
        · exact h3 c h77 hgap hno h76 h82 h75 h83
        · exact h2 c h77 hgap hno h76 (Or.inr (Or.inr h83))
      · exact h2 c h77 hgap hno h76 (Or.inr (Or.inl h75))
    · exact h2 c h77 hgap hno h76 (Or.inl h82)
  · exact h1 c h77 hgap hno h76

end OMA.R_Green14_W_3_13_R1_H2_R1_H2_R1
