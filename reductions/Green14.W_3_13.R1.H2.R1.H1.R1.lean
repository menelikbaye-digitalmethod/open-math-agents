import OMAReductions.R_Green14_W_3_13_R1_H2_R1

-- Reduction Green14.W_3_13.R1.H2.R1.H1.R1 of step Green14.W_3_13.R1.H2.R1.H1
-- Credit: @YutaViriato

/-!
# Balanced four-way split of the six-blue central gap on 1..158

Splits `Green14.W_3_13.R1.H2.R1.H1` (`c 76 = true` and `77..82` blue on interior positions
`1..158`) outward across sites `75`, `83, 74`, and `84, 73, 85`. Each resulting subcase
has between ~60k and ~84k branches under the minimum-slot bitboard verifier, fitting
comfortably within the Lean kernel time and memory limits.
-/

namespace OMA.R_Green14_W_3_13_R1_H2_R1_H1_R1

/-- Site 75 is red alongside red 76. -/
def H1 : Prop :=
  ∀ c : ℕ → Bool, c 76 = true →
    (∀ i, 76 < i → i < 83 → c i = false) →
    c 75 = true →
    ∃ (b : Bool) (a d : ℕ), 0 < a ∧ 0 < d ∧ a + (if b then 2 else 12) * d < 159 ∧
      ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → c (a + t.val * d) = b

/-- Site 75 is blue, and at least one of 83 or 74 is red. -/
def H2 : Prop :=
  ∀ c : ℕ → Bool, c 76 = true →
    (∀ i, 76 < i → i < 83 → c i = false) →
    c 75 = false → (c 83 = true ∨ c 74 = true) →
    ∃ (b : Bool) (a d : ℕ), 0 < a ∧ 0 < d ∧ a + (if b then 2 else 12) * d < 159 ∧
      ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → c (a + t.val * d) = b

/-- Sites 75, 83, and 74 are blue, and at least one of 84, 73, or 85 is red. -/
def H3 : Prop :=
  ∀ c : ℕ → Bool, c 76 = true →
    (∀ i, 76 < i → i < 83 → c i = false) →
    c 75 = false → c 83 = false → c 74 = false →
    (c 84 = true ∨ c 73 = true ∨ c 85 = true) →
    ∃ (b : Bool) (a d : ℕ), 0 < a ∧ 0 < d ∧ a + (if b then 2 else 12) * d < 159 ∧
      ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → c (a + t.val * d) = b

/-- Sites 73..75 and 77..85 around red site 76 are all blue. -/
def H4 : Prop :=
  ∀ c : ℕ → Bool, c 76 = true →
    (∀ i, 76 < i → i < 83 → c i = false) →
    c 75 = false → c 83 = false → c 74 = false →
    c 84 = false → c 73 = false → c 85 = false →
    ∃ (b : Bool) (a d : ℕ), 0 < a ∧ 0 < d ∧ a + (if b then 2 else 12) * d < 159 ∧
      ∀ t : Fin 13, t.val ≤ (if b then 2 else 12) → c (a + t.val * d) = b

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_13_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 c h76 hgap
  cases h75 : c 75
  · cases h83 : c 83
    · cases h74 : c 74
      · cases h84 : c 84
        · cases h73 : c 73
          · cases h85 : c 85
            · exact h4 c h76 hgap h75 h83 h74 h84 h73 h85
            · exact h3 c h76 hgap h75 h83 h74 (Or.inr (Or.inr h85))
          · exact h3 c h76 hgap h75 h83 h74 (Or.inr (Or.inl h73))
        · exact h3 c h76 hgap h75 h83 h74 (Or.inl h84)
      · exact h2 c h76 hgap h75 (Or.inr h74)
    · exact h2 c h76 hgap h75 (Or.inl h83)
  · exact h1 c h76 hgap h75

end OMA.R_Green14_W_3_13_R1_H2_R1_H1_R1
