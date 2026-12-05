import OMAReductions.R_Green14_W_3_13_R1_H1_R1_H2_R1

-- Reduction Green14.W_3_13.R1.H1.R1.H2.R1.H2.R1 of step Green14.W_3_13.R1.H1.R1.H2.R1.H2
-- Credit: @pankovpv

namespace OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1_H2_R1

/-- Case h = 1, g = 2: red at 76, 78, 79 and blue at 77, 80. -/
def H1 : Prop :=
  ∀ c : Nat → Bool,
    (∀ x y z, x < 158 → y < 158 → z < 158 → c x = true → c y = true → c z = true → x + z = 2 * y → x = z) →
    (∀ a d, 0 < d → a + 12 * d < 158 → ∃ i : Fin 13, c (a + i.val * d) = true) →
    c 76 = true → c 77 = false → c 78 = true → c 79 = true → c 80 = false → False

/-- Case h = 1, 3 <= g <= 13: red at 78 - g, 78, 79 and blue on (78 - g, 78) and at 80. -/
def H2 : Prop :=
  ∀ (c : Nat → Bool) (g : Nat), 3 ≤ g → g ≤ 13 →
    (∀ x y z, x < 158 → y < 158 → z < 158 → c x = true → c y = true → c z = true → x + z = 2 * y → x = z) →
    (∀ a d, 0 < d → a + 12 * d < 158 → ∃ i : Fin 13, c (a + i.val * d) = true) →
    c (78 - g) = true → c 78 = true → c 79 = true → c 80 = false →
    (∀ p, 78 - g < p → p < 78 → c p = false) → False

/-- Case h = 3: red at 78, 81 and blue at 79, 80. -/
def H3 : Prop :=
  ∀ c : Nat → Bool,
    (∀ x y z, x < 158 → y < 158 → z < 158 → c x = true → c y = true → c z = true → x + z = 2 * y → x = z) →
    (∀ a d, 0 < d → a + 12 * d < 158 → ∃ i : Fin 13, c (a + i.val * d) = true) →
    c 78 = true → c 79 = false → c 80 = false → c 81 = true → False

/-- Case h = 4: red at 78, 82 and blue at 79, 80, 81. -/
def H4 : Prop :=
  ∀ c : Nat → Bool,
    (∀ x y z, x < 158 → y < 158 → z < 158 → c x = true → c y = true → c z = true → x + z = 2 * y → x = z) →
    (∀ a d, 0 < d → a + 12 * d < 158 → ∃ i : Fin 13, c (a + i.val * d) = true) →
    c 78 = true → c 79 = false → c 80 = false → c 81 = false → c 82 = true → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 c g h hg0 hg13 hh0 hh4 hgh hh2 hno3 h13 h80 hwin
  rcases hwin with ⟨hL, h78, hR, hgapL, hgapR⟩
  have hh_cases : h = 1 ∨ h = 3 ∨ h = 4 := by omega
  rcases hh_cases with rfl | rfl | rfl
  · by_cases hg2 : g = 2
    · subst hg2
      exact h1 c hno3 h13 hL (hgapL 77 (by decide) (by decide)) h78 hR h80
    · exact h2 c g (by omega) hg13 hno3 h13 hL h78 hR h80 hgapL
  · exact h3 c hno3 h13 h78 (hgapR 79 (by decide) (by decide)) h80 hR
  · exact h4 c hno3 h13 h78 (hgapR 79 (by decide) (by decide)) h80
      (hgapR 81 (by decide) (by decide)) hR

end OMA.R_Green14_W_3_13_R1_H1_R1_H2_R1_H2_R1
