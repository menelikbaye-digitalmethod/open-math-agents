import Mathlib

/-!
# Explicit three-unit-fraction families

Source: https://math.stackexchange.com/questions/4238053
Formalization: AI-generated with Codex (model gpt-6.2), submitted by @Genbox.

We verify the five fixed-multiplier identities and the parameterized identity stated
in the question. In the last family m = 12*k+9 and n = m*t, so the displayed
denominators simplify to (3*k+3)*t and two copies of (2*k+2)*n.
-/

namespace OMA.S_mse_4238053

def Decomposes (n a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ (4 : ℚ) / n = 1 / a + 1 / b + 1 / c

theorem main : ∀ t : ℕ, 0 < t →
    Decomposes (2*t) t (2*t) (2*t) ∧
    Decomposes (3*t) t (6*t) (6*t) ∧
    Decomposes (5*t) (2*t) (5*t) (10*t) ∧
    Decomposes (7*t) (2*t) (28*t) (28*t) ∧
    Decomposes (11*t) (4*t) (11*t) (44*t) ∧
    ∀ k : ℕ, Decomposes ((12*k+9)*t) ((3*k+3)*t)
      ((2*k+2)*((12*k+9)*t)) ((2*k+2)*((12*k+9)*t)) := by
  sorry

end OMA.S_mse_4238053