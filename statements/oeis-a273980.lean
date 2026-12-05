import Mathlib

namespace OMA.S_oeis_a273980

/-- At k=1 this gives 1+1/2, at k=2 it gives 1+1/(2+1/2), and so on. -/
def convergent : ℕ → ℚ
  | 0 => 1
  | k+1 => 1 + 1/(1+convergent k)

def extraDigit (k : ℕ) : Prop :=
  (Nat.digits 10 (convergent k).den).length <
    (Nat.digits 10 (convergent k).num.natAbs).length

noncomputable def s (k : ℕ) : ℝ := (1+Real.sqrt 2)^(k+1)/2

noncomputable def mantissa (k : ℕ) : ℝ :=
  s k / 10 ^ (⌊Real.logb 10 (s k)⌋ : ℤ)

/-- Both the closed interval in Schoenfield's statement and the strict upper endpoint
in its verbal reformulation give exactly the convergents with an extra numerator digit. -/
def Statement : Prop := ∀ k : ℕ, 1 ≤ k →
  (extraDigit k ↔ 1 ≤ mantissa k ∧ mantissa k ≤ Real.sqrt 2) ∧
  (1 < mantissa k ∧ mantissa k ≠ Real.sqrt 2)

theorem main : Statement := by sorry
end OMA.S_oeis_a273980
