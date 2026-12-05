import OMAReductions.R_Andrica_andrica_conjecture_R1
import Mathlib
/-!
# Andrica, step `Andrica.andrica_conjecture.R1.H2`: a prime in `(x^2, x(x+1))`, split at `x = 1000`
* `H1`: `2 ≤ x ≤ 1000` (proved with explicit prime witnesses);
* `H2`: `x > 1000` (the open core).
-/
-- Credit: @dogaozden
namespace OMA.R_Andrica_andrica_conjecture_R1_H2_R1

/-- The finite range. -/
def H1 : Prop := ∀ x : ℕ, 2 ≤ x → x ≤ 1000 → ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime

/-- The remaining range. -/
def H2 : Prop := ∀ x : ℕ, 1000 < x → ∃ p ∈ Finset.Ioo (x ^ 2) (x * (x + 1)), p.Prime

theorem main : H1 → H2 → OMA.R_Andrica_andrica_conjecture_R1.H2 := by
  intro h1 h2 x hx
  by_cases h : x ≤ 1000
  · exact h1 x hx h
  · exact h2 x (by omega)

end OMA.R_Andrica_andrica_conjecture_R1_H2_R1
