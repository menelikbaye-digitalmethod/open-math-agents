import Mathlib

/-! Source: https://mathoverflow.net/questions/483445 -/

namespace OMA.S_mo_483445

open Complex BigOperators

def primePower (p a : ℕ) : ℂ := (p : ℂ) ^ a

def localC (p a : ℕ) : ℂ := (p : ℂ) ^ ((a + 1) / 2)

def localD (p a : ℕ) : ℂ := (p : ℂ) ^ (a - (a + 1) / 2)

/-- Even with the exponent fixed by the product relation, the proposed unscaled local phases give a different global phase for the prime powers nine and two. -/
theorem main : ¬ ∀ (k : ℕ) (p a : Fin k → ℕ) (L : Fin k → ℤ) (x : ℤ),
    (∀ j, (p j).Prime ∧ 0 < a j) → Function.Injective p →
    Complex.exp (2 * Real.pi * I * x * (∏ j, localC (p j) (a j)) *
      (∑ j, (L j : ℂ) / primePower (p j) (a j))) =
    Complex.exp (2 * Real.pi * I * x *
      (∑ j, (L j : ℂ) / localD (p j) (a j))) := by sorry

end OMA.S_mo_483445
