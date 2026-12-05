import Mathlib

namespace OMA.S_mo_179993

open Polynomial

def form {R : Type*} [CommRing R] (n : ℕ) (f : Fin (n + 1) → ℤ) (x y : R) : R :=
  ∑ i, (f i : R) * x ^ (n - i.val) * y ^ i.val

/-- The transformed form at (1, T). Its constant coefficient is the coefficient of X^n. -/
noncomputable def transformed (n : ℕ) (f : Fin (n + 1) → ℤ) (a b c d : ℤ) : ℤ[X] :=
  form n f (C a + C b * X) (C c + C d * X)

theorem main : ∀ (n : ℕ) (f : Fin (n + 1) → ℤ),
    (∃ x y : ℤ, form n f x y = 1) ↔
    ∃ a b c d : ℤ, a*d - b*c = 1 ∧ (transformed n f a b c d).coeff 0 = 1 := by sorry

end OMA.S_mo_179993
