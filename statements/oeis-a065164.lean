import Mathlib

/-! # A065164: Permutation t->t+1 of Z, folded to N.

Source: https://oeis.org/A065164
-/
namespace OMA.S_oeis_a065164

theorem main : ∃ (F : ℤ ≃ ℕ) (a : Equiv.Perm ℕ),
    (∀ m : ℕ, F (m : ℤ) = 2*m) ∧
    (∀ m : ℕ, F (-(m : ℤ)-1) = 2*m+1) ∧
    (∀ k : ℤ, a (F k) = F (k+1)) ∧
    (∀ m : ℕ, a (2*m) = 2*m+2) ∧ a 1 = 0 ∧
    (∀ m : ℕ, a (2*m+3) = 2*m+1) := by sorry

end OMA.S_oeis_a065164
