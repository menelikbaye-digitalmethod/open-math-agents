import Mathlib

/-!
# Naive question on quotients of algebraic groups and moduli spaces

Source: https://mathoverflow.net/questions/262268

The standard finite-group example uses the constant group C₂ acting on the affine
line by `x ↦ -x`.  On the dual numbers, the invariant (categorical/GIT)
quotient is given by `x ↦ x²`, while the pointwise orbit presheaf only allows
locally constant signs.  Thus the invariant quotient cannot represent that
naive presheaf quotient.
-/
namespace OMA.S_mo_262268

def Dual := ℚ × ℚ

def negD (x : Dual) : Dual := (-x.1, -x.2)

def orbit (x y : Dual) : Prop := y = x ∨ y = negD x

def invariant (x : Dual) : Dual := (x.1 ^ 2, 2 * x.1 * x.2)

theorem main :
    let zero : Dual := (0, 0)
    let eps : Dual := (0, 1)
    invariant zero = invariant eps ∧ ¬ orbit zero eps := by
  sorry

end OMA.S_mo_262268
