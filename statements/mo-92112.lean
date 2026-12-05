import Mathlib

/-!
# Two Vandermonde columns in a finite plane

For k = 2 in the question, take distinct parameters x and y over a prime
finite field. The spans of the two Vandermonde columns (1,x) and (1,y)
intersect only at zero. This is the expected smallest intersection in this
special case.

Source: https://mathoverflow.net/questions/92112
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_92112

theorem main : ∀ p : ℕ, Nat.Prime p → ∀ x y s t : ZMod p,
    x ≠ y → s = t → s * x = t * y → s = 0 ∧ t = 0 := by sorry

end OMA.S_mo_92112