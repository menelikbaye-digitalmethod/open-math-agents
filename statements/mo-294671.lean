import Mathlib

/-!
# Orthogonality and Hamming distance in dimension four
The question identifies orthogonality of sign vectors with Hamming distance
n/2. This is the n = 4 case, representing signs by Boolean coordinates.

Source: https://mathoverflow.net/questions/294671
Formalization: AI-generated with Codex, submitted by @Genbox.
-/

namespace OMA.S_mo_294671

def sign (b : Bool) : ℤ := if b then 1 else -1

theorem main : ∀ f g : Fin 4 → Bool,
    (∑ i : Fin 4, sign (f i) * sign (g i)) = 0 ↔
      (Finset.univ.filter fun i : Fin 4 => f i ≠ g i).card = 2 := by sorry

end OMA.S_mo_294671