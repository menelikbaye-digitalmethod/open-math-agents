import Mathlib

/-!
The question asks for bounds on Ramsey numbers from graphs built with quadratic residues. Those
Paley graphs are undirected because −1 is a square modulo p when p ≡ 1 (mod 4); this file states
the classical criterion: for a prime p, −1 is a square in ℤ/pℤ exactly when p mod 4 ≠ 3.

Source: https://mathoverflow.net/questions/265544
-/

namespace OMA.S_mo_265544

/-- −1 is a square modulo a prime p iff p mod 4 ≠ 3. -/
theorem main : ∀ p : ℕ, p.Prime → (IsSquare (-1 : ZMod p) ↔ p % 4 ≠ 3) := by
  sorry

end OMA.S_mo_265544
