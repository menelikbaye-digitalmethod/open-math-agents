import Mathlib

/-!
# The Cayley-Hamilton theorem

The question asks whether the Zariski-density proof of the Cayley-Hamilton theorem is circular.
Formalized here: the theorem for complex matrices: every square complex matrix is a root of its own
characteristic polynomial.

Source: https://mathoverflow.net/questions/475892
-/

namespace OMA.S_mo_475892

theorem main : ∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℂ), Polynomial.aeval M M.charpoly = 0 := by
  sorry

end OMA.S_mo_475892
