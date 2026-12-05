import Mathlib

/-!
# The Hilbert basis theorem

The question starts from the classical setting where, by Hilbert's basis theorem, every system of
polynomial equations in finitely many indeterminates is equivalent to a finite one, and asks what
changes without it. Formalized here: that theorem over `ℚ`: the polynomial ring in finitely many
variables is Noetherian.

Source: https://mathoverflow.net/questions/460564
-/

namespace OMA.S_mo_460564

theorem main : ∀ n : ℕ, IsNoetherianRing (MvPolynomial (Fin n) ℚ) := by
  sorry

end OMA.S_mo_460564
