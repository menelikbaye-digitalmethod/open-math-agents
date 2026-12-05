import Mathlib

/-!
# The Hilbert basis theorem

The question asks how the constructive Hilbert basis theorem relates to the theory of Gröbner bases.
Formalized here: the classical Hilbert basis theorem for polynomial rings over a field: the polynomial
ring in finitely many variables over `ℚ` is Noetherian.

Source: https://mathoverflow.net/questions/509819
-/

namespace OMA.S_mo_509819

theorem main : ∀ n : ℕ, IsNoetherianRing (MvPolynomial (Fin n) ℚ) := by
  sorry

end OMA.S_mo_509819
