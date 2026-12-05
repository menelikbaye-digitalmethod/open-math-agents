import Mathlib

/-! # Bogomolov-Beauville-Fujiki form, algebraically
Source: https://mathoverflow.net/questions/226500

We test the proposed identity on the projective symplectic fourfold `E⁴`
for a complex elliptic curve `E` (pair the invariant differentials on the
first two and last two factors). Restrict NS to the lattice spanned by the
four coordinate point divisors. Each squares to zero and their mixed product
is one point, so the degree of the fourth power on this lattice is 4! times
the product of the coordinates. Existence on NS would imply the displayed
restriction by pullback. We even allow real coefficients (extend scalars on
the lattice), and only test the identity at integral points.
-/
namespace OMA.S_mo_226500

theorem main : ∃ q : QuadraticForm ℝ (Fin 4 → ℝ), ∀ a : Fin 4 → ℤ,
    q (fun i => (a i : ℝ)) ^ 2 = 24 * ∏ i, (a i : ℝ) := by sorry

end OMA.S_mo_226500
