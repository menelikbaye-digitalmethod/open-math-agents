import Mathlib

/-!
# Galois groups of special polynomials (Question 1')

Source: https://mathoverflow.net/questions/360417
Credit: @max-otc

A special polynomial is a monic, irreducible integer polynomial with all coefficients in {-1, 0, 1}.
Claim (Question 1', which implies Question 1): for every prime p ≥ 5, every special polynomial of
degree p has Galois group (over ℚ) isomorphic to the full symmetric group S_p.
Conventions: the Galois group is that of the image of f in ℚ[X]; irreducibility is over ℤ[X]
(for monic f this agrees with irreducibility over ℚ).
Not stated here: the remark that the cases p = 2, 3 also hold.
-/

namespace OMA.S_mo_360417

open Polynomial

/-- A special polynomial: monic, irreducible over ℤ, all coefficients in {-1, 0, 1}. -/
def Special (f : ℤ[X]) : Prop :=
  f.Monic ∧ Irreducible f ∧ ∀ i, f.coeff i ∈ ({-1, 0, 1} : Set ℤ)

theorem main : ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ f : ℤ[X], Special f → f.natDegree = p →
    Nonempty ((f.map (Int.castRingHom ℚ)).Gal ≃* Equiv.Perm (Fin p)) := by
  sorry

end OMA.S_mo_360417
