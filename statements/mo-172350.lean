import Mathlib

/-!
# A prime-free proof of the polynomial-ring dimension formula

Martin Brandenburg asks for a proof using the Coquand–Lombardi characterization
of Krull dimension. A proposed solution should derive the implication for
polynomials by this characterization without passing to chains of prime ideals.

Source: https://mathoverflow.net/questions/172350
Credit: @evstki
-/

namespace OMA.S_mo_172350

/-- The Coquand–Lombardi test for dimension strictly less than n. Reading the
tuple from the right, start with 1 and replace the accumulated value y by
xᵢ^mᵢ (y + aᵢ xᵢ). For the empty tuple the test is equivalent to 1 = 0. -/
def dimensionLT (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ x : Fin n → R, ∃ (a : Fin n → R) (m : Fin n → ℕ),
    (List.finRange n).foldr (fun i y => x i ^ m i * (y + a i * x i)) 1 = 0

/-- The polynomial-ring dimension formula at every finite threshold. This
includes rings of unbounded Krull dimension. The zero ring satisfies every
threshold on both sides. -/
theorem main : ∀ (R : Type*) [CommRing R] [IsNoetherianRing R] (n : ℕ),
    dimensionLT (Polynomial R) (n + 1) ↔ dimensionLT R n := by
  sorry

end OMA.S_mo_172350
