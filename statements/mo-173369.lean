import Mathlib

/-!
# R[[X]] flat as a R[X]-module?

Source: https://mathoverflow.net/questions/173369
Credit: @faddat

The question: I assume R[X] -> R[[X]] is not flat in general, but I was wondering if any conditions
on a commutative ring R are known such that R[[X]] is flat as a R[X]-module. Would R noetherian be
enough?

We formalise the explicitly asked precise claim: if R is a Noetherian commutative ring, then the
ring of formal power series R[[X]] is flat as a module over the polynomial ring R[X].

Interpretation choices.
* R[X] is `Polynomial R` and R[[X]] is `PowerSeries R`.
* The R[X]-module structure on R[[X]] is the canonical one coming from the inclusion of
  polynomials into power series; in Mathlib this is the instance `PowerSeries.algebraPolynomial`
  (a polynomial acts on a power series by multiplication after coercion), which is the instance
  found by typeclass resolution in the statement below.
* Flatness is `Module.Flat`.
-/

namespace OMA.S_mo_173369

/-- For a Noetherian commutative ring R, the power series ring R[[X]] is flat over R[X]. -/
theorem main : ∀ (R : Type*) [CommRing R] [IsNoetherianRing R],
    Module.Flat (Polynomial R) (PowerSeries R) := by
  sorry

end OMA.S_mo_173369
