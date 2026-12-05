import Mathlib

/-! Source: https://mathoverflow.net/questions/490379 -/

namespace OMA.S_mo_490379

open Polynomial

/-- Interpret integer polynomials in a common unital ring so that either order of
composition is defined. Noncommutative rings are also permitted. -/
def realize (R : Type) [Ring R] (f : ℤ[X]) (x : R) : R :=
  f.eval₂ (Int.castRingHom R) x

theorem main : ∀ f g : ℤ[X], 0 < f.natDegree → 0 < g.natDegree →
    ∃ (R : Type) (hR : Ring R), letI := hR
      Nontrivial R ∧ Function.Commute (realize R f) (realize R g) := by sorry

end OMA.S_mo_490379
