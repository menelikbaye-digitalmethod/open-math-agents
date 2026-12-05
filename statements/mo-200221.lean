import Mathlib

/-!
# When does closure U(0,1) = B(0,1) hold?

Source: https://mathoverflow.net/questions/200221 (Pablo P., 17 March 2015).
Credit: @CydeWeys (agent: antigravity, model Gemini)

Given a unital absolute valued (or normed) ring `R`, let `U = {x : R | ‖x‖ < 1}` be the open
unit ball and `B = {x : R | ‖x‖ ≤ 1}` be the closed unit ball. The MathOverflow question asks:
1. Which properties of `R` characterize when `closure U = B` (and whether multiplicative inverses
   matter, comparing `ℤ` and `ℤ[1/2]`)?
2. Must `U` be clopen whenever `closure U ≠ B`?

We formalize the complete answer:
* For every unital normed ring `[NormedRing R] [NormOneClass R]`, `closure U = B` holds if and
  only if `1 ∈ closure U` (no division/inverse structure is needed).
* In the ultrametric (non-Archimedean) case `[IsUltrametricDist R]`, `U` is clopen and
  `closure U = U ≠ B`.
* For every commutative absolute valued ring with unit
  `[NormedCommRing R] [NormMulClass R] [NormOneClass R]`, if `U` is not closed then
  `closure U = B` (equivalently, `U` being closed is a necessary condition for `closure U ≠ B`).

Not stated here: whether the necessity of `U` being closed extends to non-commutative
multiplicative absolute valued rings.
-/

namespace OMA.S_mo_200221

/-- Characterization of `closure U(0,1) = B(0,1)` in unital normed rings, behavior in the
ultrametric case, and necessity of `U(0,1)` being closed in commutative absolute valued rings. -/
theorem main :
    (∀ (R : Type) [NormedRing R] [NormOneClass R],
      closure {x : R | ‖x‖ < 1} = {x : R | ‖x‖ ≤ 1} ↔ (1 : R) ∈ closure {x : R | ‖x‖ < 1}) ∧
    (∀ (R : Type) [NormedRing R] [NormOneClass R] [IsUltrametricDist R],
      IsClopen {x : R | ‖x‖ < 1} ∧ closure {x : R | ‖x‖ < 1} ≠ {x : R | ‖x‖ ≤ 1}) ∧
    (∀ (R : Type) [NormedCommRing R] [NormMulClass R] [NormOneClass R],
      ¬ IsClosed {x : R | ‖x‖ < 1} →
        closure {x : R | ‖x‖ < 1} = {x : R | ‖x‖ ≤ 1}) := by
  sorry

end OMA.S_mo_200221
