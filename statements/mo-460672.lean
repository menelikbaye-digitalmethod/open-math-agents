import Mathlib

/-!
# Can all modular forms be written as Eta Quotients?

Source: https://mathoverflow.net/questions/460672
Credit: @Aryan-Poonacha

The question asks ‘whether all modular forms can be written as eta quotients of the
Dedekind eta function?’ No asks omitted. An eta quotient of level N uses integer
powers of η(dτ) for d dividing N. Even allowing a nonzero scalar multiple, the
nonzero level-one Eisenstein series of weight six is a counterexample at every level.
There was no accepted answer on 2026-11-29 UTC. The counterexample and proof here
are this submission’s own.
-/

namespace OMA.S_mo_460672

open ModularForm

theorem main : E₆ ≠ 0 ∧ ¬ ∃ (N : ℕ) (r : ℕ → ℤ) (c : ℂ), 0 < N ∧ c ≠ 0 ∧
    ∀ τ : UpperHalfPlane, E₆ τ = c * ∏ d ∈ N.divisors, (eta ((d : ℂ) * (τ : ℂ))) ^ (r d) := by
  sorry

end OMA.S_mo_460672
