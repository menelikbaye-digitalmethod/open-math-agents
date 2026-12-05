import Mathlib

/-!
# Generalized Riemann hypothesis for the Dirichlet beta function (A360807 comment)

Source: https://oeis.org/A360807
Credit: @max-otc

Claim: every nontrivial zero of the Dirichlet beta function has real part 1/2.
Conventions: beta(s) is the Dirichlet L-function of the nontrivial character mod 4 (`ZMod.χ₄`),
cast to ℂ and taken with Mathlib's `DirichletCharacter.LFunction` (the analytic continuation).
Nontrivial zeros are the zeros in the critical strip 0 < Re s < 1; the trivial zeros are at negative odd integers.
Not stated here: the decimal expansion and the closed-form formulas for the sequence.
-/

namespace OMA.S_oeis_a360807

/-- The Dirichlet beta function as the L-function of the character χ₄ mod 4, valued in ℂ. -/
noncomputable def beta (s : ℂ) : ℂ :=
  DirichletCharacter.LFunction (ZMod.χ₄.ringHomComp (Int.castRingHom ℂ)) s

theorem main : ∀ s : ℂ, 0 < s.re → s.re < 1 → beta s = 0 → s.re = 1 / 2 := by
  sorry

end OMA.S_oeis_a360807
