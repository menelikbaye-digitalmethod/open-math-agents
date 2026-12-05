import Mathlib

/-!
# The limit of cos(pi/sqrt 5 * phi^(3n)) as n tends to infinity

The question asks for characterizations of alpha with alpha^n convergent modulo 1; as
motivation it asks for the value of `lim_{n -> infinity} cos(pi / sqrt 5 * phi^(3 n))` where
`phi = (1 + sqrt 5)/2`. This file formalizes only that motivating computation: the limit exists
and equals 1 (the general characterization question is not formalized).

Source: https://mathoverflow.net/questions/337793
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_337793

theorem main : Filter.Tendsto
    (fun n : ℕ => Real.cos (Real.pi / Real.sqrt 5 * Real.goldenRatio ^ (3 * n)))
    Filter.atTop (nhds 1) := by sorry

end OMA.S_mo_337793
