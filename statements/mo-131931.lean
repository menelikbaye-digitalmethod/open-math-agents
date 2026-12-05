import Mathlib

/-!
# A garage diagonal and the identity 540^2 + 360^2 + 1 = 649^2

The question observes that a 45 ft by 30 ft rectangle (540 in by 360 in) has diagonal
`sqrt(540^2 + 360^2)`, which is `649` inches minus a tiny amount, because
`540^2 + 360^2 + 1^2 = 649^2`. The question quotes the value `648.999229548` and says the
rounding error is less than `0.001` inch and about `1/1298` inch.

This file formalizes these numerical facts: the integer identity, `sqrt(540^2 + 360^2) < 649`,
`649 - sqrt(540^2 + 360^2) < 1/1000`, the quoted decimal value up to an error below `10^(-7)`
(the exact decimal expansion is `648.99922958...`, so the digits printed in the question are off
in the 8th decimal place and a tolerance is used), and that the rounding error `649 - sqrt(...)`
is within `10^(-8)` of `1/1298`. The further remark `1298 + 1/(24073 + fraction)` and the
question about whether the coincidence is "remarkable" are not formalized.

Source: https://mathoverflow.net/questions/131931
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_131931

theorem main :
    (540 : ℕ) ^ 2 + 360 ^ 2 + 1 ^ 2 = 649 ^ 2 ∧
    Real.sqrt (540 ^ 2 + 360 ^ 2) < 649 ∧
    649 - Real.sqrt (540 ^ 2 + 360 ^ 2) < 1 / 1000 ∧
    |Real.sqrt (540 ^ 2 + 360 ^ 2) - 648.999229548| < 1 / 10 ^ 7 ∧
    |(649 - Real.sqrt (540 ^ 2 + 360 ^ 2)) - 1 / 1298| < 1 / 10 ^ 8 := by
  sorry

end OMA.S_mo_131931
