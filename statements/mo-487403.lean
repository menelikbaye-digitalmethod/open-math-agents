import Mathlib

/-!
# A vanishing combination of squared arctangents

Source: https://mathoverflow.net/questions/487403, the first display of the question body
("We can verify that, for example, ..."):
`15 arctan²(1) - 10 arctan²(2) - 2 arctan²(3) + 3 arctan²(7) = 0`.

Conventions: `arctan` is `Real.arctan`, and `arctan² x` is `Real.arctan x ^ 2`.

Credit: @yhay81

Not stated: the question itself (whether some vanishing linear combination with nonzero integer
coefficients of cubed arctangents of positive integers exists), and the other squared
identities the question cites from the OEIS.
-/

namespace OMA.S_mo_487403

theorem main :
    15 * Real.arctan 1 ^ 2 - 10 * Real.arctan 2 ^ 2 - 2 * Real.arctan 3 ^ 2 +
      3 * Real.arctan 7 ^ 2 = 0 := by
  sorry

end OMA.S_mo_487403
