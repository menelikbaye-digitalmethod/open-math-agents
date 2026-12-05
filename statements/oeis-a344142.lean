import Mathlib

/-!
# OEIS A344142: lexicographically first sparsest irreducible polynomial over GF(2)

Source: https://oeis.org/A344142
Credit: Sudharsan Rajendiran

A344142(n) is the lexicographically first irreducible polynomial over GF(2) of degree `n` with the
lowest possible number of terms, evaluated at `X = 2`. The entry notes that it is conjectured that
an irreducible polynomial of degree `n` with 5 terms exists for every `n` (from which it would follow
that every term has binary weight 3 or 5). We state this conjecture.

Conventions: polynomials are `Polynomial (ZMod 2)`; the number of terms is `p.support.card`.
A polynomial of degree `n ≤ 3` has at most `n + 1 ≤ 4` terms, so the conjecture is read for
`n ≥ 4` (checked numerically for `4 ≤ n < 60`).
-/

namespace OMA.S_oeis_a344142

open Polynomial

theorem main :
    ∀ n : ℕ, 4 ≤ n → ∃ p : (ZMod 2)[X], p.natDegree = n ∧ p.support.card = 5 ∧ Irreducible p := by
  sorry

end OMA.S_oeis_a344142
