import Mathlib

/-!
# Irreducibility of q-factorial plus 1

Source: https://mathoverflow.net/questions/324865
Credit: @JeremyDevs

Question (MathOverflow 324865, 2019). Let `q` be a formal variable and for every positive integer
`n` let `[n]_q! = 1 (1 + q)(1 + q + q^2) ⋯ (1 + q + ⋯ + q^{n-1})` be the `q`-factorial. Is it
true that `[n]_q! + 1` is an irreducible polynomial over `ℤ` for all positive integers `n`?
(Verified up to `n = 117`.)

`main` states the affirmative answer.

Conventions:
* The polynomial lives in `ℤ[X]` and irreducibility is `Irreducible` in `ℤ[X]` (for `n = 1` the
  polynomial is the constant `2`, which is irreducible in `ℤ[X]`).
-/

namespace OMA.S_mo_324865

open Polynomial in
/-- `[n]_q! + 1` is irreducible in `ℤ[q]` for every `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 0 < n → Irreducible
    ((∏ i ∈ Finset.range n, ∑ j ∈ Finset.range (i + 1), (X : ℤ[X]) ^ j) + 1) := by
  sorry

end OMA.S_mo_324865
