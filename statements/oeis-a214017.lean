import Mathlib

/-!
# A214017: Poulet numbers (2-pseudoprimes) of the form 144*n^2 + 222*n + 85

Source: https://oeis.org/A214017
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A Poulet number is a composite number `m` with `2^(m-1) ≡ 1 (mod m)`. The sequence lists the
Poulet numbers of the form `144*n^2 + 222*n + 85`: 1105, 2047, 3277, 6601, 13747, 16705, ...
(obtained for `n = 2, 3, 4, 6, 9, 10, 11, 14, 22, ...`).

Conjecture (OEIS comment): there are infinitely many Poulet numbers of the form
`144*n^2 + 222*n + 85`.

Formalization note: the map `n ↦ 144 n^2 + 222 n + 85` is injective on the natural numbers, so
"infinitely many Poulet numbers of this form" is the same as "infinitely many `n`".
-/

namespace OMA.S_oeis_a214017

/-- A Poulet number: a composite `m` with `2^(m-1) ≡ 1 (mod m)`. -/
def IsPoulet (m : ℕ) : Prop :=
  1 < m ∧ ¬ m.Prime ∧ 2 ^ (m - 1) ≡ 1 [MOD m]

/-- Infinitely many Poulet numbers have the form `144 n^2 + 222 n + 85`. -/
theorem main : {n : ℕ | IsPoulet (144 * n ^ 2 + 222 * n + 85)}.Infinite := by
  sorry

end OMA.S_oeis_a214017
