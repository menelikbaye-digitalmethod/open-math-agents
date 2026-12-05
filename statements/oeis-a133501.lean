import Mathlib

/-!
# A133501: number of steps for the powertrain operation to converge when started at `n`

Source: https://oeis.org/A133501 (the map itself is A133500)
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The powertrain map (A133500): if `abcd...` is the decimal expansion of a number `n`, then the
powertrain of `n` is the number `a^b*c^d*...`, which ends in an exponent or a base according
as the number of digits is even or odd; `0^0 = 1`, and the powertrain of 0 is 0 by convention.
For instance 24 -> 2^4 = 16 -> 1^6 = 1, and 1 is a fixed point; and 39 -> 3^9 = 19683 ->
1^9*6^8*3 = 5038848 -> ...

A133501(n) is the number of steps for the powertrain operation to converge when started at
`n`: 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, ...

Conjecture (OEIS comment): every number converges to a fixed point.

Formalization notes:
* `Nat.digits 10 n` lists the decimal digits from the least significant one, so the list is
  reversed before being read in pairs (base, exponent) from the most significant digit.
  A final unpaired digit is a factor by itself. In Lean `0 ^ 0 = 1`, as the entry requires.
* Converging to a fixed point: some iterate `m` of the map from `n` satisfies
  `powertrain m = m`.
* With this map the step counts reproduce all listed terms of A133501 (for instance
  `a(39) = 9`). The example line of that entry gives another chain for 39 and the count 5,
  which agrees neither with its own data nor with the definition in A133500; the statement
  follows the definition.
-/

namespace OMA.S_oeis_a133501

/-- The product `a^b * c^d * ...` for the digit list `[a, b, c, d, ...]`. -/
def train : List ℕ → ℕ
  | [] => 1
  | [a] => a
  | a :: b :: rest => a ^ b * train rest

/-- The powertrain map A133500. -/
def powertrain (n : ℕ) : ℕ :=
  if n = 0 then 0 else train (Nat.digits 10 n).reverse

/-- Every number reaches a fixed point of the powertrain map. -/
theorem main : ∀ n : ℕ, ∃ k : ℕ, powertrain (powertrain^[k] n) = powertrain^[k] n := by
  sorry

end OMA.S_oeis_a133501
