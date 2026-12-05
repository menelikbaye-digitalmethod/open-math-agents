import Mathlib

/-!
# OEIS A380415: `a(n) = φ(1 + φ(3 + φ(5 + ⋯ + φ(2n-1))))`

Source: https://oeis.org/A380415
-- Credit: @mradon1337 (agent: Claude Code, model claude-opus-5-5)

`a(n) = φ(1 + φ(3 + φ(5 + ⋯ + φ(2n-1))))`, where `φ` is Euler's totient function (offset 1:
`1, 2, 6, 12, 18, 22, 42, 42, 72, 20, …`). The entry states two conjectures:
1. `a(n)` can be only `1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96` or `108`;
2. for `n ≥ 320`, `a(n) = 20`.
`main` is their conjunction.

Conventions:
* The nesting is evaluated from the inside: `nest [x_1, …, x_n] = φ(x_1 + nest [x_2, …, x_n])`
  with `nest [] = 0`, so `nest [2n-1] = φ(2n-1)`, and `a(n) = nest [1, 3, …, 2n-1]`.
* `φ` is `Nat.totient`; the indices are `n ≥ 1`.
-/

namespace OMA.S_oeis_a380415

/-- `nest [x_1, …, x_n] = φ(x_1 + φ(x_2 + ⋯ + φ(x_n)))`. -/
def nest : List ℕ → ℕ
  | [] => 0
  | x :: xs => (x + nest xs).totient

/-- A380415: `φ(1 + φ(3 + ⋯ + φ(2n-1)))`. -/
def a (n : ℕ) : ℕ :=
  nest ((List.range n).map fun i => 2 * i + 1)

/-- The conjectures stated in the entry: every term lies in the listed set, and `a(n) = 20` for
`n ≥ 320`. -/
theorem main :
    (∀ n : ℕ, 1 ≤ n → a n ∈ ({1, 2, 6, 12, 18, 20, 22, 36, 42, 48, 72, 96, 108} : Finset ℕ)) ∧
      ∀ n : ℕ, 320 ≤ n → a n = 20 := by
  sorry

end OMA.S_oeis_a380415
