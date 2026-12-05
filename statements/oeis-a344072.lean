import Mathlib

/-!
# OEIS A344072: smallest even fundamental discriminant with class number 2n

Source: https://oeis.org/A344072
Credit: Sudharsan Rajendiran

A344072(n) is the smallest even fundamental discriminant `k` (meaning `-k` is one) such that
`h(-k) = 2n`, where `h(D)` is the class number of the quadratic field with discriminant `D`; or `0`
if no such `k` exists. These `k` are the `k = 4j` with `j` squarefree and `j ≡ 1, 2 (mod 4)`, and then
the field is `Q(sqrt(-j))`. A060649(m) is the smallest squarefree `k ≡ 3 (mod 4)` such that
`Q(sqrt(-k))` has class number `m`, or `0` if none exists.

The entry records three conjectures. We state Conjecture 1, `a(n) > 0` for all
`n ≥ 1`, and Conjecture 3, there is a positive constant `c` with `a(n) < c * A060649(2n)` for all
`n ≥ 1`, as a conjunction. Conjecture 2 (if `a(n) > 0` and `A060649(2n) > 0` then
`a(n) > A060649(2n)`) is the same claim as the conjecture recorded in A060649, whose statement is
already on main, so it is not repeated here.

Conventions (as in the statement for A060649 on main): for `k ≥ 1`, `Q(sqrt(-k))` is
`AdjoinRoot (X^2 + k)` over `ℚ`, and `h k` is its class number `NumberField.classNumber`. Offsets are
1; `sInf` of the empty set is `0`, which matches the convention `0` if no such `k` exists. The name of
A344072 says class number `2n`; its comment repeats the description with class number `n`, but its
data (`20, 56, 104, ...`) are for class number `2n`, which is used here.
-/

namespace OMA.S_oeis_a344072

open Polynomial

open Classical in
/-- The class number of `Q(sqrt(-k))` (and `0` if `X^2 + k` were reducible, which does not happen
for `k ≥ 1`). -/
noncomputable def h (k : ℕ) : ℕ :=
  if hk : Irreducible (X ^ 2 + C (k : ℚ)) then
    have := Fact.mk hk
    NumberField.classNumber (AdjoinRoot (X ^ 2 + C (k : ℚ)))
  else 0

/-- A344072(n): the least even fundamental discriminant `k` with `h(-k) = 2n`, or `0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {k : ℕ | ∃ j : ℕ, k = 4 * j ∧ Squarefree j ∧ (j % 4 = 1 ∨ j % 4 = 2) ∧ h j = 2 * n}

/-- A060649(m): the least squarefree `k ≡ 3 (mod 4)` with `h k = m`, or `0`. -/
noncomputable def b (m : ℕ) : ℕ := sInf {k : ℕ | Squarefree k ∧ k % 4 = 3 ∧ h k = m}

theorem main :
    (∀ n : ℕ, 1 ≤ n → 0 < a n) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 1 ≤ n → (a n : ℝ) < c * (b (2 * n) : ℝ) := by
  sorry

end OMA.S_oeis_a344072
