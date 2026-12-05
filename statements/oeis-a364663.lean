import Mathlib

/-!
# A364663: `a(n+1) = a(|n-a(n)*a(n-1)|)+1`; `a(0) = 0`

Source: https://oeis.org/A364663
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 0) is defined by `a(0) = 0` and `a(n+1) = a(|n-a(n)*a(n-1)|)+1`; the
value given to `a(-1)` does not matter, since it is multiplied by `a(0) = 0`. It starts
0, 1, 2, 1, 2, 3, 2, 1, 4, 3, 2, 3, 4, 1, 4, 3, ...

Conjecture (formula section of the entry): `a(n) ~ (3*n)^(1/3)`.

Formalization notes:
* The sequence is built as a list: `table k = [a(0), ..., a(k)]`, each step appending the next
  term. `Nat.dist n m` is `|n - m|`. At the first step the list has no entry before `a(0)`
  and `a(0)` itself is used in the place of `a(-1)`.
* In the first 200000 terms the index `|n - a(n)*a(n-1)|` never exceeds `n`, so the
  back-reference always points to a term already computed.
-/

namespace OMA.S_oeis_a364663

/-- From `[a(0), ..., a(n)]` build `[a(0), ..., a(n+1)]`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length - 1
  let x := l.getD n 0
  let y := l.getD (n - 1) 0
  l ++ [l.getD (Nat.dist n (x * y)) 0 + 1]

/-- `table k = [a(0), ..., a(k)]`. -/
def table : ℕ → List ℕ
  | 0 => [0]
  | (k + 1) => extend (table k)

/-- A364663(n). -/
def a (n : ℕ) : ℕ :=
  (table n).getD n 0

/-- `a(n) ~ (3n)^(1/3)`. -/
theorem main :
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => (3 * (n : ℝ)) ^ ((1 : ℝ) / 3)) := by
  sorry

end OMA.S_oeis_a364663
