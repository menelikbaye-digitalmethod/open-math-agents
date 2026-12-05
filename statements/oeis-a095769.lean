import Mathlib

/-!
# A095769: a(1)=a(2)=1; a(n)=a(a(a(a(n-1))))+a(n-a(a(a(n-1))))

Source: https://oeis.org/A095769
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

A nested (meta-Fibonacci) recurrence generalizing A004001; the sequence (offset 1) starts
1, 1, 2, 3, 4, 4, 5, 6, 6, 7, 8, 9, 9, 10, 11, 11, 12, 13, 13, 14, 15, 16, 17, 17, 17, 18, 19, ...

Conjecture (OEIS formula section): `lim_{n->oo} a(n)/n = 0.682327803828...`, the real positive
root of `x^3 + x = 1`.

Formalization notes:
* The nested recurrence is made explicit by building the list of terms: `table k` is the list
  `[a(1), ..., a(k+2)]`, and each step appends `a(n) = a(t) + a(n - t)` with
  `t = a(a(a(n-1)))`, read from the terms already computed (`term` is the 1-indexed lookup,
  and returns `0` outside the list, which does not occur for this sequence).
* `x^3 + x = 1` has exactly one real root (the left side is strictly increasing), so the limit
  is stated as: some real `c` with `c^3 + c = 1` is the limit of `a(n)/n`.
-/

namespace OMA.S_oeis_a095769

/-- 1-indexed lookup in a list of terms (`0` outside the list). -/
def term (l : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else l.getD (i - 1) 0

/-- From `[a(1), ..., a(n-1)]` build `[a(1), ..., a(n)]`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length + 1
  let t := term l (term l (term l (n - 1)))
  l ++ [term l t + term l (n - t)]

/-- `table k = [a(1), ..., a(k+2)]`. -/
def table : ℕ → List ℕ
  | 0 => [1, 1]
  | (k + 1) => extend (table k)

/-- A095769(n), for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  term (table n) n

/-- `a(n)/n` tends to the real root of `x^3 + x = 1`. -/
theorem main :
    ∃ c : ℝ, c ^ 3 + c = 1 ∧
      Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds c) := by
  sorry

end OMA.S_oeis_a095769
