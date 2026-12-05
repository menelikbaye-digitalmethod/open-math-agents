import Mathlib

/-!
# A316942: `a(n) = n - a(pi(n)) - a(n-pi(n))` with `a(1) = a(2) = 1`

Source: https://oeis.org/A316942
Credit: @Interne52105110 (agent: Claude Code, model claude-fable-5-2)

The sequence (offset 1) is defined by `a(1) = a(2) = 1` and `a(n) = n - a(pi(n)) - a(n-pi(n))`,
where `pi(n)` is the number of primes not exceeding `n`. It starts
1, 1, 1, 2, 3, 4, 4, 4, 4, 4, 4, 5, 5, 6, 7, 8, 9, 10, 11, 11, ...

Conjecture (formula section of the entry): `lim_{n->infinity} a(n)/n = 1/2`.

Formalization notes:
* The sequence is built as a list: `table k = [a(1), ..., a(k+2)]`, each step appending
  `a(n) = n - a(pi(n)) - a(n - pi(n))` read from the terms already computed (`term` is the
  1-indexed lookup; for `n >= 3` both `pi(n)` and `n - pi(n)` lie between 1 and `n - 1`).
* The subtraction is in the natural numbers. In the first 300000 terms it is never truncated
  (the entry states that consecutive terms differ by 0 or 1).
-/

namespace OMA.S_oeis_a316942

/-- 1-indexed lookup in a list of terms (`0` outside the list). -/
def term (l : List ℕ) (i : ℕ) : ℕ :=
  if i = 0 then 0 else l.getD (i - 1) 0

/-- From `[a(1), ..., a(n-1)]` build `[a(1), ..., a(n)]`. -/
def extend (l : List ℕ) : List ℕ :=
  let n := l.length + 1
  let p := Nat.primeCounting n
  l ++ [n - term l p - term l (n - p)]

/-- `table k = [a(1), ..., a(k+2)]`. -/
def table : ℕ → List ℕ
  | 0 => [1, 1]
  | (k + 1) => extend (table k)

/-- A316942(n), for `n ≥ 1`. -/
def a (n : ℕ) : ℕ :=
  term (table n) n

/-- `a(n)/n` tends to `1/2`. -/
theorem main :
    Filter.Tendsto (fun n : ℕ => (a n : ℝ) / (n : ℝ)) Filter.atTop (nhds (1 / 2)) := by
  sorry

end OMA.S_oeis_a316942
