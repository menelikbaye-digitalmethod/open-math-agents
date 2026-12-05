import Mathlib

/-!
# Lower approximation of a pair of natural numbers by a coprime pair: `d(n)` is unbounded

Source: https://math.stackexchange.com/questions/447334 (Alex Ravsky, Asymptotics of the lower
approximation of a pair of natural numbers by a coprime pair, Mathematics Stack Exchange, 2013;
unanswered)

> Let $n$ be a natural number. What is the minimal number $d=d(n)$ such that for each number
> $n'\ge n$ there exist coprime natural numbers $p,p'$ such that $n-d\le p\le n$ and
> $n'-d\le p'\le n'$?
> [...]
> I expect that $d(n)$ is asymptotically very small (but not an independent on $m$ constant).

What is stated: a partial answer. The source asks for the asymptotics of `d(n)` and expects that
`d(n)` is not bounded by a constant; `main` states exactly that: for every constant `C` and every
`N` there is `n ≥ N` with `d(n) > C` (so `d(n)` is not `O(1)`). The precise asymptotic order of
`d(n)` is not stated here.

Conventions:
* `Good n e` says that for every `n' ≥ n` there are natural numbers `p, p' ≥ 1` with
  `n - e ≤ p ≤ n`, `n' - e ≤ p' ≤ n'` and `Nat.Coprime p p'`. Subtraction is truncated at `0`,
  which only matters when `e ≥ n` (then `p = 1` works anyway).
* `d n = sInf {e | Good n e}`, the minimal such `e`. For `n ≥ 1` the set contains `n`
  (take `p = 1`), so the infimum is a genuine minimum there; the witnesses in `main` can be taken
  with `n ≥ 1`, and `C < d n` then means that `Good n C` fails.
* Natural numbers are taken positive (`0 < p`, `0 < p'`), as in the source; in the regime of
  `main` (`n > C`) this restriction is automatic.
-/

namespace OMA.S_mse_447334

/-- For every `n' ≥ n` there are coprime natural numbers `p, p'` with `n - e ≤ p ≤ n` and
`n' - e ≤ p' ≤ n'`. -/
def Good (n e : ℕ) : Prop :=
  ∀ n' ≥ n, ∃ p p' : ℕ, 0 < p ∧ 0 < p' ∧ n - e ≤ p ∧ p ≤ n ∧ n' - e ≤ p' ∧ p' ≤ n' ∧
    Nat.Coprime p p'

/-- The source's `d(n)`: the minimal `e` with `Good n e`. -/
noncomputable def d (n : ℕ) : ℕ := sInf {e : ℕ | Good n e}

theorem main : ∀ C N : ℕ, ∃ n ≥ N, C < d n := by
  sorry

end OMA.S_mse_447334
