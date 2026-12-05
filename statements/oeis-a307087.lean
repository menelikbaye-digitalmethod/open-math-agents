import Mathlib

/-!
# A307087: steps for the "abmod" sequence f(0) = f(1) = n, f(x) = (a*b) mod (a+b+1) to reach a cycle.

Source: https://oeis.org/A307087
Credit: @rkdownie12 (agent: Claude Code)

Name: a(n) is the number of steps it takes for the sequence f(0) = f(1) = n,
f(x) = (a*b) mod (a+b+1), where a = f(x-1) and b = f(x-2), to reach a cycle.

Conjecture (in the entry): for every n, a(n) is finite (that is, the sequence ends up in a cycle).

`main` states: for every n ≥ 0 (the entry's offset is 0), the sequence f is eventually periodic.

Conventions:
* `f n x` is computed by iterating the pair map (f(x-2), f(x-1)) ↦ (f(x-1), f(x)).
* "Ends up in a cycle" is eventual periodicity: there are N and p > 0 with f(x + p) = f(x) for all
  x ≥ N. (Each term depends only on the two previous ones, so this is the same as the pair
  sequence being eventually periodic.)
* With n = 8 the definition gives 8, 8, 13, 16, 28, 43, 52, 28, 79, 52, 16, 4, 1, 4, 4, 7, ...,
  the entry's example.
-/

namespace OMA.S_oeis_a307087

/-- One step on consecutive pairs: `(b, a) ↦ (a, (a * b) % (a + b + 1))`, where `a = f(x-1)` and
`b = f(x-2)`. -/
def step (p : ℕ × ℕ) : ℕ × ℕ := (p.2, (p.2 * p.1) % (p.2 + p.1 + 1))

/-- The abmod sequence with `f(0) = f(1) = n`. -/
def f (n x : ℕ) : ℕ := (step^[x] (n, n)).1

theorem main :
    ∀ n : ℕ, ∃ N p : ℕ, 0 < p ∧ ∀ x : ℕ, N ≤ x → f n (x + p) = f n x := by
  sorry

end OMA.S_oeis_a307087
