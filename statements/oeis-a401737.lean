import Mathlib

/-!
# A401737: least `k` with `T(k,k) = n` in the greedy no-square array

Source: https://oeis.org/A401737
Credit: @gaudinfrederic

Definition (OEIS): `a(n)` is the least `k` such that `A401736(k) = n`,
where `A401736` is the main diagonal of A401735 — the
lexicographically earliest square array `T` of nonnegative integers
with no axis-parallel square whose four corners are equal.
Equivalently (A401735 comment), `T(x,y)` is the least nonnegative
color `c` such that no square with corners `(x,y)`, `(x-d,y)`,
`(x,y-d)`, `(x-d,y-d)`, `1 ≤ d ≤ min(x,y)`, has all four corners
colored `c`; this defines `T` uniquely since the other three corners
have smaller coordinate sum.

Conjecture (verbatim in the comments of A401737): `a(n)` exists for
every `n` — by the entry's no-skips property this is equivalent to the
conjecture that `A401736` is unbounded, and amounts to every
nonnegative integer occurring on the diagonal.

## Encoding

* `Good T` says `T` obeys the greedy rule: `T(x,y)` is the least `c`
  completing no all-`c` square with `(x,y)` as upper right corner —
  which defines `T` uniquely, so `main` quantifies over all `T` with
  `Good T`.
* `main` states the conjecture: every `n` occurs on the diagonal,
  `∀ n, ∃ k, T k k = n`.
-/

namespace OMA.S_oeis_a401737

/-- `T` obeys the greedy rule of A401735: `T(x,y)` is the least
nonnegative `c` such that no `1 ≤ d ≤ min(x,y)` makes all of
`(x-d,y)`, `(x,y-d)`, `(x-d,y-d)` equal to `c`. -/
def Good (T : ℕ → ℕ → ℕ) : Prop :=
  ∀ x y : ℕ, IsLeast {c : ℕ | ¬∃ d : ℕ, 1 ≤ d ∧ d ≤ x ∧ d ≤ y ∧
    T (x - d) y = c ∧ T x (y - d) = c ∧ T (x - d) (y - d) = c} (T x y)

/-- The conjecture of A401737: for the greedy array `T`, `a(n)` exists
for every `n` — every nonnegative integer occurs on the diagonal. -/
theorem main :
    ∀ T : ℕ → ℕ → ℕ, Good T → ∀ n : ℕ, ∃ k : ℕ, T k k = n := by
  sorry

end OMA.S_oeis_a401737
