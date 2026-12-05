import Mathlib

/-!
# A070875: the ones of A309019 - A002487 sit at the terms of A070875

Source: https://oeis.org/A070875
Credit: @ivillar

Status: open conjecture (George Beck, Mar 26 2022).

A070875 (offset 0): numbers whose binary expansion is 1x100...0 where x = 0 or 1;
data 5, 7, 10, 14, 20, 28, 40, 56, 80, 112, 160, ... A number has this binary expansion exactly
when it equals (4 + 2*x + 1) * 2^k = (5 + 2*x) * 2^k with x in {0, 1} and k >= 0.

A309019 (offset 0): expansion of x * Product_{k>=0} (1 + x^(2^k) + x^(2^(k+1)) + x^(2^(k+2)));
the entry gives a(0) = 0, a(1) = 1, a(2n) = a(n), a(2n+1) = a(n-1) + a(n) + a(n+1) (n >= 1),
which determines it and is used here as its definition; data 0, 1, 1, 2, 1, 4, 2, 4, 1, 7, ...

A002487 (offset 0): Stern's diatomic series, s(0) = 0, s(1) = 1, s(2n) = s(n),
s(2n+1) = s(n) + s(n+1); data 0, 1, 1, 2, 1, 3, 2, 3, 1, 4, ...

Conjecture (George Beck, Mar 26 2022): a(n) = -1 + positions of the ones in
A309019(n+2) - A002487(n+2).

Formalization: the difference d(m) = A309019(m) - A002487(m) has the values
0, 0, 0, 0, 0, 1, 0, 1, 0, 3, 1, 2, 0, 5, 1, 3, ... for m = 0, 1, 2, ..., so the indices m with
d(m) = 1 begin 5, 7, 10, 14, 20, 28, which are the terms of A070875; the shift by 2 and the -1 in
the comment are the bookkeeping of a list that starts at m = 0 and is indexed from 1. Both
A070875 and the list of these indices are increasing, so the conjecture says that the set of
indices m with A309019(m) - A002487(m) = 1 is the set of terms of A070875, and this is what `main`
states. `A` and `s` are any functions satisfying the recurrences above (they determine them).
-/

namespace OMA.S_oeis_a070875

/-- The conjecture: A309019(m) - A002487(m) = 1 exactly when m is a term of A070875. -/
theorem main : ∀ A s : ℕ → ℕ,
    A 0 = 0 → A 1 = 1 →
    (∀ n : ℕ, A (2 * n) = A n) →
    (∀ n : ℕ, 1 ≤ n → A (2 * n + 1) = A (n - 1) + A n + A (n + 1)) →
    s 0 = 0 → s 1 = 1 →
    (∀ n : ℕ, s (2 * n) = s n) →
    (∀ n : ℕ, s (2 * n + 1) = s n + s (n + 1)) →
    ∀ m : ℕ, (A m : ℤ) - (s m : ℤ) = 1 ↔ ∃ x k : ℕ, x ≤ 1 ∧ m = (5 + 2 * x) * 2 ^ k := by
  sorry

end OMA.S_oeis_a070875
