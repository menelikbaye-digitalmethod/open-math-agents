import Mathlib

/-!
# A226617: Smallest positive integer k (or 0 if no such k) with a primitive cycle of positive integers, n of which are odd including 1, under iteration by the Collatz-like 3x+k function.

Source: https://oeis.org/A226617
Credit: @ssepic

The conjecture (comment section): "Conjecture: a(n)>0 for all n." The sequence has offset 1.

Definitions from the entry: for odd `k`, the 3x+k function is `T_k(x) = x/2` if `x` is even and
`T_k(x) = (3x+k)/2` if `x` is odd (for odd `k` and odd `x`, `3x+k` is even, so the division
is exact). A cycle is primitive if its elements are not a common multiple of the elements of
another cycle. `a(n)` is the least positive `k` such that `T_k` has a primitive cycle of
positive integers which contains `1` and has exactly `n` odd elements, and `a(n) = 0` if there
is none. So `a(n) > 0` says that such a `k` exists.

The cycle containing `1` is the orbit of `1` under `T_k`, which must return to `1`: its length
is `Function.minimalPeriod (T k) 1`, which is positive exactly when `1` is periodic, and its
elements are `(T k)^[i] 1` for `i` below that length (they are pairwise distinct). Starting
from `1` with `k > 0`, all these elements are positive integers. A cycle containing `1` is
automatically primitive: if all its elements were multiples `d * y` of the elements `y` of
another cycle, then `d` would divide `1`, so `d = 1` and the two cycles would coincide.
(As in the entry, `k` ranges over the odd numbers, for which `T_k` is the stated function.)
-/

namespace OMA.S_oeis_a226617

/-- The Collatz-like 3x+k function `T_k` (meant for odd `k`). -/
def T (k : ℕ) (x : ℕ) : ℕ :=
  if x % 2 = 0 then x / 2 else (3 * x + k) / 2

/-- `a(n) > 0` for all `n ≥ 1`: for every `n ≥ 1` there is an odd `k` such that `1` lies on a
cycle of `T_k` with exactly `n` odd elements. -/
theorem main : ∀ n : ℕ, 0 < n →
    ∃ k : ℕ, Odd k ∧ 0 < Function.minimalPeriod (T k) 1 ∧
      ((Finset.range (Function.minimalPeriod (T k) 1)).filter
        (fun i => Odd ((T k)^[i] 1))).card = n := by
  sorry

end OMA.S_oeis_a226617
