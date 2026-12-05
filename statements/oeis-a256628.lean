import Mathlib

/-!
# OEIS A256628: inverse of A251622 (least unused number sharing a factor with a(n-1) or a(n-2))

Source: https://oeis.org/A256628
Credit: Sudharsan Rajendiran

A256628(n) is the index `i` such that `A251622(i) = n`, or `0` if no such `i` exists. Here A251622
(offset 1) is: `a(1) = 1`, `a(2) = 2`; for `n > 2`, `a(n)` is the smallest number not already used
which shares a factor with `a(n-1)` or `a(n-2)`. A251622 is conjectured to be a permutation of the
positive integers, in which case A256628 is its inverse permutation (Reinhard Zumkeller,
Apr 05 2015). We state the underlying conjecture: A251622 is a bijection from `{n ≥ 1}` onto
`{m ≥ 1}`.

Conventions: `terms k` is the list `[A251622(k+2), ..., A251622(1)]` (newest first), so `a(n-1)` and
`a(n-2)` are the elements at positions `0` and `1`; sharing a factor means `gcd > 1`. The set in
`next` is nonempty since `a(n-1) ≥ 2` for `n ≥ 3`. `A251622 n` for `n ≥ 1` is the element at
position `n - 1` of the reversed list `terms (n - 1)`; the value at `0` is junk.
-/

namespace OMA.S_oeis_a256628

/-- The next term of A251622 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ (1 < Nat.gcd m (l.getD 0 0) ∨ 1 < Nat.gcd m (l.getD 1 0))}

/-- `terms k = [A251622(k+2), ..., A251622(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A251622(n) for `n ≥ 1`. -/
noncomputable def A251622 (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn A251622 {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a256628
