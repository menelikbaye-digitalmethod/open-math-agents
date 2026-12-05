import Mathlib

/-!
# A251414: `a(n) = (A251413(n) + 1) / 2`

Source: https://oeis.org/A251414
Credit: @trnorga

A251413 is the odd analog of the Yellowstone permutation: `b(1) = 1`, `b(2) = 3`, `b(3) = 5`,
and for `n > 3`, `b(n)` is the smallest odd number not occurring earlier having at least one
common factor with `b(n-2)` but none with `b(n-1)`. A251414 is `(b(n) + 1) / 2`, with data
`1, 2, 3, 5, 13, 11, 28, 4, 6, 18, ...` (offset 1).

The entry (N. J. A. Sloane, Dec 2014) states: Conjectured to be a permutation of the natural
numbers. We state that conjecture as surjectivity onto the positive integers: every `m >= 1`
equals `(b(n) + 1) / 2` for some `n >= 1`. The terms `b(n)` are all odd and pairwise distinct by
construction, so `(b(n) + 1) / 2` never repeats; surjectivity is therefore the whole content of
the permutation claim. No comment in the entry records a proof or a refutation.

Conventions: the earlier terms are kept newest first, so `b(n-1)` is the head of the list and
`b(n-2)` its second entry; a common factor means `1 < gcd`, no common factor means `gcd = 1`;
`next` is the `sInf` of the admissible candidates (that set is nonempty: `b(n-2)` times a prime
that does not divide `b(n-1)` and is unused is admissible).
-/

namespace OMA.S_oeis_a251414

/-- The term of A251413 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | Odd m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0) ∧ Nat.gcd m (l.headD 0) = 1}

/-- The first `k + 3` terms of A251413, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [5, 3, 1]
  | k + 1 => next (terms k) :: terms k

/-- A251413(n) for `n >= 1` (`b 0 = 0` is a placeholder outside the offset). -/
noncomputable def b (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

/-- A251414(n) = `(A251413(n) + 1) / 2` for `n >= 1` (`a 0 = 0` outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (b n + 1) / 2

theorem main : ∀ m : ℕ, 1 ≤ m → ∃ n : ℕ, 1 ≤ n ∧ a n = m := by
  sorry

end OMA.S_oeis_a251414
