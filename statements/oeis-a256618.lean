import Mathlib

/-!
# OEIS A256618: inverse of A121217 (least unused number not coprime to a(n-2))

Source: https://oeis.org/A256618
Credit: Sudharsan Rajendiran

A256618(n) is the index `i` such that `A121217(i) = n`, or `0` if no such `i` exists. Here A121217
(offset 1) is: `a(1) = 1`, `a(2) = 2`, `a(3) = 3`; for `n > 3`, `a(n)` is the smallest positive
integer which does not occur earlier in the sequence and which is not coprime to `a(n-2)`.
Reinhard Zumkeller conjectured (Apr 05 2015) that A121217 is a permutation of the positive
integers, in which case A256618 is its inverse permutation. We state the underlying conjecture:
A121217 is a bijection from `{n ≥ 1}` onto `{m ≥ 1}`.

Conventions: `terms k` is the list `[A121217(k+3), ..., A121217(1)]` (newest first), so `a(n-2)` is
the element at position `1` of the current list; not coprime means `gcd > 1`. The set in `next`
is nonempty since all terms from `a(2)` on are `≥ 2`, so unused multiples of `a(n-2)` exist.
`A121217 n` for `n ≥ 1` is the element at position `n - 1` of the reversed list `terms (n - 1)`;
the value at `0` is junk.
-/

namespace OMA.S_oeis_a256618

/-- The next term of A121217 after the list `l` of previous terms (newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ l ∧ 1 < Nat.gcd m (l.getD 1 0)}

/-- `terms k = [A121217(k+3), ..., A121217(1)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [3, 2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A121217(n) for `n ≥ 1`. -/
noncomputable def A121217 (n : ℕ) : ℕ := (terms (n - 1)).reverse.getD (n - 1) 0

theorem main : Set.BijOn A121217 {n : ℕ | 1 ≤ n} {m : ℕ | 1 ≤ m} := by
  sorry

end OMA.S_oeis_a256618
