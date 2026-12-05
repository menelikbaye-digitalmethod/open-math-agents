import Mathlib

/-!
# OEIS A394676: greedy sequence with no sum of four consecutive terms being a term

Source: https://oeis.org/A394676
Credit: Sudharsan Rajendiran

A394676 (offset 1): `a(1) = 1`, and `a(n+1)` is the smallest positive integer greater than `a(n)`
that avoids violating the condition that `a(k) + a(k+1) + a(k+2) + a(k+3)` is not a term. The
entry's Conjecture 1 is `a(n) ≤ floor((5n - 1)/4)` for all `n ≥ 1`; we state this conjecture.
(Conjecture 2 of the entry, about the lengths of runs of equality, does not specify the positions
of the runs precisely and is not stated.)

Conventions: `terms n` is the list `[a(1), ..., a(n)]`. Since the sequence is increasing and a sum
of four consecutive positive terms exceeds each of them, the condition can only be violated by a
new term equal to a sum of four consecutive earlier terms; so the term after a nonempty list `L`
is the least `m` greater than the last entry of `L` that differs from every
`L[k] + L[k+1] + L[k+2] + L[k+3]` with `k + 3 < L.length` (as in the entry's PARI program, which
forbids exactly these sums). `floor((5n - 1)/4)` is `(5 * n - 1) / 4` in `ℕ`.
-/

namespace OMA.S_oeis_a394676

/-- The least `m` greater than the last entry of `L` that is not a sum of four consecutive
entries of `L`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | L.getLastD 0 < m ∧
    ∀ k, k + 3 < L.length → L.getD k 0 + L.getD (k + 1) 0 + L.getD (k + 2) 0 + L.getD (k + 3) 0 ≠ m}

/-- `terms n = [a(1), ..., a(n)]`. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => terms (n + 1) ++ [next (terms (n + 1))]

/-- A394676(n) for `n ≥ 1` (offset 1; the value at `0` is a junk value). -/
noncomputable def a (n : ℕ) : ℕ := (terms n).getLastD 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ (5 * n - 1) / 4 := by
  sorry

end OMA.S_oeis_a394676
