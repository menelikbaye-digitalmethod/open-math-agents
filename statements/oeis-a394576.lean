import Mathlib

/-!
# OEIS A394576: increasing sequence avoiding sums of three consecutive terms

Source: https://oeis.org/A394576
Credit: Sudharsan Rajendiran

A394576 (offset 1): `a(1) = 1`; `a(n+1)` is the smallest positive integer greater than `a(n)` that
avoids violating the condition that no sum `a(k) + a(k+1) + a(k+2)` is a term. Conjecture 1 of the
entry: `a(n) ≤ floor((4n - 1)/3)`; this is what we state, for all `n ≥ 1`. (Conjecture 2 of the
entry, on stable blocks and gaps, is not stated: its notion of stable block is not defined
precisely enough, since `a(n) = floor((4n-1)/3)` also holds at isolated indices inside the gaps,
e.g. at `n = 6`.)

Conventions: since the sequence is increasing, a new sum of three consecutive terms is larger
than all terms so far, so the condition amounts to: `a(n+1)` is the least `m > a(n)` that is not
a sum of three consecutive earlier terms (this reproduces the first 2000 terms of the b-file).
`terms k` lists the first `k + 1` terms, newest first, and `triples l` lists the sums of three
consecutive entries of `l`.
-/

namespace OMA.S_oeis_a394576

/-- The sums of three consecutive entries of the list `l`. -/
def triples (l : List ℕ) : List ℕ :=
  (List.range (l.length - 2)).map fun i => l.getD i 0 + l.getD (i + 1) 0 + l.getD (i + 2) 0

/-- The term following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | l.headD 0 < m ∧ m ∉ triples l}

/-- The first `k + 1` terms of A394576, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A394576(n) for `n ≥ 1` (`a 0` is a junk value outside the offset). -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

theorem main : ∀ n : ℕ, 1 ≤ n → a n ≤ (4 * n - 1) / 3 := by
  sorry

end OMA.S_oeis_a394576
