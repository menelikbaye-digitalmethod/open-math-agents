import Mathlib

/-!
# OEIS A337276: index of appearance of 2n in the Enots Wolley sequence A336957

Source: https://oeis.org/A337276 (and https://oeis.org/A336957)
Credit: @lightsmite

A337276(n) is the index at which `2n` appears in the Enots Wolley sequence A336957, or `-1` if `2n`
never appears. The entry states: "It is a strong conjecture that 2*n appears in A336957 for all odd
n, and it is known that 2^i does not appear for i>1." We state the conjecture: for every odd
`n ≥ 1`, `2n` is a term of A336957.

A336957 (offset 1) is the lexicographically earliest infinite sequence of distinct positive
numbers such that, for `n > 2`, `a(n)` has a common factor with `a(n-1)` but not with `a(n-2)`.

Formalization notes.
* The sequence is built greedily as in Theorem 1 of A336957 (N. J. A. Sloane et al., proved in the
  entry and its reference): `a(1) = 1`, `a(2) = 2`, and for `n > 2`, `a(n)` is the smallest `m` not
  yet in the sequence such that (i) `m` shares a prime with `a(n-1)`, (ii) `m` shares no prime with
  `a(n-2)`, and (iii) some prime of `m` does not divide `a(n-1)`. By that theorem this greedy
  sequence is the lexicographically earliest one of the name. Checked in Python: the construction
  reproduces the 20000 terms of the b-file of A336957 and all 71 listed terms of A337276
  (including the `-1` entries at `n = 2, 4, 8, 16`).
* `terms k` is the list of the first `k + 2` terms, newest first; `wolley n` (offset 1) reads term
  `n` from it (`terms n` already contains it). `next` uses `sInf`; the set is nonempty by
  Theorem 1, and a junk value could only make the statement harder, never vacuous.
-/

namespace OMA.S_oeis_a337276

/-- The next Enots Wolley term after the list `L` (newest first): the least `m` not in `L` with
`gcd(m, L[0]) > 1`, `gcd(m, L[1]) = 1`, and a prime factor of `m` not dividing `L[0]`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | m ∉ L ∧ 1 < Nat.gcd m (L.getD 0 0) ∧ Nat.gcd m (L.getD 1 0) = 1 ∧
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ ¬ p ∣ L.getD 0 0}

/-- The first `k + 2` terms of A336957, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A336957(n), the Enots Wolley sequence (offset 1). -/
noncomputable def wolley (n : ℕ) : ℕ := (terms n).reverse.getD (n - 1) 0

/-- A337276: for every odd `n`, `2n` appears in A336957. -/
theorem main : ∀ n : ℕ, Odd n → ∃ k : ℕ, 1 ≤ k ∧ wolley k = 2 * n := by
  sorry

end OMA.S_oeis_a337276
