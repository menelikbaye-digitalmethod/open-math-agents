import Mathlib

/-!
# OEIS A361504: Index of n in A359804, or -1 if n never appears there

Source: https://oeis.org/A361504
Credit: Sudharsan Rajendiran

A359804 (offset 1): `a(1) = 1`, `a(2) = 2`; thereafter let `p` be the smallest prime that does not
divide `a(n-2) * a(n-1)`; then `a(n)` is the smallest multiple of `p` that is not yet in the
sequence. A361504(n) (offset 1) is the index of `n` in A359804, or `-1` if `n` never appears there.
The OEIS entry conjectures that A361504 is a permutation of the natural numbers (the positive
integers, as the offset is 1).

Conventions: `terms k` lists the first `k + 2` terms of A359804, newest first; a multiple is taken
to be positive (the OEIS programs search `p, 2p, 3p, ...`). Terms of A359804 are distinct by
construction, so the index of `n` is the unique `k ≥ 1` with `A359804(k) = n`; we take the least
such `k` via `Nat.find`. The permutation conjecture is stated as `Set.BijOn` from the indices
`n ≥ 1` onto the positive integers (in particular the value `-1` never occurs). The definitions
reproduce the listed data of A359804 and A361504 (checked numerically).
-/

namespace OMA.S_oeis_a361504

/-- The smallest prime not dividing `x`. -/
noncomputable def leastNonDivPrime (x : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ x}

/-- The term of A359804 following the earlier terms `l` (listed newest first). -/
noncomputable def next (l : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ leastNonDivPrime (l.getD 1 0 * l.getD 0 0) ∣ m ∧ m ∉ l}

/-- The first `k + 2` terms of A359804, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [2, 1]
  | k + 1 => next (terms k) :: terms k

/-- A359804(n) for `n ≥ 1` (`A359804 0 = 0` is a placeholder outside the offset). -/
noncomputable def A359804 (n : ℕ) : ℕ :=
  if n = 0 then 0 else (terms n).reverse.getD (n - 1) 0

open Classical in
/-- A361504(n): the index of `n` in A359804, or `-1` if `n` never appears there. -/
noncomputable def a (n : ℕ) : ℤ :=
  if h : ∃ k : ℕ, 1 ≤ k ∧ A359804 k = n then ((Nat.find h : ℕ) : ℤ) else -1

theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {z : ℤ | 1 ≤ z} := by
  sorry

end OMA.S_oeis_a361504
