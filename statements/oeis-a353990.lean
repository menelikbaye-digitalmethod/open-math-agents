import Mathlib

/-!
# OEIS A353990: coprime, not a(n-1)+1, and no common 1-bit with a(n-1)

Source: https://oeis.org/A353990
Credit: Sudharsan Rajendiran

A353990: `a(1) = 1`; for `n > 1`, `a(n)` is the smallest positive number that has not yet appeared
that is coprime to `a(n-1)`, does not equal `a(n-1) + 1`, and whose binary expansion has no 1-bit in
common with the binary expansion of `a(n-1)`. Scott R. Shannon (May 2022) conjectures that the
sequence is a permutation of the positive integers.

Conventions: no common 1-bit is `m &&& x = 0` (bitwise and on `ℕ`). `terms k` is the list
`[a(k+1), ..., a(1)]` (newest first). The offset is 1; the value at `n = 0` is junk and is excluded.
-/

namespace OMA.S_oeis_a353990

/-- The next term after the newest-first list `L` with last term `x = L.headD 0`. -/
noncomputable def next (L : List ℕ) : ℕ :=
  sInf {m : ℕ | 0 < m ∧ m ∉ L ∧ Nat.Coprime m (L.headD 0) ∧ m ≠ L.headD 0 + 1 ∧
    m &&& L.headD 0 = 0}

/-- `terms k = [a(k+1), ..., a(1)]`, newest first. -/
noncomputable def terms : ℕ → List ℕ
  | 0 => [1]
  | k + 1 => next (terms k) :: terms k

/-- A353990(n), for `n ≥ 1`. -/
noncomputable def a (n : ℕ) : ℕ := (terms (n - 1)).headD 0

/-- The sequence is a permutation of the positive integers. -/
theorem main : Set.BijOn a {n : ℕ | 1 ≤ n} {n : ℕ | 1 ≤ n} := by
  sorry

end OMA.S_oeis_a353990
