import Mathlib

/-!
# OEIS A182205: the amusical-permutation trajectory of 40 never repeats

Source: https://oeis.org/A182205
Credit: Sudharsan Rajendiran

A182205 is the trajectory of `40` under the map of A006368 (the amusical permutation of the
nonnegative integers): `a(0) = 40` and `a(n+1) = A006368(a(n))` (offset 0). The entry states that,
like for the iterations with starting points 8 or 14, it is conjectured that this trajectory never
repeats. We state that the terms are pairwise distinct: `a(i) = a(j)` implies `i = j`.

Conventions: A006368 is given by `a(2n) = 3n`, `a(4n+1) = 3n+1`, `a(4n-1) = 3n-1`; we write it as
`3m/2` for even `m`, `3(m div 4) + 1` for `m ≡ 1 (mod 4)` and `3(m div 4) + 2` for `m ≡ 3 (mod 4)`
(the last since `4n - 1 = 4(n-1) + 3` maps to `3n - 1 = 3(n-1) + 2`).
-/

namespace OMA.S_oeis_a182205

/-- A006368, the amusical permutation of the nonnegative integers. -/
def g (m : ℕ) : ℕ :=
  if m % 2 = 0 then 3 * m / 2 else if m % 4 = 1 then 3 * (m / 4) + 1 else 3 * (m / 4) + 2

/-- A182205(n): the `n`-th iterate of A006368 starting at `40`. -/
def a (n : ℕ) : ℕ := g^[n] 40

/-- Conjecture: the trajectory of `40` never repeats. -/
theorem main : ∀ i j : ℕ, a i = a j → i = j := by
  sorry

end OMA.S_oeis_a182205
