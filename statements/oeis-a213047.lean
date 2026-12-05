import Mathlib

/-!
# OEIS A213047: primes p = prime(n) with A212990(n) > p

Source: https://oeis.org/A213047
Credit: Sudharsan Rajendiran

A212990(n) is the number of iterations needed to reach 1 when computing repeatedly absolute
values of differences of the sequence 2, prime(n), prime(n+1), ... (i.e. the index of the first
difference row whose leading term is 1), or 0 if 1 is never reached. A213047 lists the primes
prime(n) with A212990(n) > prime(n). The entry (Vladimir Shevelev, 2012) conjectures: on every
interval [1, N] the numbers m with A212990(m) <= prime(m) are in the majority. We state: for every
N >= 1, more than half of the m in [1, N] satisfy A212990(m) <= prime(m).

Conventions: prime(m) = Nat.nth Nat.Prime (m - 1). A212990 has offset 2 in OEIS; for m = 1 we use
the same definition (start 2, 2, 3, 5, ...), which gives A212990(1) = 2 <= prime(1), matching the
literal interval [1, N]. Row 0 is the starting sequence; the iteration count is the least i >= 1
with row i having leading term 1.
-/

namespace OMA.S_oeis_a213047

/-- row n i j: entry j of the i-th sequence of absolute differences, starting from
2, prime(n), prime(n+1), ... -/
noncomputable def row (n : ℕ) : ℕ → ℕ → ℕ
  | 0, j => if j = 0 then 2 else Nat.nth Nat.Prime (n - 1 + (j - 1))
  | i + 1, j => Int.natAbs ((row n i (j + 1) : ℤ) - (row n i j : ℤ))

open Classical in
/-- A212990(n): the least i >= 1 such that row i starts with 1, or 0 if there is none. -/
noncomputable def A212990 (n : ℕ) : ℕ :=
  if h : ∃ i, 1 ≤ i ∧ row n i 0 = 1 then Nat.find h else 0

theorem main : ∀ N : ℕ, 1 ≤ N →
    N < 2 * ((Finset.Icc 1 N).filter (fun m => A212990 m ≤ Nat.nth Nat.Prime (m - 1))).card := by
  sorry

end OMA.S_oeis_a213047
