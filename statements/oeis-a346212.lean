import Mathlib

/-!
# OEIS A346212: consecutive squarefree numbers whose Kempner values differ by 2

Source: https://oeis.org/A346212
Credit: Sudharsan Rajendiran

A346212 lists the numbers `m` such that `|K(m+1) - K(m)| = 2` and both `m` and `m + 1` are
squarefree, where `K(m)` (A002034) is the Kempner function, the least `k` with `m ∣ k!`
(5, 14, 65, 77, 434, ...). The entry recalls Earls (2005): if `m > 2` solves `|K(m+1) - K(m)| = 1`,
then `m` or `m + 1` is not squarefree, and notes that there are no solutions of `K(m) = K(m+1)`
below `10^9`; it conjectures that the minimal difference `|K(m+1) - K(m)|` between consecutive
squarefree numbers `m` and `m + 1` is 2.

We state the conjecture in the range `m > 2` of Earls' observation (for `m = 1, 2` the difference
is 1, since `K(1) = 1`, `K(2) = 2`, `K(3) = 3`): for all `m > 2` with `m`, `m + 1` squarefree,
`|K(m+1) - K(m)| ≥ 2`, and the value 2 is attained (e.g. at `m = 5`).

Conventions: `K m = sInf {k | m ∣ k!}`; the difference is computed in `ℤ`.
-/

namespace OMA.S_oeis_a346212

/-- The Kempner function A002034: the least `k` with `m ∣ k!`. -/
noncomputable def K (m : ℕ) : ℕ := sInf {k : ℕ | m ∣ Nat.factorial k}

theorem main :
    (∀ m : ℕ, 2 < m → Squarefree m → Squarefree (m + 1) →
      2 ≤ |(K (m + 1) : ℤ) - K m|) ∧
    (∃ m : ℕ, 2 < m ∧ Squarefree m ∧ Squarefree (m + 1) ∧ |(K (m + 1) : ℤ) - K m| = 2) := by
  sorry

end OMA.S_oeis_a346212
