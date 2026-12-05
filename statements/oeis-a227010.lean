import Mathlib

/-!
# OEIS A227010: Places n where A225867(n) = 4

Source: https://oeis.org/A227010
Credit: Sudharsan Rajendiran

A227010 lists the numbers `n` (with `n >= 6`, the offset of A225867) such that A225867(n) = 4,
where A225867(n) = max over `2 <= k <= (n-2)/2` of the number of divisors `d > 1` of `n + k` such
that `k` divides `n + d`. The entry notes that the proportion of prime terms among the first terms
tends to increase and conjectures that this proportion asymptotically tends to 1.

Conventions: `(n-2)/2` is the floor (natural division), as in the data; the divisors `d > 1` of
`n + k` are taken in `[2, n + k]`. A227010 has offset 1; here `a i = Nat.nth IsTerm i` is the
`(i+1)`-st term (`a 0 = 10`). The conjecture is stated as: the fraction of indices `i < N` with
`a i` prime tends to 1 as `N → ∞`.
-/

namespace OMA.S_oeis_a227010

/-- A225867(n) = max_{2 <= k <= (n-2)/2} #{d > 1 : d | n + k, k | n + d}. -/
def A225867 (n : ℕ) : ℕ :=
  (Finset.Icc 2 ((n - 2) / 2)).sup fun k =>
    ((Finset.Icc 2 (n + k)).filter (fun d => d ∣ n + k ∧ k ∣ n + d)).card

/-- `n` is a term of A227010. -/
def IsTerm (n : ℕ) : Prop := 6 ≤ n ∧ A225867 n = 4

/-- A227010(i+1): the `i`-th term (0-indexed). -/
noncomputable def a (i : ℕ) : ℕ := Nat.nth IsTerm i

open Classical in
theorem main :
    Filter.Tendsto
      (fun N : ℕ => (((Finset.range N).filter (fun i => (a i).Prime)).card : ℝ) / N)
      Filter.atTop (nhds 1) := by
  sorry

end OMA.S_oeis_a227010
