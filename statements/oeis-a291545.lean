import Mathlib

/-!
# OEIS A291545: smallest k > n with k(k-1)...(k-n+1) dividing (k+1)(k+2)...(2k-n)

Source: https://oeis.org/A291545
Credit: Sudharsan Rajendiran

A291545(n) (offset 1) is the smallest integer `k > n` such that
`(k+1)(k+2)...(2k-n) / (k(k-1)...(k-n+1))` is an integer. Jon E. Schoenfield (Aug 2017) observed
the lower bound `a(n) ≥ A104138(j) + j` with `j = floor((n+1)/2)`, where A104138(j) is the smallest
prime that is followed by `j` or more nonprimes, and conjectured that this bound is tight for all
`n > 6`, i.e. `a(n) = A104138(floor((n+1)/2)) + floor((n+1)/2)` for `n > 6`. We state this, with
`a(n)` expressed as the least element of the set of admissible `k` (`IsLeast`, so the statement
also asserts that this value is admissible).

Conventions: `Admissible n k` says `n < k` and `∏_{i=k-n+1..k} i` divides `∏_{i=k+1..2k-n} i`.
`A104138 j` is the least prime `p` with `p + 1, ..., p + j` all nonprime (it exists: take a prime
just below a run of `j` consecutive composites, e.g. below `(j+1)! + 2, ..., (j+1)! + j + 1`).
-/

namespace OMA.S_oeis_a291545

/-- `k > n` and `k(k-1)...(k-n+1)` divides `(k+1)(k+2)...(2k-n)`. -/
def Admissible (n k : ℕ) : Prop :=
  n < k ∧ (∏ i ∈ Finset.Icc (k - n + 1) k, i) ∣ ∏ i ∈ Finset.Icc (k + 1) (2 * k - n), i

/-- A104138(j): the smallest prime followed by `j` or more nonprimes. -/
noncomputable def A104138 (j : ℕ) : ℕ :=
  sInf {p : ℕ | p.Prime ∧ ∀ i ∈ Finset.Icc 1 j, ¬ (p + i).Prime}

theorem main : ∀ n : ℕ, 6 < n →
    IsLeast {k : ℕ | Admissible n k} (A104138 ((n + 1) / 2) + (n + 1) / 2) := by
  sorry

end OMA.S_oeis_a291545
