import Mathlib

/-!
# OEIS A397501: set partitions of {0..n} with power-of-2 binomial block sums

Source: https://oeis.org/A397501
Credit: Sudharsan Rajendiran

A397501(n) (offset 0) is the number of set partitions of `{0, ..., n}` in which, for every part `P`,
the sum of `binomial(n, k)` over `k` in `P` is a power of 2. The entry conjectures, for odd `n`,
`a(n) = 2^((n - 1)/2) + 1 + A397551(n)`, where A397551(n) is the number of repeated subset sums
among `binomial(n, 0), ..., binomial(n, floor((n - 1)/2))`, i.e. the number of subset-sum values
that admit at least two distinct representations (as sums over distinct subsets of indices).

Conventions: set partitions of `{0, ..., n}` are `Finpartition (Finset.range (n + 1))`; powers of 2
are `2^e` with `e : ℕ` (so `1` counts). For `n` odd, `floor((n-1)/2) = (n-1)/2` in `ℕ`. The subsets
in A397551 are the subsets of the index set `{0, ..., (n-1)/2}`, the empty subset included (sum 0).
We checked numerically that these definitions reproduce the data of both sequences (A397501 for
`n <= 13` by direct count, A397551 for `n <= 29`) and that the conjecture holds for all odd `n`
in the data (`n <= 47`). The conjecture is stated for every odd `n`.
-/

namespace OMA.S_oeis_a397501

open Classical in
/-- A397501(n): set partitions of `{0, ..., n}` whose parts all have power-of-2 binomial sums. -/
noncomputable def a (n : ℕ) : ℕ :=
  (Finset.univ.filter (fun P : Finpartition (Finset.range (n + 1)) =>
    ∀ p ∈ P.parts, ∃ e : ℕ, ∑ k ∈ p, Nat.choose n k = 2 ^ e)).card

/-- The subset sums of `binomial(n, i)` over subsets `S` of `{0, ..., (n-1)/2}`. -/
def ssum (n : ℕ) (S : Finset ℕ) : ℕ := ∑ i ∈ S, Nat.choose n i

/-- A397551(n): the number of subset-sum values of `binomial(n, 0), ..., binomial(n, (n-1)/2)`
with at least two distinct representing subsets. -/
def A397551 (n : ℕ) : ℕ :=
  (((Finset.range ((n - 1) / 2 + 1)).powerset.image (ssum n)).filter (fun σ =>
    2 ≤ ((Finset.range ((n - 1) / 2 + 1)).powerset.filter (fun S => ssum n S = σ)).card)).card

theorem main : ∀ n : ℕ, Odd n → a n = 2 ^ ((n - 1) / 2) + 1 + A397551 n := by
  sorry

end OMA.S_oeis_a397501
