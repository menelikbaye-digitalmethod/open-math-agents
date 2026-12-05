import Mathlib

/-!
# OEIS A395513: smallest point of largest density of a prime signature

Source: https://oeis.org/A395513
Credit: Sudharsan Rajendiran

Let `Q(s, k)` be the number of integers in `1..k` with prime signature `s`. A395513(n) is the
smallest `k ≥ 1` maximizing `Q(s, k)/k` for `s` the prime signature of A025487(n). The entry
(David A. Corneth, Apr 2026) says the listed values are conjectured. We state the conjecture for the
first nine terms: for `A025487(1..9) = 1, 2, 4, 6, 8, 12, 16, 24, 30` the smallest maximizers are
`1, 3, 4, 95, 8, 76, 16, 56, 7109105`. (From the tenth term on, the printed data appear shifted
by one index relative to A025487, so we do not state them.)

Conventions: the prime signature of `m` is the multiset of exponents in its factorization
(`1` has the empty signature); ratios are compared in `ℚ`; the maximization is over all `j ≥ 1`.
-/

namespace OMA.S_oeis_a395513

/-- The prime signature of `m`: the multiset of the exponents of its prime factors. -/
def sig (m : ℕ) : Multiset ℕ :=
  m.primeFactors.val.map m.factorization

/-- `Q N k`: the number of integers in `1..k` with the same prime signature as `N`. -/
def Q (N k : ℕ) : ℕ :=
  ((Finset.Icc 1 k).filter (fun m => sig m = sig N)).card

/-- The pairs `(A025487(n), A395513(n))` for `n = 1..9`. -/
def pairs : List (ℕ × ℕ) :=
  [(1, 1), (2, 3), (4, 4), (6, 95), (8, 8), (12, 76), (16, 16), (24, 56), (30, 7109105)]

theorem main :
    ∀ p ∈ pairs,
      IsLeast {k : ℕ | 1 ≤ k ∧ ∀ j : ℕ, 1 ≤ j → (Q p.1 j : ℚ) / j ≤ (Q p.1 k : ℚ) / k} p.2 := by
  sorry

end OMA.S_oeis_a395513
