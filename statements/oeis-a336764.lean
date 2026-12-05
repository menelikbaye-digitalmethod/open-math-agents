import Mathlib

/-!
# OEIS A336764: maximum number of order 3 subsquares in a Latin square of order n

Source: https://oeis.org/A336764
Credit: @Timochouk

A subsquare of a Latin square is a submatrix, not necessarily made of adjacent rows and
columns, which is itself a Latin square (I. M. Wanless). A336764(n) is the largest number of
order `3` subsquares in a Latin square of order `n`. The known values are
`0, 0, 1, 0, 0, 4, 7` for `n = 1, …, 7`. The entry records the conjecture

  `a(3^n) = 9 * a(3^(n-1)) + 27^(n-1)`,

stated here for every `n ≥ 1`. For `n = 1` it reads `a(3) = 9 * a(1) + 1 = 1`, which holds.

Conventions. A Latin square of order `N` is a map `L : Fin N → Fin N → Fin N` that is
injective in each row and in each column. An order `3` subsquare is a pair of a `3`-set of
rows `R` and a `3`-set of columns `C` such that the `3 X 3` submatrix on `R × C` uses only `3`
symbols. Rows and columns of `L` have no repeated symbol, so such a submatrix is itself a
Latin square on those `3` symbols, and conversely every order `3` Latin subsquare uses exactly
`3` symbols. A subsquare is counted once for each pair `(R, C)`. `a N` is the largest count
over all Latin squares of order `N`. There are finitely many of them, so the supremum below
is a maximum. These definitions give `0, 0, 1, 0, 0` for `N = 1, …, 5`, as in the entry
(checked by an exhaustive search).

This file only states the conjecture; it proves nothing.
-/

namespace OMA.S_oeis_a336764

/-- A Latin square of order `N`: every row and every column has no repeated symbol. -/
def IsLatin {N : ℕ} (L : Fin N → Fin N → Fin N) : Prop :=
  (∀ i, Function.Injective (L i)) ∧ (∀ j, Function.Injective fun i => L i j)

/-- The number of order `3` subsquares of `L`: pairs of a `3`-set of rows and a `3`-set of
columns whose submatrix uses exactly `3` symbols. -/
def subsquares3 {N : ℕ} (L : Fin N → Fin N → Fin N) : ℕ :=
  (((Finset.univ : Finset (Fin N)).powersetCard 3 ×ˢ
      (Finset.univ : Finset (Fin N)).powersetCard 3).filter fun RC =>
    ((RC.1 ×ˢ RC.2).image fun p => L p.1 p.2).card = 3).card

/-- A336764(N): the largest number of order `3` subsquares in a Latin square of order `N`. -/
noncomputable def a (N : ℕ) : ℕ :=
  sSup {k : ℕ | ∃ L : Fin N → Fin N → Fin N, IsLatin L ∧ subsquares3 L = k}

/-- The conjecture recorded in A336764: `a(3^n) = 9 * a(3^(n-1)) + 27^(n-1)` for `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → a (3 ^ n) = 9 * a (3 ^ (n - 1)) + 27 ^ (n - 1) := by
  sorry

end OMA.S_oeis_a336764
