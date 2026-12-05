import Mathlib

/-!
# A specialization of symmetric polynomials is bijective (MathOverflow 181518)

Source: https://mathoverflow.net/questions/181518
Credit: Sudharsan Rajendiran

Let `Λ^d_n` be the space of symmetric polynomials in `n` variables in which every variable has
degree at most `d`. For integers `m > 1` and `N ≥ 1`, the specialization
`C : Λ^N_(mN) → Λ^(mN)_N` sends `x_(m(i-1)+j)` to `y_i` (`1 ≤ i ≤ N`, `1 ≤ j ≤ m`), i.e. each
block of `m` consecutive variables is conflated to one variable. The askers strongly suspect that
`C` is bijective; this is the statement below.

Formalization: coefficients in `ℂ` (the source does not fix a field). The `mN` variables are
indexed by `Fin (N * m)` and Mathlib's `finProdFinEquiv : Fin N × Fin m ≃ Fin (N * m)` sends
`(i, j)` to `j + m * i`, so the 0-indexed variable `m * i + j` goes to `y_i`. The map is
`MvPolynomial.rename`, and bijectivity is `Set.BijOn` between the two spaces.
-/

namespace OMA.S_mo_181518

open MvPolynomial

/-- `Λ^d_n`: symmetric polynomials in `n` variables with every partial degree at most `d`. -/
def Lam (d n : ℕ) : Set (MvPolynomial (Fin n) ℂ) :=
  {p | p.IsSymmetric ∧ ∀ i, p.degreeOf i ≤ d}

/-- The variable map: the `mN` variables are grouped in consecutive blocks of `m`. -/
def blk (N m : ℕ) (k : Fin (N * m)) : Fin N := (finProdFinEquiv.symm k).1

theorem main :
    ∀ m N : ℕ, 1 < m → 1 ≤ N →
      Set.BijOn (rename (blk N m) : MvPolynomial (Fin (N * m)) ℂ → MvPolynomial (Fin N) ℂ)
        (Lam N (N * m)) (Lam (m * N) N) := by
  sorry

end OMA.S_mo_181518
