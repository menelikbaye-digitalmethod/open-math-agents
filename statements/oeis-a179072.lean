import Mathlib

/-!
# OEIS A179072: Chapman's evil determinants II

Source: https://oeis.org/A179072
Credit: Sudharsan Rajendiran

A179072(n) is the determinant of the `k × k` matrix with `(i, j)`-entry `L((i+j)/p)`
(`1 ≤ i, j ≤ k`), where `L(·/p)` is the Legendre symbol modulo `p` and `p = p_n = 2k + 1` is the
`n`-th prime (offset 2). Following R. K. Guy, one of Chapman's conjectures on the distribution of
quadratic residues is that if `3 < p_n ≡ 3 (mod 4)` then `a(n) = 0`. We state this for every such
prime `p`.

Conventions: the matrix is indexed by `Fin k` with `k = (p - 1)/2`; the entry at `(i, j)` is
`legendreSym p (i + 1 + (j + 1))`, i.e. the `1`-based indices `i + 1`, `j + 1` are used.
-/

namespace OMA.S_oeis_a179072

/-- The `k × k` matrix `(L((i+j)/p))_{1 ≤ i, j ≤ k}` with `k = (p - 1)/2`. -/
def chapmanMatrix (p : ℕ) [Fact p.Prime] : Matrix (Fin ((p - 1) / 2)) (Fin ((p - 1) / 2)) ℤ :=
  Matrix.of fun i j => legendreSym p (((i : ℕ) + 1 + ((j : ℕ) + 1) : ℕ) : ℤ)

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], 3 < p → p % 4 = 3 → (chapmanMatrix p).det = 0 := by
  sorry

end OMA.S_oeis_a179072
