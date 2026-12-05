import Mathlib

namespace OMA.S_mo_32704

/-- For the lower triangular Toeplitz matrix whose entry on subdiagonal `t` is
`a t`, take rows `k,...,n` and columns `1,...,k` (one-based). -/
def corner {R : Type*} (a : ℕ → R) (n k : ℕ) :
    Matrix (Fin (n + 1 - k)) (Fin k) R :=
  Matrix.of fun i j => a (k - 1 - j.val + i.val)

/-- The normalized gcd of all minors of order `m`. Enumerating ordered index
tuples includes sign changes and zero determinants from repeated indices,
which do not affect the gcd. -/
noncomputable def minorGcd {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    {u v : ℕ} (A : Matrix (Fin u) (Fin v) R) (m : ℕ) : R :=
  Finset.univ.gcd fun p : (Fin m → Fin u) × (Fin m → Fin v) =>
    (A.submatrix p.1 p.2).det

/-- Consecutive southwest Toeplitz corners have identical determinantal
divisors in every order up to the smaller column count. -/
theorem main : ∀ {R : Type*} [CommRing R] [NormalizedGCDMonoid R]
    (a : ℕ → R) (n k m : ℕ), 1 ≤ k → k ≤ n / 2 → m ≤ k - 1 →
    minorGcd (corner a n (k - 1)) m = minorGcd (corner a n k) m := by
  sorry

end OMA.S_mo_32704
