import Mathlib

/-!
# Projectors and idempotents

Source: https://mathoverflow.net/questions/406635

An `n × n` matrix `P` over a commutative ring `R` with identity is a projector if `P * P = P`.
Let `a k` be the coefficient of `X ^ (n - k)` in `det (X • 1 + P.map C)` for `0 ≤ k ≤ n` (so
`a 0 = 1`), and define `e (n - d)` inductively for `d = 0, ..., n` by `e n = a n` and
`e (n - d) = (1 - ∑ j < d, e (n - j)) * a (n - d)`.

`main` states that `e 0, ..., e n` form a complete system of pairwise orthogonal idempotents in
`R` such that `det (X • 1 + P.map C) = ∑ k, C (e k) * (X + 1) ^ k * X ^ (n - k)`.
-/

namespace OMA.S_mo_406635

/-- The coefficient of `X ^ (n - k)` in `det (X • 1 + P.map C)`. -/
noncomputable def charCoeff {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin n) (Fin n) R) (k : ℕ) : R :=
  ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) +
    P.map (Polynomial.C : R →+* Polynomial R)).det.coeff (n - k)

/-- Downward inductive construction `d ↦ e (n - d)` for `d ≤ n`. -/
noncomputable def rankIdempotentAux {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin n) (Fin n) R) : ℕ → R
  | 0 => charCoeff P n
  | d + 1 =>
      (1 - ∑ j : Fin (d + 1), rankIdempotentAux P j.val) * charCoeff P (n - (d + 1))

/-- The idempotent `e k` corresponding to projector rank `k` (`0 ≤ k ≤ n`). -/
noncomputable def rankIdempotent {n : ℕ} {R : Type*} [CommRing R]
    (P : Matrix (Fin n) (Fin n) R) (k : Fin (n + 1)) : R :=
  rankIdempotentAux P (n - k.val)

/-- For every idempotent `n × n` matrix `P` over a commutative ring `R`, `rankIdempotent P k`
(`0 ≤ k ≤ n`) are pairwise orthogonal idempotents summing to `1` that decompose
`det (X • 1 + P.map C)` into `(X + 1) ^ k * X ^ (n - k)`. -/
theorem main :
    ∀ (n : ℕ) {R : Type*} [CommRing R] (P : Matrix (Fin n) (Fin n) R),
      P * P = P →
      (∀ k : Fin (n + 1), rankIdempotent P k ^ 2 = rankIdempotent P k) ∧
      (∀ j k : Fin (n + 1), j ≠ k → rankIdempotent P j * rankIdempotent P k = 0) ∧
      (∑ k : Fin (n + 1), rankIdempotent P k = 1) ∧
      ((Polynomial.X : Polynomial R) • (1 : Matrix (Fin n) (Fin n) (Polynomial R)) +
          P.map (Polynomial.C : R →+* Polynomial R)).det =
        ∑ k : Fin (n + 1),
          Polynomial.C (rankIdempotent P k) * (Polynomial.X + 1) ^ k.val *
            Polynomial.X ^ (n - k.val) := by
  sorry

end OMA.S_mo_406635
