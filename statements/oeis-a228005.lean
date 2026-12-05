import Mathlib

/-!
# OEIS A228005: Legendre-symbol determinants ((i^2+j^2+1)/p)

Source: https://oeis.org/A228005
Credit: Sudharsan Rajendiran

A228005(n) (offset 2) is the determinant of the `(p-1)/2 × (p-1)/2` matrix with `(i,j)`-entry the
Legendre symbol `((i^2 + j^2 + 1)/p)` (`1 ≤ i, j ≤ (p-1)/2`), where `p = p_n` is the n-th prime.
Zhi-Wei Sun conjectured, for every odd prime `p`:
* (main) `(a(n)/p) = ((2(-1)^((p-1)/2) - 4)/p)`;
* (i) for integers `c, d` not divisible by `p`, the determinant `S` of the
  `(p-1)/2 × (p-1)/2` matrix `(((i^2 + d j^2 + c)/p))_{1 ≤ i, j ≤ (p-1)/2}` satisfies
  `(S/p) = 1` if `(c/p) = 1, (d/p) = -1`; `(S/p) = (-1/p)` if `(c/p) = (d/p) = -1`;
  `(S/p) = (-2/p)` if `(-c/p) = (d/p) = 1`; and `(S/p) = (-6/p)` if `(-c/p) = -1, (d/p) = 1`;
* (ii) for `k = 1, 2` and `d` not divisible by `p`, the determinant `D_k(c)` of the
  `(p+1)/2 × (p+1)/2` matrix `(((i^k + d j^k + c)/p))_{0 ≤ i, j ≤ (p-1)/2}` satisfies
  `D_k(c) ≡ D_k(0) (mod p)` for every integer `c`.
All are stated as a conjunction, indexing by the odd prime `p` instead of by `n`.

Conventions: `legendreSym p` from Mathlib (value `0` on multiples of `p`); the determinants are
integer determinants of matrices indexed by `Fin m`, with `Fin m` index `i` standing for the
1-based index `i + 1` in the `(p-1)/2` case and for the 0-based index `i` in the `(p+1)/2` case.
-/

namespace OMA.S_oeis_a228005

/-- The determinant of `(((i^2 + d j^2 + c)/p))_{1 ≤ i, j ≤ (p-1)/2}`. -/
def detS (p : ℕ) [Fact p.Prime] (c d : ℤ) : ℤ :=
  (Matrix.of fun i j : Fin ((p - 1) / 2) =>
    legendreSym p (((i.val : ℤ) + 1) ^ 2 + d * ((j.val : ℤ) + 1) ^ 2 + c)).det

/-- A228005 at the prime `p`: `det (((i^2 + j^2 + 1)/p))_{1 ≤ i, j ≤ (p-1)/2}`. -/
def a (p : ℕ) [Fact p.Prime] : ℤ := detS p 1 1

/-- The determinant `D_k(c)` of `(((i^k + d j^k + c)/p))_{0 ≤ i, j ≤ (p-1)/2}`. -/
def detD (p : ℕ) [Fact p.Prime] (k : ℕ) (c d : ℤ) : ℤ :=
  (Matrix.of fun i j : Fin ((p + 1) / 2) =>
    legendreSym p ((i.val : ℤ) ^ k + d * (j.val : ℤ) ^ k + c)).det

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p ≠ 2 →
      legendreSym p (a p) = legendreSym p (2 * (-1) ^ ((p - 1) / 2) - 4) ∧
      (∀ c d : ℤ, ¬ (p : ℤ) ∣ c → ¬ (p : ℤ) ∣ d →
        (legendreSym p c = 1 → legendreSym p d = -1 → legendreSym p (detS p c d) = 1) ∧
        (legendreSym p c = -1 → legendreSym p d = -1 →
          legendreSym p (detS p c d) = legendreSym p (-1)) ∧
        (legendreSym p (-c) = 1 → legendreSym p d = 1 →
          legendreSym p (detS p c d) = legendreSym p (-2)) ∧
        (legendreSym p (-c) = -1 → legendreSym p d = 1 →
          legendreSym p (detS p c d) = legendreSym p (-6))) ∧
      (∀ k ∈ ({1, 2} : Finset ℕ), ∀ d : ℤ, ¬ (p : ℤ) ∣ d → ∀ c : ℤ,
        detD p k c d ≡ detD p k 0 d [ZMOD p]) := by
  sorry

end OMA.S_oeis_a228005
