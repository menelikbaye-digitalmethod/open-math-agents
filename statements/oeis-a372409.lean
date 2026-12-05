import Mathlib

/-!
# OEIS A372409: a Jacobi-symbol determinant with first row replaced by ones

Source: https://oeis.org/A372409
Credit: Sudharsan Rajendiran

A372409(n) (offset 2) is the determinant of the matrix obtained from [Jacobi(i-j, 2n+1)] with
0 < i, j < n by replacing all entries in the first row by 1; data 1, -1, 1, -3, 3, -8, -5, ...

Conjectures of Zhi-Wei Sun (verified for primes p < 2000):
* Conjecture 1: if p = 2n + 1 is prime with n > 1, then a(n) / floor((p-2)/3) equals
  (-1)^((p+3)/4) if p = 1 (mod 4), and (-1)^((h(-p)+1)/2) if p = 3 (mod 4), where h(-p) is the
  class number of Q(sqrt(-p)). Since floor((p-2)/3) ≥ 1, we state a(n) = floor((p-2)/3) * sign.
* Conjecture 2: for a prime p > 3, let S(p) (resp. T(p)) be obtained from [Jacobi(i+j, p)] with
  1 ≤ i, j ≤ (p-3)/2 (resp. 0 ≤ i, j ≤ (p-3)/2) by replacing all entries in the first row by 1.
  Then det S(p) = -det T(p) = 2^((p-5)/2) * s(p), with s(p) = (-1)^((p+3)/4) if p = 1 (mod 4) and
  (-1)^((h(-p)-1)/2) if p = 3 (mod 4).

Omission: the middle equality det S(p) = -det T(p) is false as printed (numerically
det T(p) = -2 det S(p) for every prime 5 ≤ p < 75, e.g. p = 5: det S = 1, det T = -2). We state
Conjecture 1 and the part det S(p) = 2^((p-5)/2) * s(p) of Conjecture 2, which hold numerically.

Conventions: indices are shifted to start at 0 (this leaves i - j unchanged; for S we use
Jacobi((i+1)+(j+1), p)); the first row is row 0. For a prime p = 3 (mod 4), -p is a fundamental
discriminant, so h(-p) equals the number of reduced primitive positive definite binary quadratic
forms a x^2 + b x y + c y^2 of discriminant b^2 - 4ac = -p, i.e. |b| ≤ a ≤ c with b ≥ 0 when
|b| = a or a = c (primitivity is automatic for squarefree discriminant). We use that count as the
definition of h(-p).
-/

namespace OMA.S_oeis_a372409

/-- A372409(n): det of [Jacobi(i-j, 2n+1)]_{0<i,j<n} with the first row replaced by ones. -/
def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (n - 1) =>
    if i.val = 0 then (1 : ℤ) else jacobiSym ((i : ℤ) - (j : ℤ)) (2 * n + 1)).det

/-- S(p): [Jacobi(i+j, p)]_{1 ≤ i,j ≤ (p-3)/2} with the first row replaced by ones. -/
def detS (p : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin ((p - 3) / 2) =>
    if i.val = 0 then (1 : ℤ) else jacobiSym (((i : ℤ) + 1) + ((j : ℤ) + 1)) p).det

/-- The number of reduced binary quadratic forms (a, b, c) of discriminant -p; this is the class
number h(-p) of Q(sqrt(-p)) for a prime p = 3 (mod 4). -/
noncomputable def h (p : ℕ) : ℕ :=
  ((Finset.Icc (1 : ℤ) p ×ˢ Finset.Icc (-(p : ℤ)) p ×ˢ Finset.Icc (1 : ℤ) p).filter
    (fun t : ℤ × ℤ × ℤ => t.2.1 ^ 2 - 4 * t.1 * t.2.2 = -(p : ℤ) ∧ |t.2.1| ≤ t.1 ∧ t.1 ≤ t.2.2 ∧
      ((|t.2.1| = t.1 ∨ t.1 = t.2.2) → 0 ≤ t.2.1))).card

/-- Sun's Conjecture 1 and the det S(p) part of Conjecture 2 for A372409. -/
theorem main :
    (∀ n : ℕ, 1 < n → (2 * n + 1).Prime →
      a n = (((2 * n + 1 - 2) / 3 : ℕ) : ℤ) *
        (if (2 * n + 1) % 4 = 1 then (-1 : ℤ) ^ ((2 * n + 1 + 3) / 4)
          else (-1 : ℤ) ^ ((h (2 * n + 1) + 1) / 2))) ∧
    (∀ p : ℕ, p.Prime → 3 < p →
      detS p = 2 ^ ((p - 5) / 2) *
        (if p % 4 = 1 then (-1 : ℤ) ^ ((p + 3) / 4) else (-1 : ℤ) ^ ((h p - 1) / 2))) := by
  sorry

end OMA.S_oeis_a372409
