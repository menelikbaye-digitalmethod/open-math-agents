import Mathlib

/-!
# A308649: consecutive primes forming a triangle of area 2

Source: https://oeis.org/A308649

Name (from the entry): Primes prime(k) such that (prime(k), prime(k+1)), (prime(k+2), prime(k+3)),
(prime(k+4), prime(k+5)) form a triangle of area 2.

Claim (from the comments of the entry): Dickson's conjecture implies that the sequence is
infinite.

Formalization notes.
* prime(k) is `Nat.nth Nat.Prime k` (0-indexed here; the shift of index is irrelevant for the set
  of terms). The area of the triangle with vertices A, B, C is |det(B - A, C - A)| / 2, so the
  sequence is the set of primes prime(k) for which this area, computed exactly in the rationals,
  equals 2. The first terms of this set are 59, 739, 1601, 2777, ... as in the entry.
* Dickson's conjecture is stated in its standard form for linear forms: if k linear forms
  c_i m + b_i with integer coefficients and c_i >= 1 have no fixed prime divisor of their
  product (for every prime p some integer m makes the product not divisible by p), then there
  are infinitely many natural numbers m for which all c_i m + b_i are positive primes.
* The claim is the implication: Dickson's conjecture implies that the set is infinite.
-/

namespace OMA.S_oeis_a308649

/-- Dickson's conjecture for linear forms. -/
def Dickson : Prop :=
  ∀ (k : ℕ) (c b : Fin k → ℤ), (∀ i, 1 ≤ c i) →
    (∀ p : ℕ, p.Prime → ∃ m : ℤ, ¬ (p : ℤ) ∣ ∏ i, (c i * m + b i)) →
      Set.Infinite {m : ℕ | ∀ i, 0 < c i * m + b i ∧ (c i * m + b i).natAbs.Prime}

/-- prime(k), as an integer (0-indexed). -/
noncomputable def P (k : ℕ) : ℤ := (Nat.nth Nat.Prime k : ℤ)

/-- Twice the signed area of the triangle with vertices (prime(k), prime(k+1)),
(prime(k+2), prime(k+3)), (prime(k+4), prime(k+5)). -/
noncomputable def det (k : ℕ) : ℤ :=
  (P (k + 2) - P k) * (P (k + 5) - P (k + 1)) - (P (k + 4) - P k) * (P (k + 3) - P (k + 1))

/-- The terms of A308649. -/
def terms : Set ℕ :=
  {p | ∃ k : ℕ, p = Nat.nth Nat.Prime k ∧ ((|det k| : ℤ) : ℚ) / 2 = 2}

theorem main : Dickson → terms.Infinite := by
  sorry

end OMA.S_oeis_a308649
