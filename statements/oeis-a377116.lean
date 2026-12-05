import Mathlib

/-!
# A377116: the coefficient of sqrt(6) in (3 + sqrt(2) + sqrt(3))^n

Source: https://oeis.org/A377116 (OEIS Foundation, CC BY-SA 4.0).
Credit: @trnorga

OEIS name, offset 0: a(n) = coefficient of sqrt(6) in the expansion of
(3 + sqrt(2) + sqrt(3))^n.
Data: 0, 0, 2, 18, 128, 840, 5328, 33264, 206080, 1271808, ... (b-file A377116, n = 0..23).

Comment (Clark Kimberling): Conjecture: every prime divides a(n) for infinitely many n, and if
K(p) = (k(1), k(2), ...) is the maximal subsequence of indices n such that p divides a(n), then
the difference sequence of K(p) is eventually periodic; indeed, K(p) is purely periodic for the
first 4 primes, with respective period lengths 4, 5, 9, 10 and these periods:
p = 2: (2, 1, 1, 2); p = 3: (1, 4, 3, 8, 8); p = 5: (1, 6, 4, 1, 5, 7, 12, 12, 12);
p = 7: (1, 11, 5, 1, 18, 14, 4, 4, 2, 12).

Formalization notes.
* 1, sqrt(2), sqrt(3), sqrt(6) are linearly independent over Q, and multiplying
  A + B*sqrt(2) + C*sqrt(3) + D*sqrt(6) by 3 + sqrt(2) + sqrt(3) gives
  (3A + 2B + 3C) + (A + 3B + 3D)*sqrt(2) + (A + 3C + 2D)*sqrt(3) + (B + C + 3D)*sqrt(6).
  So the coefficient vectors of (3 + sqrt(2) + sqrt(3))^n are the iterates of `step` from
  (1, 0, 0, 0), and `a n` is the sqrt(6) coordinate. This reproduces the b-file.
* `main` transcribes the general part of the conjecture: for every prime p the set K(p) of
  indices n with p | a n is infinite, and the difference sequence of K(p) is eventually
  periodic. Eventual periodicity of the difference sequence of K(p) is equivalent to eventual
  periodicity of the indicator of K(p), which is how it is stated: there are N and T > 0 with
  p | a (n + T) iff p | a n for all n >= N.
* The printed gap blocks for p = 2, 3, 5, 7 are numerical data about the first four primes and
  are not restated; the claim formalized here is the conjecture's general part.
-/

namespace OMA.S_oeis_a377116

/-- Multiplication by `3 + sqrt 2 + sqrt 3` on coefficient vectors in the basis
`1, sqrt 2, sqrt 3, sqrt 6`. -/
def step (v : ℕ × ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ × ℕ :=
  (3 * v.1 + 2 * v.2.1 + 3 * v.2.2.1, v.1 + 3 * v.2.1 + 3 * v.2.2.2,
    v.1 + 3 * v.2.2.1 + 2 * v.2.2.2, v.2.1 + v.2.2.1 + 3 * v.2.2.2)

/-- Coefficient vector of `(3 + sqrt 2 + sqrt 3)^n` in the basis `1, sqrt 2, sqrt 3, sqrt 6`. -/
def coords (n : ℕ) : ℕ × ℕ × ℕ × ℕ := step^[n] (1, 0, 0, 0)

/-- A377116: the coefficient of `sqrt 6` in `(3 + sqrt 2 + sqrt 3)^n`. -/
def a (n : ℕ) : ℕ := (coords n).2.2.2

/-- Clark Kimberling's conjecture: for every prime `p` the indices `n` with `p | a n` form an
infinite set whose difference sequence is eventually periodic. -/
theorem main : ∀ p : ℕ, p.Prime →
    {n : ℕ | p ∣ a n}.Infinite ∧
      ∃ N T : ℕ, 0 < T ∧ ∀ n : ℕ, N ≤ n → (p ∣ a (n + T) ↔ p ∣ a n) := by
  sorry

end OMA.S_oeis_a377116
