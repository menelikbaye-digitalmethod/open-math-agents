import Mathlib

/-!
# OEIS A323741: distance from an odd square to the preceding prime, under Legendre and Oppermann

Source: https://oeis.org/A323741

A323741: "a(n) = m-p where m = (2n+1)^2 and p is the largest prime < m."

Comment (Robert Israel, Sep 04 2019): "Legendre's conjecture implies a(n) <= 4*n. Oppermann's
conjecture implies a(n) <= 2*n."

Conventions.
* `a n = (2n+1)^2 - p` with `p = Nat.findGreatest Nat.Prime ((2n+1)^2 - 1)`, the largest prime
  `≤ (2n+1)^2 - 1`, i.e. the largest prime `< (2n+1)^2`. Offset 1. For `n ≥ 1` such a prime exists
  and is smaller than `(2n+1)^2`, so the natural-number subtraction is exact. (At `n = 0`, which
  is outside the sequence, `findGreatest` returns 0.) The definition reproduces the 32 DATA terms
  2, 2, 2, 2, 8, 2, 2, 6, 2, 2, 6, 6, 2, 2, 8, 2, 2, 2, 10, 12, 2, 8, 2, 2, 8, 6, 2, 20, 12, 2, 2, 6
  (checked with `#eval`).
* Legendre's conjecture: for every integer `k ≥ 1` there is a prime `p` with `k^2 < p < (k+1)^2`.
* Oppermann's conjecture: for every integer `x > 1` there is a prime between `x(x-1)` and `x^2`
  and a prime between `x^2` and `x(x+1)` (`x - 1` is exact since `x > 1`).
* Both implications of the comment are stated, as a conjunction, for all `n ≥ 1`. The two
  conjectures appear only as hypotheses; the statement does not assert them.

Credit: @kristianstoyl
-/

namespace OMA.S_oeis_a323741

/-- A323741: `a(n) = m - p` where `m = (2n+1)^2` and `p` is the largest prime `< m`. -/
def a (n : ℕ) : ℕ := (2 * n + 1) ^ 2 - Nat.findGreatest Nat.Prime ((2 * n + 1) ^ 2 - 1)

/-- Legendre's conjecture: there is a prime between `k^2` and `(k+1)^2` for every `k ≥ 1`. -/
def Legendre : Prop := ∀ k : ℕ, 1 ≤ k → ∃ p : ℕ, p.Prime ∧ k ^ 2 < p ∧ p < (k + 1) ^ 2

/-- Oppermann's conjecture: for every integer `x > 1` there is a prime between `x(x-1)` and `x^2`
and a prime between `x^2` and `x(x+1)`. -/
def Oppermann : Prop := ∀ x : ℕ, 1 < x →
  (∃ p : ℕ, p.Prime ∧ x * (x - 1) < p ∧ p < x ^ 2) ∧
  (∃ p : ℕ, p.Prime ∧ x ^ 2 < p ∧ p < x * (x + 1))

/-- "Legendre's conjecture implies a(n) <= 4*n. Oppermann's conjecture implies a(n) <= 2*n." -/
theorem main :
    (Legendre → ∀ n : ℕ, 1 ≤ n → a n ≤ 4 * n) ∧
    (Oppermann → ∀ n : ℕ, 1 ≤ n → a n ≤ 2 * n) := by sorry

end OMA.S_oeis_a323741
