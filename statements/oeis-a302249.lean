import Mathlib

/-!
# OEIS A302249: largest odd term conjecture

Source: https://oeis.org/A302249
Credit: @max-otc

Claim: a(14) = 63 and 63 is the largest odd term of A302249, where a(n) is the number of Gaussian-integer divisors (mod associates) of A279254(n), and A279254 lists the positive integers with a record number of Gaussian divisors.
Conventions: offset 1. Divisors mod associates are counted as z = x + yi with x ≥ 1, y ≥ 0 (one representative per associate class), and z divides n iff (x²+y²) divides n*x and n*y.
-/

namespace OMA.S_oeis_a302249

/-- Number of Gaussian divisors of `n` modulo associates (representatives x ≥ 1, y ≥ 0). -/
def gdiv (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n ×ˢ Finset.range (n + 1)).filter
    (fun p : ℕ × ℕ => (p.1 ^ 2 + p.2 ^ 2) ∣ n * p.1 ∧ (p.1 ^ 2 + p.2 ^ 2) ∣ n * p.2)).card

/-- `m` is a positive integer with a strictly record number of Gaussian divisors. -/
def IsRec (m : ℕ) : Prop :=
  0 < m ∧ ∀ k, 0 < k → k < m → gdiv k < gdiv m

/-- A279254 with offset 1. -/
noncomputable def A279254 (n : ℕ) : ℕ := Nat.nth IsRec (n - 1)

/-- A302249 with offset 1. -/
noncomputable def a (n : ℕ) : ℕ := gdiv (A279254 n)

theorem main : a 14 = 63 ∧ ∀ n, 1 ≤ n → Odd (a n) → a n ≤ 63 := by
  sorry

end OMA.S_oeis_a302249
