import Mathlib

/-!
# OEIS A368460: terms of A368458 between consecutive prime squares

Source: https://oeis.org/A368460
Credit: Sudharsan Rajendiran

The Bacher number `Bacher(n)` (A368207) is the number of representations `n = w*x + y*z` with
`w, x, y, z ≥ 0` and `max(w, x) < min(y, z)`. Let `b(n) = 2*(Bacher(n) - sigma(n)) + n + 1`;
A368458 lists the `k` with `b(k) > 0`, and A368460(n) is the number of terms `k` of A368458 with
`prime(n)^2 ≤ k < prime(n+1)^2`. Peter Luschny conjectured that `a(n) > 1` for all `n ≥ 5`.

Conventions: `prime(n)` is `Nat.nth Nat.Prime (n - 1)` (so `prime(1) = 2`). The entry phrases the
conjecture first in terms of `j` with `b(j) > 0` in the interval, and then says: in other words,
`a(n) > 1` for `n ≥ 5`; we state this explicit form. Representations are counted as ordered
quadruples `(w, x, y, z)`; all entries are at most `n` since `y, z ≥ 1`. The definition reproduces
the Bacher numbers and the first 12 terms of A368460.
-/

namespace OMA.S_oeis_a368460

/-- The Bacher number of `n` (A368207). -/
def bacher (n : ℕ) : ℕ :=
  ((Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ Finset.range (n + 1) ×ˢ
      Finset.range (n + 1)).filter
    (fun q => q.1 * q.2.1 + q.2.2.1 * q.2.2.2 = n ∧ max q.1 q.2.1 < min q.2.2.1 q.2.2.2)).card

/-- `b(n) = 2*(Bacher(n) - sigma(n)) + n + 1` (A368457). -/
def b (n : ℕ) : ℤ := 2 * ((bacher n : ℤ) - (∑ d ∈ n.divisors, d : ℕ)) + n + 1

/-- The `n`-th prime, `prime(1) = 2`. -/
noncomputable def prime (n : ℕ) : ℕ := Nat.nth Nat.Prime (n - 1)

/-- A368460(n): the number of `k` with `prime(n)^2 ≤ k < prime(n+1)^2` and `b(k) > 0`. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Ico (prime n ^ 2) (prime (n + 1) ^ 2)).filter (fun k => 0 < b k)).card

/-- Conjecture: `a(n) > 1` for all `n ≥ 5`. -/
theorem main : ∀ n : ℕ, 5 ≤ n → 1 < a n := by
  sorry

end OMA.S_oeis_a368460
