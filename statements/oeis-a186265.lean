import Mathlib

/-!
# OEIS A186265: zeros of a gcd-subtraction process with 2-periodic shift (-1)^k

Source: https://oeis.org/A186265
Credit: Sudharsan Rajendiran

Let `u(1) = 1` and `u(n) = |u(n-1) - gcd(u(n-1), n + f(n))|` for `n ≥ 2`, where `f(k) = (-1)^k`.
A186265 lists, in increasing order, the indices `k ≥ 1` with `u(k) = 0` (offset 1, so `a(1) = 2`).
The entry (Benoit Cloitre) states: it appears `a(n)` and `a(n) + 2` are twin primes for `n ≥ 7`.
We state this conjecture (the separate asymptotic conjecture `a(n) ~ c 2^n` is not included).

Conventions: `u : ℕ → ℤ` with the unused junk value `u 0 = 0`; the zero set is restricted to
`k ≥ 1`, and `a n` is its `(n-1)`-th element in increasing order via `Nat.nth` (so the claim also
implicitly asserts there are infinitely many zeros, which the process guarantees in practice).
-/

namespace OMA.S_oeis_a186265

/-- The shift `f(k) = (-1)^k`. -/
def f (k : ℕ) : ℤ := (-1) ^ k

/-- The process `u(1) = 1`, `u(n) = |u(n-1) - gcd(u(n-1), n + f(n))|` for `n ≥ 2` (`u 0` is junk). -/
def u : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | (n + 2) => |u (n + 1) - (Int.gcd (u (n + 1)) ((n + 2 : ℤ) + f (n + 2)) : ℤ)|

/-- A186265(n): the `n`-th index `k ≥ 1` (in increasing order) with `u(k) = 0`. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun k => 1 ≤ k ∧ u k = 0) (n - 1)

theorem main : ∀ n : ℕ, 7 ≤ n → (a n).Prime ∧ (a n + 2).Prime := by
  sorry

end OMA.S_oeis_a186265
