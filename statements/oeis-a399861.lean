import Mathlib

/-!
# OEIS A399861: a deterministic random Fibonacci sequence

Source: https://oeis.org/A399861
Credit: Sudharsan Rajendiran

A191232 is the sequence of binary digits obtained by concatenating the base-2 expansions of the
primes `2, 3, 5, 7, ...` (offset 1: `1, 0, 1, 1, 1, 0, ...`). A399861 has `a(0) = 1`, `a(1) = 0` and,
for `n >= 2`, `a(n) = a(n-1) + a(n-2)` if `A191232(n-1) = 1` and `a(n) = a(n-1) - a(n-2)` otherwise.
The entry conjectures that `lim_(n -> oo) |a(n)|^(1/n) = 1.1319882487943...` (A078416, Viswanath's
constant).

Conventions: `A191232(m)` is read off the concatenation of the (big-endian) binary expansions of the
first `m` primes, which has at least `m` digits. Viswanath's constant is given by its decimal
expansion as quoted in the entry: the conjecture is stated as the existence of the limit `L` of
`|a(n)|^(1/n)` (real power) with `1.1319882487943 <= L < 1.1319882487944`.
-/

namespace OMA.S_oeis_a399861

/-- The concatenation of the binary expansions (most significant digit first) of the first `K`
primes. -/
noncomputable def bits (K : ℕ) : List ℕ :=
  (List.range K).flatMap fun i => (Nat.digits 2 (Nat.nth Nat.Prime i)).reverse

/-- A191232(m), for `m >= 1`: the `m`-th binary digit of the concatenation of the primes in base 2. -/
noncomputable def d (m : ℕ) : ℕ :=
  (bits m).getD (m - 1) 0

/-- A399861(n). -/
noncomputable def a : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n + 2 => if d (n + 1) = 1 then a (n + 1) + a n else a (n + 1) - a n

theorem main :
    ∃ L : ℝ,
      Filter.Tendsto (fun n : ℕ => |(a n : ℝ)| ^ (1 / (n : ℝ))) Filter.atTop (nhds L) ∧
      (11319882487943 / 10 ^ 13 : ℝ) ≤ L ∧ L < 11319882487944 / 10 ^ 13 := by
  sorry

end OMA.S_oeis_a399861
