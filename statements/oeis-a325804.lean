import Mathlib

/-!
# A325804: Kurkov's conjecture on the gaps of A325804

Source: https://oeis.org/A325804
Credit: @ivillar

Status: open conjecture (Mikhail Kurkov, Feb 20 2021)

A325804 (offset 1): positions of nonzero terms of Product_{k=0..floor(log_2(n))} (1 + A004718(floor(n/(2^k))));
data 0, 1, 3, 6, 7, 12, 14, 15, 24, 25, 28, 29, 30, 31, 48, ...

A004718 (offset 0): Per Nørgård's infinity sequence, a(2n) = -a(n), a(2n+1) = a(n) + 1, a(0) = 0.
A094373 (offset 0): expansion of (1-x-x^2)/((1-x)*(1-2*x)); data 1, 2, 3, 5, 9, 17, 33, ...

Conjecture (Mikhail Kurkov, Feb 20 2021): a(n) - a(n-1) belongs to A094373.

Formalization: `f m` is the product over k = 0, ..., floor(log_2 m) of 1 + A004718(floor(m / 2^k)), with
`Nat.log 2 m` for floor(log_2 m); for m = 0 this is the single factor 1 + A004718(0) = 1 (the PARI program of
the entry also sets f(0) = 1, and 0 = a(1) is in the data). `a n` (n ≥ 1) is the n-th number m ≥ 0 with
f(m) ≠ 0 (`Nat.nth`, counted from 0). A094373 is the sequence b whose ordinary generating function,
multiplied by (1-x)(1-2x), equals 1 - x - x^2 (over ℤ); this determines b. `main`: for every n ≥ 2 the
difference a(n) - a(n-1) (a is increasing) is a term of A094373.
-/

namespace OMA.S_oeis_a325804

open PowerSeries

/-- A004718: a(0) = 0, a(2n) = -a(n), a(2n+1) = a(n) + 1. -/
def A004718 (n : ℕ) : ℤ :=
  if h : n = 0 then 0
  else if n % 2 = 0 then -A004718 (n / 2) else A004718 (n / 2) + 1
termination_by n
decreasing_by all_goals omega

/-- Product_{k=0..floor(log_2(m))} (1 + A004718(floor(m/2^k))). -/
def f (m : ℕ) : ℤ := ∏ k ∈ Finset.range (Nat.log 2 m + 1), (1 + A004718 (m / 2 ^ k))

/-- A325804(n) (offset 1): the n-th position m ≥ 0 with f(m) ≠ 0. -/
noncomputable def a (n : ℕ) : ℕ := Nat.nth (fun m => f m ≠ 0) (n - 1)

/-- Kurkov's conjecture: every difference a(n) - a(n-1), n ≥ 2, is a term of A094373. -/
theorem main : ∀ b : ℕ → ℕ,
    PowerSeries.mk (fun n => (b n : ℤ)) * ((1 - X) * (1 - 2 * X)) = 1 - X - X ^ 2 →
      ∀ n, 2 ≤ n → ∃ k, b k = a n - a (n - 1) := by
  sorry

end OMA.S_oeis_a325804
