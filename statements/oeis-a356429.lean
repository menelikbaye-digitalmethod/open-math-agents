import Mathlib

/-!
# OEIS A356429: Smallest m with A356428(m) = n, or -1 (never -1)

Source: https://oeis.org/A356429
Credit: Sudharsan Rajendiran

A356428 (offset 0): `a(0) = a(1) = 0`; for `n > 1`, `a(n)` is the number of distinct `gpf(x)`'s in
the iterations `x -> x - gpf(x)` starting at `n` and ending at `0`, where `gpf` is the greatest
prime factor (A006530). A356429(n) is the smallest `m` such that A356428(m) = `n`, or `-1` if there
is no such `m`. The entry (Jianing Song) conjectures that A356429(n) is never `-1`, i.e. every value
is attained by A356428. We state: for every `n` there is `m` with A356428(m) = `n`.

Conventions: `gpf x = (Nat.primeFactors x).sup id`. `gpfs f x` collects the greatest prime factors
along the iteration from `x`, with fuel `f`; the iteration stops when `x ≤ 1` (it reaches `0`, since
`x - gpf x` stays divisible by `gpf x` and is `0` when `x` is prime), and fuel `n` suffices because
`x` decreases by at least `2` at each step. Then A356428(n) = `(gpfs n n).card`.
-/

namespace OMA.S_oeis_a356429

/-- The greatest prime factor of `x` (`0` for `x ≤ 1`). -/
def gpf (x : ℕ) : ℕ := (Nat.primeFactors x).sup id

/-- The set of greatest prime factors met along `x -> x - gpf x`, with fuel `f`. -/
def gpfs : ℕ → ℕ → Finset ℕ
  | 0, _ => ∅
  | f + 1, x => if x ≤ 1 then ∅ else insert (gpf x) (gpfs f (x - gpf x))

/-- A356428(n). -/
def A356428 (n : ℕ) : ℕ := (gpfs n n).card

theorem main : ∀ n : ℕ, ∃ m : ℕ, A356428 m = n := by
  sorry

end OMA.S_oeis_a356429
