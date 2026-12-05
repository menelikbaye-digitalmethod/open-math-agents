import Mathlib

/-!
# A376925: largest coprime sum x + y with x, y, x + y all prime(n)-smooth

Source: https://oeis.org/A376925

A376925 (offset 1; data 2, 9, 128, 4375, 18225, ...): a(n) is the largest number that can be
written as x + y with x and y coprime and such that each of x, y, and x + y are
prime(n)-smooth.

Claim formalized (the entry's comment): a(2) = 9 corresponds to Catalan's conjecture
(Mihăilescu's theorem). That is, for prime(2) = 3: the largest number x + y with x, y coprime
and x, y, x + y all 3-smooth is 9 (attained by 8 + 1 = 9). Only this value a(2) = 9 is
formalized; Catalan's conjecture itself and the other terms are not.

Conventions:
* `m` is `p`-smooth when `m` is a positive integer all of whose prime factors are at most `p`
  (as in A003586, which starts at 1). So `x` and `y` are positive integers.
* prime(n) is `Nat.nth Nat.Prime (n - 1)` (offset 1: prime(1) = 2, prime(2) = 3).
* Coprime means `Nat.Coprime x y`, i.e. `gcd x y = 1`.
* The largest number of a set is expressed with `IsGreatest`: 9 is in the set and bounds it.
-/

namespace OMA.S_oeis_a376925

/-- `m` is `p`-smooth: `m` is positive and every prime factor `q` of `m` satisfies `q ≤ p`. -/
def IsSmooth (p m : ℕ) : Prop := 0 < m ∧ ∀ q : ℕ, q.Prime → q ∣ m → q ≤ p

/-- The numbers `x + y` with `x`, `y` coprime and `x`, `y`, `x + y` all `prime(n)`-smooth,
where `prime(n) = Nat.nth Nat.Prime (n - 1)`. -/
def Sums (n : ℕ) : Set ℕ :=
  {s | ∃ x y : ℕ, Nat.Coprime x y ∧ IsSmooth (Nat.nth Nat.Prime (n - 1)) x ∧
    IsSmooth (Nat.nth Nat.Prime (n - 1)) y ∧ IsSmooth (Nat.nth Nat.Prime (n - 1)) (x + y) ∧
    s = x + y}

/-- `a(2) = 9`: the largest number in `Sums 2` is `9`. -/
theorem main : IsGreatest (Sums 2) 9 := by
  sorry

end OMA.S_oeis_a376925
