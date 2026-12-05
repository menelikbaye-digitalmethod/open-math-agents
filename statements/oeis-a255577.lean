import Mathlib

/-!
# A255577: Numbers n not coprime to 10 such that there exists an integer k > 1 where n^k contains
n as its last digits in base 10.

Source: https://oeis.org/A255577
Credit: @Squee451

Data: 2, 4, 5, 6, 8, 12, 16, 24, 25, 28, 32, 36, 44, 48, 52, 56, 64, 68, 72, 75, 76, 84, 88, 92, ...

Conjecture (in the entry's comments; the entry is by Seyed Ali Tavakoli-Nabavi, May 05 2015):
For n > 1, a(n) <= a(n-1) + 2^(ceiling(log_10(a(n))) + 1) (conjectured).

Conventions.
* `IsTerm m`: `m` is positive, not coprime to 10, and for some `k > 1` the last digits of `m^k`
  are the digits of `m`, i.e. `m^k mod 10^d = m` where `d` is the number of decimal digits of `m`.
* `a(n-1)` and `a(n)` are consecutive terms of the increasing sequence: two terms `x < y` with no
  term strictly between them. The statement quantifies over such pairs instead of over the index.
* `ceiling(log_10(y))` is `Nat.clog 10 y`, the least `e` with `y ≤ 10^e`.
  (For example the consecutive terms 96 and 104: `104 ≤ 96 + 2^(3+1)`.)
-/

namespace OMA.S_oeis_a255577

/-- Membership in A255577. -/
def IsTerm (m : ℕ) : Prop :=
  0 < m ∧ ¬ m.Coprime 10 ∧ ∃ k : ℕ, 1 < k ∧ m ^ k % 10 ^ (Nat.digits 10 m).length = m

theorem main : ∀ x y : ℕ, IsTerm x → IsTerm y → x < y →
    (∀ z : ℕ, x < z → z < y → ¬ IsTerm z) →
    y ≤ x + 2 ^ (Nat.clog 10 y + 1) := by
  sorry

end OMA.S_oeis_a255577
