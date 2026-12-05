import Mathlib

/-!
# A262536: Sun's conjectures on x^n + y^n - z^n

Source: https://oeis.org/A262536
Credit: @jarrettbranch

A262536 lists the positive integers `z` with `pi(x^3+y^3) = pi(z^3)` for some `0 < x <= y < z`.
The entry records Zhi-Wei Sun's conjecture:
*(i) For any integers n > 3 and x,y,z > 0 with {x,y} not equal to {1,z}, we have
|x^n+y^n-z^n| >= 2^n-2, unless n = 5, {x,y} = {13,16} and z = 17.
(ii) For any integer n > 3 and x,y,z > 0 with {x,y} not containing z, there is a prime p with
x^n+y^n < p < z^n or z^n < p < x^n+y^n, unless n = 5, {x,y} = {13,16} and z = 17.
(iii) For any integers n > 3, x > y >= 0 and z > 0 with x not equal to z, there always exists a
prime p with x^n-y^n < p < z^n or z^n < p < x^n-y^n.*

Conventions:
* `main` is the conjunction of (i), (ii) and (iii). Unordered pairs are compared as `Sym2 ℕ`
  (`s(x, y) = s(1, z)`), and "`{x,y}` does not contain `z`" is `x ≠ z ∧ y ≠ z`.
* In (i) the absolute value is taken in `ℤ`. In (iii) `x > y` makes `x^n - y^n` a positive natural
  number, so natural subtraction is exact.
-/

namespace OMA.S_oeis_a262536

/-- The single exception `n = 5`, `{x, y} = {13, 16}`, `z = 17` of parts (i) and (ii). -/
def Exception (n x y z : ℕ) : Prop := n = 5 ∧ s(x, y) = s(13, 16) ∧ z = 17

/-- There is a prime strictly between `a` and `b` (in either order). -/
def PrimeBetween (a b : ℕ) : Prop := ∃ p : ℕ, p.Prime ∧ ((a < p ∧ p < b) ∨ (b < p ∧ p < a))

/-- Sun's conjecture (OEIS A262536), parts (i), (ii) and (iii). -/
theorem main :
    (∀ n x y z : ℕ, 3 < n → 0 < x → 0 < y → 0 < z → s(x, y) ≠ s(1, z) → ¬ Exception n x y z →
      (2 : ℤ) ^ n - 2 ≤ |(x : ℤ) ^ n + (y : ℤ) ^ n - (z : ℤ) ^ n|) ∧
    (∀ n x y z : ℕ, 3 < n → 0 < x → 0 < y → 0 < z → x ≠ z → y ≠ z → ¬ Exception n x y z →
      PrimeBetween (x ^ n + y ^ n) (z ^ n)) ∧
    (∀ n x y z : ℕ, 3 < n → y < x → 0 < z → x ≠ z → PrimeBetween (x ^ n - y ^ n) (z ^ n)) := by
  sorry

end OMA.S_oeis_a262536
