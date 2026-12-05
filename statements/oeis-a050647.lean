import Mathlib

/-!
# OEIS A050647: a(n+1)^3 is the next smallest cube ending with a(n)^3

Source: https://oeis.org/A050647 (Patrick De Geest, Jul 15 1999).
Conjecture (Frank Ellermann, Jun 11 2001): with b(n) = 10^(3^n - 1), i.e. 1, 100, 100000000, ...,
a(n) is the concatenation b(n-2) || a(n-1) for n > 1.

Definition: a(1) = 1, and a(n+1)^3 is the smallest cube greater than a(n)^3 whose decimal
expansion ends with the decimal expansion of a(n)^3. Data: 1, 11, 10011, 10000000010011, ...

Conventions:
- `Nat.digits 10` lists the digits from the least significant one, so ending with the decimal
  expansion of `y` is `List.IsPrefix` of digit lists.
- The cubes are of positive integers and cubing is strictly increasing, so the next smallest cube
  above a(n)^3 is x^3 for the least x > a(n) with that property.
- The concatenation of `u` and `v` in decimal is `u * 10 ^ (number of digits of v) + v`; here `v`
  is a positive integer, so it has no leading zeros. Offset 1.
-/

namespace OMA.S_oeis_a050647

/-- The decimal expansion of `x` ends with the decimal expansion of `y`. -/
def EndsWith (x y : ℕ) : Prop := Nat.digits 10 y <+: Nat.digits 10 x

/-- A050647, with `a 0 = 1` as a harmless placeholder below the offset. -/
noncomputable def a : ℕ → ℕ
  | 0 => 1
  | 1 => 1
  | n + 2 => sInf {x : ℕ | a (n + 1) < x ∧ EndsWith (x ^ 3) (a (n + 1) ^ 3)}

/-- Decimal concatenation of `u` followed by `v`. -/
def concat (u v : ℕ) : ℕ := u * 10 ^ (Nat.digits 10 v).length + v

/-- Ellermann's conjecture: a(n) = b(n-2) || a(n-1) for n > 1, where b(n) = 10^(3^n - 1). -/
theorem main : ∀ n : ℕ, 1 < n → a n = concat (10 ^ (3 ^ (n - 2) - 1)) (a (n - 1)) := by
  sorry

end OMA.S_oeis_a050647
