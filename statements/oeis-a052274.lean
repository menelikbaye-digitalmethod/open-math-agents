import Mathlib

/-!
# A052274: Mathar's formulas for the number of distinct 5th powers modulo prime powers

Source: https://oeis.org/A052274
Credit: @ivillar

Status: open conjecture (R. J. Mathar, Oct 22 2017), as listed in the entry.

A052274 (offset 1, N. J. A. Sloane, Feb 05 2000): number of distinct 5th powers mod n; data 1, 2,
3, 3, 5, 6, 7, 5, 7, 10, 3, 9, 13, 14, 15, 9, 17, ...

Formula section of the entry (R. J. Mathar, Oct 22 2017):
  Conjecture: a(5^e) = 1+floor[(5-1)*5^(e+3)/(5^5-1)] if e == {0,2,3,4} (mod 5).
  a(5^e) = 5+floor[(5-1)*5^(e+3)/(5^5-1)] if e==1 (mod 5).
  Conjecture: a(p^e) = 1+floor[(p-1)*p^(e+4)/{gcd(p-1,5)*(p^5-1)}] for primes p<>5.

Formalization notes:
* `a n` is the number of elements of the image of x -> x^5 on `ZMod n` (the residues mod n).
* floor of a quotient of positive integers is the natural division `/`.
* e == {0,2,3,4} (mod 5) is e % 5 ≠ 1. The formulas are stated for every exponent e >= 0
  (for e = 0 both sides are 1).
* `main` is the conjunction of the three formulas.
-/

namespace OMA.S_oeis_a052274

/-- A052274(n): the number of distinct 5th powers modulo n. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card (Set.range (fun x : ZMod n => x ^ 5))

/-- Mathar's conjectures for a(5^e) and for a(p^e), p a prime other than 5. -/
theorem main :
    (∀ e : ℕ, e % 5 ≠ 1 → a (5 ^ e) = 1 + (5 - 1) * 5 ^ (e + 3) / (5 ^ 5 - 1)) ∧
    (∀ e : ℕ, e % 5 = 1 → a (5 ^ e) = 5 + (5 - 1) * 5 ^ (e + 3) / (5 ^ 5 - 1)) ∧
    (∀ p e : ℕ, p.Prime → p ≠ 5 →
      a (p ^ e) = 1 + (p - 1) * p ^ (e + 4) / (Nat.gcd (p - 1) 5 * (p ^ 5 - 1))) := by
  sorry

end OMA.S_oeis_a052274
