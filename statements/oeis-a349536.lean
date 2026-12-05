import Mathlib

/-!
# A349536: Consider a circle on the Z X Z lattice with radius equal to the Pythagorean
hypotenuse h(n) (A009003); a(n) = number of Pythagorean triples inside a Pi/4 sector of
the circle.

Source: https://oeis.org/A349536
Comment in the entry: "Number of Pythagorean triples with hypotenuse less than or equal
to the next one."

Conjecture (from the entry, formula section): "Conjecture: the increment is
a(n+1) - a(n) = 2^(m-1), where m is the sum of all powers of the Pythagorean primes
(A002144) in the factorization of hypotenuse h(n+1) (see Eckert for PPT). However,
starting from 58 the increment is 3."

Formalization notes.
* Offset 1. `IsHyp k` says k is the hypotenuse of a Pythagorean triangle,
  x^2 + y^2 = k^2 with x, y > 0 (A009003, all triples, not only primitive ones), and
  `h n` is the n-th such number (n ≥ 1): h 1 = 5, h 2 = 10, h 3 = 13, ...
* `T z` counts the Pythagorean triples with hypotenuse z inside the π/4 sector, that is
  the pairs 0 < x < y with x^2 + y^2 = z^2, and `a n` is the number of such triples with
  hypotenuse at most h n. This reproduces the data 1, 2, 3, 4, 5, 6, 8, 9, ...
* `m z` is the sum of the exponents of the primes p ≡ 1 (mod 4) (A002144) in z.
* The entry itself records an exception: the increment from a(58) to a(59) (hypotenuse
  h(59) = 125 = 5^3) is 3, not 2^(3-1). To state the conjecture with that acknowledged
  exception removed under any reading of "starting from 58", the formula is stated only
  for 1 ≤ n < 58. The increment is written in ℤ.
-/

namespace OMA.S_oeis_a349536

/-- k is the hypotenuse of a Pythagorean triangle. -/
def IsHyp (k : ℕ) : Prop := ∃ x < k, ∃ y < k, 0 < x ∧ 0 < y ∧ x ^ 2 + y ^ 2 = k ^ 2

/-- A009003(n), n ≥ 1: the n-th hypotenuse number. -/
noncomputable def h (n : ℕ) : ℕ := Nat.nth IsHyp (n - 1)

/-- Number of Pythagorean triples (x, y, z), 0 < x < y, with hypotenuse z. -/
def T (z : ℕ) : ℕ :=
  ((Finset.range z ×ˢ Finset.range z).filter
    (fun q => 0 < q.1 ∧ q.1 < q.2 ∧ q.1 ^ 2 + q.2 ^ 2 = z ^ 2)).card

/-- A349536(n): number of Pythagorean triples with 0 < x < y and hypotenuse at most h(n). -/
noncomputable def a (n : ℕ) : ℕ := ∑ z ∈ Finset.Icc 1 (h n), T z

/-- Sum of the exponents of the primes p ≡ 1 (mod 4) in the factorization of z. -/
def m (z : ℕ) : ℕ := ∑ p ∈ z.primeFactors.filter (fun p => p % 4 = 1), z.factorization p

theorem main : ∀ n : ℕ, 1 ≤ n → n < 58 →
    (a (n + 1) : ℤ) - a n = 2 ^ (m (h (n + 1)) - 1) := by
  sorry

end OMA.S_oeis_a349536
