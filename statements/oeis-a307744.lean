import Mathlib

/-!
# A307744: the conjectured area sums for the fractal function

Source: https://oeis.org/A307744
Credit: @ivillar

Status: open conjecture (Peter Munn, 2019; both formulas are marked conjectured in the entry).

A307744 (offset 0): a fractal function, related to ruler functions and the Cantor set.
a(1) = 0; for m >= 0, a(3m) = 1; for m >= 1, a(3m-1) = a(m-1) + sign(a(m-1)) and
a(3m+1) = a(m+1) + sign(a(m+1)). The sequence extends to negative n by a(n) = a(-n).
Data 1, 0, 2, 1, 3, 0, 1, 2, 3, 1, 4, 2, 1, 0, 4, 1, 2, 0, ...

A094373 (offset 0): expansion of (1-x-x^2)/((1-x)*(1-2*x)), with a(n) = (2^n - 0^n)/2 + 1;
data 1, 2, 3, 5, 9, 17, 33, ...

Conjectures (formula section of A307744):
* Sum_{n=-3^k..3^k-1} A094373(a(n)) = 3 * 4^k;
* Sum_{n=-3m..3m-1} A094373(a(n)) = 4 * Sum_{n=-m..m-1} A094373(a(n)).

Formalization: `a` is any function from the integers to the natural numbers satisfying the
defining equations together with a(-n) = a(n). These equations determine `a` uniquely (by
strong induction on |n|), and the function of the entry satisfies them. The values of `a` are
nonnegative, so sign(x) is written as 0 for x = 0 and 1 otherwise. The sum over n = u..v is the
sum over the integer interval `Finset.Ico u (v+1)`. The second identity is stated for every
natural number m (for m = 0 both sides are empty sums).
-/

namespace OMA.S_oeis_a307744

/-- A094373(n) = (2^n - 0^n)/2 + 1. -/
def A094373 (j : ℕ) : ℕ := (2 ^ j - 0 ^ j) / 2 + 1

/-- The two conjectured sum identities for A307744. -/
theorem main : ∀ a : ℤ → ℕ,
    a 1 = 0 →
    (∀ m : ℤ, 0 ≤ m → a (3 * m) = 1) →
    (∀ m : ℤ, 1 ≤ m → a (3 * m - 1) = a (m - 1) + (if a (m - 1) = 0 then 0 else 1)) →
    (∀ m : ℤ, 1 ≤ m → a (3 * m + 1) = a (m + 1) + (if a (m + 1) = 0 then 0 else 1)) →
    (∀ n : ℤ, a (-n) = a n) →
    (∀ k : ℕ, ∑ n ∈ Finset.Ico (-((3 : ℤ) ^ k)) ((3 : ℤ) ^ k), A094373 (a n) = 3 * 4 ^ k) ∧
    (∀ m : ℕ, ∑ n ∈ Finset.Ico (-(3 * (m : ℤ))) (3 * (m : ℤ)), A094373 (a n) =
      4 * ∑ n ∈ Finset.Ico (-(m : ℤ)) (m : ℤ), A094373 (a n)) := by
  sorry

end OMA.S_oeis_a307744
