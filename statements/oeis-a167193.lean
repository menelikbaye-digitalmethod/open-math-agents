import Mathlib

/-!
# A167193: a(n) = (1/3)*(1 - (-2)^n + 3*(-1)^n ) = (-1)^(n+1)*A167030(n).

Source: https://oeis.org/A167193
Credit: @kristianstoyl

The comment stated here, from the COMMENTS section of the entry:

  This is the inverse binomial transform of 1, 1, 1, 3, 5, 11,.. (continued as in A001045 and
  conjectured to be equal to A152046).

Conventions.
* `a` is A167193 (offset 0), by the formula in its NAME: a(n) = (1 - (-2)^n + 3*(-1)^n)/3. The
  division by 3 is an integer division in Lean; it is exact, because the numerator is divisible
  by 3 for every n. Evaluated against all 38 terms of the OEIS DATA (1, 0, 0, 2, -4, 10, -20, ...).
* `b` is the sequence "1, 1, 1, 3, 5, 11, .. continued as in A001045": b(0) = 1 and b(n) = J(n)
  for n >= 1, where J = A001045 is the Jacobsthal sequence J(0) = 0, J(1) = 1,
  J(n) = J(n-1) + 2*J(n-2) (0, 1, 1, 3, 5, 11, 21, ...).
* `A152046` is the sequence A152046 (offset 0), as in its NAME:
  Product_{k=1..floor((n-1)/2)} (1 + 8*cos(k*Pi/n)^2), computed in the reals. For n = 0 and
  n = 1 the product is empty (in Lean the natural subtraction gives (0 - 1)/2 = 0), so the value
  is 1, as in the DATA of A152046 (1, 1, 1, 3, 5, 11, 21, 43, ...). This is the same definition
  as in the merged statement of A152046 in this repository.
* The inverse binomial transform of a sequence b is n ↦ Sum_{k=0..n} (-1)^(n-k)*C(n,k)*b(k).
* `main` is the conjunction of the two assertions of the comment: (1) A167193 is the inverse
  binomial transform of b, and (2) the conjectured part, b equals A152046 (at every index
  n >= 0).
-/

namespace OMA.S_oeis_a167193

/-- A167193: `a(n) = (1 - (-2)^n + 3*(-1)^n)/3` (the division is exact). -/
def a (n : ℕ) : ℤ := (1 - (-2) ^ n + 3 * (-1) ^ n) / 3

/-- A001045, the Jacobsthal numbers: J(0) = 0, J(1) = 1, J(n) = J(n-1) + 2*J(n-2). -/
def jacobsthal : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (n + 2) => jacobsthal (n + 1) + 2 * jacobsthal n

/-- The sequence 1, 1, 1, 3, 5, 11, ...: `b 0 = 1` and `b n = jacobsthal n` for `n ≥ 1`. -/
def b (n : ℕ) : ℕ := if n = 0 then 1 else jacobsthal n

/-- A152046: `Product_{k=1..floor((n-1)/2)} (1 + 8*cos(k*Pi/n)^2)`, in the reals. -/
noncomputable def A152046 (n : ℕ) : ℝ :=
  ∏ k ∈ Finset.Icc 1 ((n - 1) / 2), (1 + 8 * Real.cos ((k : ℝ) * Real.pi / (n : ℝ)) ^ 2)

/-- A167193 is the inverse binomial transform of `b`, and `b` equals A152046. -/
theorem main :
    (∀ n : ℕ, ∑ k ∈ Finset.range (n + 1),
        (-1 : ℤ) ^ (n - k) * (n.choose k : ℤ) * (b k : ℤ) = a n) ∧
    (∀ n : ℕ, A152046 n = (b n : ℝ)) := by
  sorry

end OMA.S_oeis_a167193
