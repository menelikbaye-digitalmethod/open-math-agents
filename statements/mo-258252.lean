import Mathlib

/-!
# On covering with Idoneal integers

Source: https://mathoverflow.net/questions/258252
Credit: @thomasfredrickson

Question: let d_1, ..., d_65 be the 65 known idoneal integers and let P_i be the set of primes
represented by d_i. Is there an N_0 such that the union of the P_i contains every prime above N_0?

Formalization notes:
* `idoneal65` is the explicit list of the 65 known idoneal (convenient) numbers, OEIS A000926,
  from 1 to 1848.
* A prime p is represented by d when p = x^2 + d*y^2 for some integers x, y (the binary form
  x^2 + d y^2 attached to an idoneal number d). The sign in the question's definition of
  idoneal comes from Euler's criterion; with x^2 - d y^2 the question would be trivial, since
  every odd prime p equals ((p+1)/2)^2 - ((p-1)/2)^2.
* `main` says the answer is yes: some N_0 works for every prime p greater than N_0.
-/

namespace OMA.S_mo_258252

/-- The 65 known idoneal numbers (OEIS A000926). -/
def idoneal65 : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40,
    42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168,
    177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760,
    840, 1320, 1365, 1848]

theorem main : ∃ N₀ : ℕ, ∀ p : ℕ, p.Prime → N₀ < p →
    ∃ d ∈ idoneal65, ∃ x y : ℤ, (p : ℤ) = x ^ 2 + (d : ℤ) * y ^ 2 := by
  sorry

end OMA.S_mo_258252
