import Mathlib

/-!
# A074482: Consider the recursion b(1,n) = 1, b(k+1,n) = b(k,n) + (b(k,n) reduced mod(k+n)); then there is a number x such that b(k,n) - b(k-1,n) is a constant x depending only on n, for k > y = A074483(n). Sequence gives values of x.

Source: https://oeis.org/A074482
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A074482 (Reinhard Zumkeller and Benoit Cloitre, Aug 23
2002): Conjecture: a(n) is defined for all n (as well as A074483);

Conventions:
* The sequence has offset 0 (data 97, 97, 97, 1, 3, 3, 6, 6, 8, 4, 1, 8, ...).
* b n k is b(k,n) for k >= 1 (b n 0 = 0 is a junk value); `reduced mod (k+n)` is the
  natural-number remainder `%` (for n = 0 and k = 0 this case does not occur since the recursion
  starts at k = 1).
* `a(n) is defined` says that the differences b(k+1,n) - b(k,n) are eventually equal to a constant
  x: there are x and N with b(k+1,n) = b(k,n) + x for all k >= N (b is nondecreasing, so the
  statement is in `ℕ`). This is the existence of both a(n) = x and of the threshold A074483(n).
-/

namespace OMA.S_oeis_a074482

/-- b n k = b(k,n) of A074482 (b n 0 = 0 is a junk value). -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (k + 2) => b n (k + 1) + b n (k + 1) % (k + 1 + n)

/-- The conjecture recorded in A074482. -/
theorem main : ∀ n : ℕ, ∃ x N : ℕ, ∀ k : ℕ, N ≤ k → b n (k + 1) = b n k + x := by
  sorry

end OMA.S_oeis_a074482
