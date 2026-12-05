import Mathlib

/-!
# A074483: Consider the recursion b(1,n) = 1, b(k+1,n) = b(k,n) + (b(k,n) reduced mod(k+n)); then there is a number y such that b(k,n)-b(k-1,n) is a constant (= A074482(n)) for k > y. Sequence gives values of y.

Source: https://oeis.org/A074483
Credit: @JeremyDevs

Formalizes the conjecture recorded in OEIS A074483 (Reinhard Zumkeller and Benoit Cloitre, Aug 23
2002): Conjecture: a(n) is defined for all n (as well as A074482);

Conventions:
* The sequence has offset 0 (data 397, 396, 395, 4, 11, 10, 25, 24, 29, 14, 5, 26, ...).
* b n k is b(k,n) for k >= 1 (b n 0 = 0 is a junk value); `reduced mod (k+n)` is the
  natural-number remainder `%`.
* `a(n) is defined` says that there is a threshold y after which the differences b(k,n) - b(k-1,n)
  are constant: there are x and N with b(k+1,n) = b(k,n) + x for all k >= N (b is nondecreasing,
  so the statement is in `ℕ`).
-/

namespace OMA.S_oeis_a074483

/-- b n k = b(k,n) of A074483 (b n 0 = 0 is a junk value). -/
def b (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | (k + 2) => b n (k + 1) + b n (k + 1) % (k + 1 + n)

/-- The conjecture recorded in A074483. -/
theorem main : ∀ n : ℕ, ∃ x N : ℕ, ∀ k : ℕ, N ≤ k → b n (k + 1) = b n k + x := by
  sorry

end OMA.S_oeis_a074483
