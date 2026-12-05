import Mathlib

/-!
# A127363: a(n) = Sum_{k=0..n} C(n, floor(k/2)) * (-4)^(n-k)

Source: https://oeis.org/A127363
Credit: @gaudinfrederic

Conjecture (R. J. Mathar, in the comments of A127363): the sequence satisfies
the linear recurrence

  `4*n*a(n) + (17*n-8)*a(n-1) + 2*(-8*n-1)*a(n-2) + 68*(-n+2)*a(n-3) = 0`.

## Encoding

* The sequence is integer-valued (`a 0 = 1`, `a 1 = -3`, `a 2 = 14`,
  `a 3 = -57`, ...), so `a` is defined over `ℤ` and the sum runs over
  `Finset.range (n + 1)` with `C(n, k/2)` read as `Nat.choose n (k / 2)`.
* The recurrence is stated for every `n ≥ 3`, the smallest range on which all
  of `a (n - 1)`, `a (n - 2)`, `a (n - 3)` are defined (the source gives no
  explicit range; `n ≥ 3` is the standard reading).
-/

namespace OMA.S_oeis_a127363

/-- `a n`: the sum `∑_{k=0}^{n} C(n, ⌊k/2⌋) * (-4)^{n-k}` over `ℤ`. -/
def a (n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose n (k / 2) : ℤ) * (-4 : ℤ) ^ (n - k)

/-- The conjecture on A127363. -/
theorem main : ∀ n : ℕ, 3 ≤ n →
    4 * n * a n + (17 * n - 8 : ℤ) * a (n - 1) + (2 * (-8 * n - 1) : ℤ) * a (n - 2) +
      (68 * (-n + 2 : ℤ)) * a (n - 3) = 0 := by
  sorry

end OMA.S_oeis_a127363
