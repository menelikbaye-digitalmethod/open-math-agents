import Mathlib

/-!
# A265714: a(n) = the smallest number k such that floor(Sum_{d|k} 1/sigma(d)) = n.

Source: https://oeis.org/A265714
Credit: @Squee451

Data (offset 1): 1, 60, 110880, 4658179125600, 950542574818669103079134726400, ...

Conjecture (in the entry's comments; the entry is by Jaroslav Krizek, Dec 24 2015): a(n) is also
the smallest number k such that Sum_{d|k} 1/sigma(d) >= n.

Conventions.
* `g k = ∑_{d | k} 1/sigma(d)` over the positive divisors of `k`, as a rational number, with
  `sigma(d)` the sum of the divisors of `d`; `k` ranges over the positive integers.
* The conjecture says that two "smallest number such that" definitions give the same number. It
  is stated without assuming or proving that such numbers exist: for every `n ≥ 1`, a number `k` is
  the least element of `{k > 0 | floor(g k) = n}` if and only if it is the least element of
  `{k > 0 | g k ≥ n}`. (The entry notes that the first set is nonempty for every n; then `a(n)` is
  the common least element.)
-/

namespace OMA.S_oeis_a265714

/-- `g(k) = ∑_{d | k} 1 / sigma(d)`. -/
def g (k : ℕ) : ℚ := ∑ d ∈ k.divisors, 1 / ((∑ e ∈ d.divisors, e : ℕ) : ℚ)

theorem main : ∀ n : ℕ, 1 ≤ n → ∀ k : ℕ,
    IsLeast {k : ℕ | 0 < k ∧ ⌊g k⌋ = (n : ℤ)} k ↔ IsLeast {k : ℕ | 0 < k ∧ (n : ℚ) ≤ g k} k := by
  sorry

end OMA.S_oeis_a265714
