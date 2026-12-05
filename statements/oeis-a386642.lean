import Mathlib

/-!
# A386642: dice rolls where the m-th die from the right shows 1

Source: https://oeis.org/A386642

Name (from the entry): "Roll n fair, distinguishable, n-sided dice and sort the dice in
increasing order with the lowest on the left, highest on the right. Let m be the maximum value
rolled and select the m-th die from the right. Then a(n) is the number of such rolls (over all
n^n possible outcomes) where the selected die shows 1."

Conjecture (from the entry, %F line): "Conjecture: a(n) = Sum_{k=1..n} ( (n-k+1)^n -
Sum_{j=0..k-1} binomial(n, j)*(n-k)^(n-j) - (n-k)^n + Sum_{j=0..k-1} binomial(n, j)*(n-k-1)^(n-j)
) + 1."

Formalization notes.
* Offset 1; the conjecture is stated for every n >= 1.
* A roll is a function `f : Fin n → ℕ` with every value in `1..n` (distinguishable dice), so
  `rolls n` has n^n elements.
* `maxRoll f` is the maximum value m rolled. After sorting increasingly, the m-th die from the
  right is the (n - m + 1)-th smallest value (1 <= m <= n). Since 1 is the least possible value,
  the sorted list starts with exactly `ones f` copies of 1, so the (n - m + 1)-th smallest value
  is 1 exactly when `n - m + 1 <= ones f`. This is the condition used in `a`.
* The right-hand side is computed in `ℤ`, since n - k - 1 = -1 when k = n (with 0^0 = 1, the
  convention of the entry's own data). The exponents n - j are natural numbers with j < k <= n,
  so they do not truncate.
-/

namespace OMA.S_oeis_a386642

/-- All rolls of n distinguishable n-sided dice (values 1..n). -/
def rolls (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset fun _ => Finset.Icc 1 n

/-- Number of dice showing 1. -/
def ones {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  (Finset.univ.filter fun i => f i = 1).card

/-- Maximum value rolled. -/
def maxRoll {n : ℕ} (f : Fin n → ℕ) : ℕ :=
  Finset.univ.sup f

/-- A386642(n): rolls in which the selected die (the `maxRoll`-th from the right) shows 1. -/
def a (n : ℕ) : ℕ :=
  ((rolls n).filter fun f => n - maxRoll f + 1 ≤ ones f).card

theorem main : ∀ n : ℕ, 1 ≤ n →
    (a n : ℤ) = (∑ k ∈ Finset.Icc 1 n,
      (((n : ℤ) - k + 1) ^ n
        - ∑ j ∈ Finset.range k, (n.choose j : ℤ) * ((n : ℤ) - k) ^ (n - j)
        - ((n : ℤ) - k) ^ n
        + ∑ j ∈ Finset.range k, (n.choose j : ℤ) * ((n : ℤ) - k - 1) ^ (n - j))) + 1 := by
  sorry

end OMA.S_oeis_a386642
