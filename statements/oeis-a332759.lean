import Mathlib

/-!
# OEIS A332759: sharp constants for involutions in Sylow 2-subgroups

Source: https://oeis.org/A332759
Conjecture: Vaclav Kotesovec. Credit: @darylmartis

We use the entry's binary-product formula for the number of elements whose
square is the identity in a Sylow 2-subgroup of the symmetric group on n letters.
On a block of size 2^k the count is b(k). Doubling a block gives a wreath
product: elements preserving the halves contribute b(k)^2, and those swapping
the halves contribute the order of the previous group, 2^(2^k - 1).

The sharp constants are the lower and upper limits of the normalized count.
Intervals of one unit in the last displayed place express the quoted decimal
prefixes. The strict inequalities start at n = 1 since a(0) = 1.
-/

namespace OMA.S_oeis_a332759

def b : ℕ → ℕ
  | 0 => 1
  | k + 1 => b k ^ 2 + 2 ^ (2 ^ k - 1)

def a (n : ℕ) : ℕ := ∏ i ∈ n.bitIndices.toFinset, b i

theorem main :
    ∃ C A : ℝ,
      16116626399 / 10 ^ 10 ≤ C ∧ C < 16116626400 / 10 ^ 10 ∧
      409091077245262341747187571213565366725933766222357989 / 10 ^ 54 ≤ A ∧
      A < 409091077245262341747187571213565366725933766222357990 / 10 ^ 54 ∧
      (∀ n : ℕ, 0 < n → A * C ^ n < (a n : ℝ) ∧ (a n : ℝ) < C ^ n) ∧
      Filter.liminf (fun n : ℕ => (a n : ℝ) / C ^ n) Filter.atTop = A ∧
      Filter.limsup (fun n : ℕ => (a n : ℝ) / C ^ n) Filter.atTop = 1 := by
  sorry

end OMA.S_oeis_a332759
