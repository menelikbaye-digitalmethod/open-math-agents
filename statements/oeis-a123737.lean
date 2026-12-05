import Mathlib

/-!
# A123737: Partial sums of (-1)^floor(n*sqrt(2)).

Source: https://oeis.org/A123737
Credit: @jsnider3

Formalizes the conjecture of Vaclav Kotesovec (Jun 02 2015) recorded in A123737:
A001652(n) is the index of the first occurrence of n in sequence A123737, A001108(n) is the index
of the first occurrence of -n in sequence A123737.

Conventions:
* The sequence has offset 1: a(m) = Sum_{j=1..m} (-1)^floor(j*sqrt(2)), so a(1) = -1, a(2) = 0,
  a(3) = 1, as listed.
* A001652 = 0, 3, 20, 119, 696, ... and A001108 = 0, 1, 8, 49, 288, ... (both offset 0) are given
  by their recurrences b(n) = 6 b(n-1) - b(n-2) + 2 with initial values (0, 3) and (0, 1).
* The conjecture is stated for n >= 1 (the value 0 first occurs at index 2, while
  A001652(0) = A001108(0) = 0 is not an index). The first occurrence of a value v is the least
  index m >= 1 with a(m) = v.
* Checked with exact integer arithmetic (floor(j*sqrt(2)) = isqrt(2*j^2)) for n = 1, ..., 8 in both
  parts, i.e. through index 803760.
-/

namespace OMA.S_oeis_a123737

/-- A123737: a(m) = Sum_{j=1..m} (-1)^floor(j*sqrt(2)). -/
noncomputable def a (m : ℕ) : ℤ :=
  ∑ j ∈ Finset.Icc 1 m, (-1 : ℤ) ^ Nat.floor ((j : ℝ) * Real.sqrt 2)

/-- A001652: 0, 3, 20, 119, ... -/
def A001652 : ℕ → ℤ
  | 0 => 0
  | 1 => 3
  | n + 2 => 6 * A001652 (n + 1) - A001652 n + 2

/-- A001108: 0, 1, 8, 49, ... -/
def A001108 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | n + 2 => 6 * A001108 (n + 1) - A001108 n + 2

/-- Kotesovec's conjecture recorded in A123737. -/
theorem main : ∀ n : ℕ, 1 ≤ n →
    IsLeast {m : ℕ | 1 ≤ m ∧ a m = n} (A001652 n).toNat ∧
    IsLeast {m : ℕ | 1 ≤ m ∧ a m = -(n : ℤ)} (A001108 n).toNat := by
  sorry

end OMA.S_oeis_a123737
