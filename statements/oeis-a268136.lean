/-
OEIS A268136:
a(n) = (3/n)*Sum_{k=0..n-1} A245769(k)^2, where
A245769(k) = Sum_{j=0..k} binomial(k, j)*binomial(k+j, j)/(2*j-1).
Offset: 1,1
Data: 3,3,51,507,4947,58243,841443,14240763,269512483,5524472451,120183938835,...

Conjecture (OEIS A268136, Comments):
Conjecture: (i) All the terms are odd integers.
-/
import Mathlib

namespace OMA.S_oeis_a268136

/-- `A245769(k) = Sum_{j=0..k} C(k, j) * C(k + j, j) / (2*j - 1)`. -/
def a245769 (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℚ) * (Nat.choose (k + j) j : ℚ) / (2 * (j : ℚ) - 1)

/-- `A268136(n) = (3 / n) * Sum_{k=0..n-1} A245769(k)^2` for `n >= 1`. -/
def a268136 (n : ℕ) : ℚ :=
  (3 : ℚ) / (n : ℚ) * ∑ k ∈ Finset.range n, (a245769 k) ^ 2

/-- Conjecture (i): Every term `a268136 n` (`n >= 1`) is an odd integer. -/
theorem main :
    ∀ n : ℕ, 1 ≤ n → ∃ m : ℤ, Odd m ∧ a268136 n = (m : ℚ) := by
  sorry

end OMA.S_oeis_a268136
