import Mathlib

namespace OMA.S_arxiv_2003_04134

/-- Divisors whose complementary divisor has the parity of the original integer. -/
def D (n : ℕ) : Finset ℕ :=
  n.divisors.filter fun k => (n / k) % 2 = n % 2

/-- The class with index k from equation (4.10). -/
def C (n k m : ℕ) : Prop :=
  m ∈ Finset.Icc 1 n ∧
    (n.gcd m = k ∨ ((n / k) % 4 = 2 ∧ n.gcd m = 2 * k))

/-- Lemmas 4.2 and 4.3 of Konvalinka and Tewari (arXiv:2003.04134).
The divisor set has the stated cardinality, and the classes partition the interval. -/
theorem main : ∀ n : ℕ, 0 < n →
    (D n).card = (n.divisors.filter fun d => d % 4 ≠ 2).card ∧
    ∀ m ∈ Finset.Icc 1 n, ∃! k, k ∈ D n ∧ C n k m := by
  sorry

end OMA.S_arxiv_2003_04134
