import Mathlib

/-!
# Prime divisors of the orbit of n under x ↦ x² − 1: infinitely many classes

Source: https://arxiv.org/abs/2502.11929 (Ivan Penkov and Michael Stoll, "Prime numbers and
dynamics of the polynomial x² − 1"),
Theorem 4.2, the result "We show that the sets P(n) generate infinitely many equivalence
classes of positive integers under the equivalence relation n₁ ∼ n₂ ⟺ P(n₁) = P(n₂)" of the
abstract.

For n ≥ 2, P(n) is the set of primes dividing some term of n, n² − 1, (n² − 1)² − 1, ….
The equivalence classes of ∼ on {n ≥ 2} correspond to the distinct sets P(n), so the theorem
says that the family {P(n) : n ≥ 2} is infinite. The paper's open question (whether P(n)
determines n when n is not of the form m² − 1) and its computation that the P(n) separate all
integers up to 2²⁹ are not part of this statement.
-/

namespace OMA.S_arxiv_2502_11929

/-- The `k`-th term `aₖ(n)` of the orbit `n, n² − 1, (n² − 1)² − 1, …`. -/
def orbit (n k : ℕ) : ℕ := (fun x => x ^ 2 - 1)^[k] n

/-- `P(n)`: the primes dividing some term of the orbit of `n`. -/
def primeSet (n : ℕ) : Set ℕ := {p | p.Prime ∧ ∃ k, p ∣ orbit n k}

theorem main : (primeSet '' {n : ℕ | 2 ≤ n}).Infinite := by
  sorry

end OMA.S_arxiv_2502_11929
