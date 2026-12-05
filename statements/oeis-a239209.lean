import Mathlib

/-!
# OEIS A239209: k*p(n)*(p(n) ∓ 1) ± 1 prime for some 0 < k < n

Source: https://oeis.org/A239209 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = |{0 < k < n: k*p(n)*(p(n)-1) + 1 is prime}|, where p(.) is the
partition function (A000041).

Conjecture (Zhi-Wei Sun, Mar 12 2014), part (i): a(n) > 0 for all n > 1. If
n > 1 is not equal to 25, then k*p(n)*(p(n)+1) - 1 is prime for some 0 < k < n.

Formalization notes:
* p(n) is the number of partitions of n, `Fintype.card (Nat.Partition n)`.
* Both sentences of part (i) are stated, as a conjunction. (Part (ii), on the
  strict partition function, is a separate conjecture and is not included.)
* p(n) ≥ 1 and k ≥ 1, so the natural-number subtractions are the usual ones.
-/

namespace OMA.S_oeis_a239209

/-- The partition function p(n) (A000041). -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- Part (i) of Sun's conjecture in A239209. -/
theorem main :
    (∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (k * p n * (p n - 1) + 1).Prime) ∧
    (∀ n : ℕ, 1 < n → n ≠ 25 → ∃ k : ℕ, 0 < k ∧ k < n ∧ (k * p n * (p n + 1) - 1).Prime) := by
  sorry

end OMA.S_oeis_a239209
