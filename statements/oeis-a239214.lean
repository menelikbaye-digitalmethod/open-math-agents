import Mathlib

/-!
# OEIS A239214: p(k)*p(n)*(p(n)+1) - 1 prime for some 0 < k < n

Source: https://oeis.org/A239214 (OEIS Foundation, CC BY-SA 4.0).

Entry: a(n) = |{0 < k < n: p(k)*p(n)*(p(n)+1) - 1 is prime}|, where p(.) is the
partition function (A000041).

Conjecture (Zhi-Wei Sun, Mar 12 2014), part (i): a(n) > 0 for all n > 1.

Formalization notes:
* p(n) is the number of partitions of n, `Fintype.card (Nat.Partition n)`.
* Only part (i) is stated; parts (ii) and (iii) of the entry's comment are
  separate conjectures.
* p(k), p(n) ≥ 1, so `p k * p n * (p n + 1) - 1` is the usual integer.
-/

namespace OMA.S_oeis_a239214

/-- The partition function p(n) (A000041). -/
def p (n : ℕ) : ℕ := Fintype.card (Nat.Partition n)

/-- For every n > 1 there is 0 < k < n with p(k)*p(n)*(p(n)+1) - 1 prime. -/
theorem main :
    ∀ n : ℕ, 1 < n → ∃ k : ℕ, 0 < k ∧ k < n ∧ (p k * p n * (p n + 1) - 1).Prime := by
  sorry

end OMA.S_oeis_a239214
