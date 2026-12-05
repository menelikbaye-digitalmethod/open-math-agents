import Mathlib

namespace OMA.S_mo_415475

/-!
MathOverflow 415475, "Is there an easier way to find the mode of a multiplication table?"
(https://mathoverflow.net/questions/415475).

"You are given a square N by N multiplication table, such that it has N rows and N columns and
N>0. Each value is equal to the column number times the row number. Is there a formula for finding
the value that occurs most often in this table? For example, in a 4x4 table, the mode is 4 which
occurs 3 times. In a 100x100 table, the modes are 360 and 720 which each occur 18 times."

The answer in the comments (proving Peter Košinár's conjecture from the math.SE crosspost) is that
the smallest mode is always a product of primorials, i.e. its prime exponents are non-increasing
along the primes (360 = 2³·3²·5, 720 = 2⁴·3²·5). `main` states exactly this: if `v` occurs in the
`N × N` table at least as often as every value, and strictly more often than every smaller value,
then for primes `p < q` the exponent of `q` in `v` is at most the exponent of `p`.
-/

theorem main :
    ∀ N : ℕ, 1 ≤ N → ∀ v : ℕ,
      let count : ℕ → ℕ := fun w =>
        ((Finset.Icc 1 N ×ˢ Finset.Icc 1 N).filter (fun ij : ℕ × ℕ => ij.1 * ij.2 = w)).card
      (∀ w, count w ≤ count v) → (∀ w < v, count w < count v) →
      ∀ p q : ℕ, p.Prime → q.Prime → p < q → v.factorization q ≤ v.factorization p := by
  sorry

end OMA.S_mo_415475
