import Mathlib

/-!
# OEIS A346802: asymptotics of the number of iterated set partitions

Source: https://oeis.org/A346802
Credit: @max-otc

Claim (Kotesovec's conjecture): a(n) ~ c * n^(2n - 5/6) / (exp(n) * 2^n) for some constant c > 0 (c = 42.345...).
Conventions: offset 0. a(n) is the number of ways to start with {1..n} and repeat (n+1) times the step
'partition each set into subsets', i.e. a(n) = f (n+1) n, where f k m counts k-fold iterated partitions of an m-set
(f 0 m = 1; f (k+1) m comes from the block-of-element-1 recursion).
Not stated here: the numerical value c = 42.345... is not fixed; only the existence of a positive constant c is stated.
-/

namespace OMA.S_oeis_a346802

/-- `f k m`: number of ways to iterate `k` times the operation of partitioning each set into subsets, starting from an `m`-set. -/
def f : ℕ → ℕ → ℕ
  | 0, _ => 1
  | _+1, 0 => 1
  | k+1, m+1 => ∑ i : Fin (m+1), Nat.choose m i * f k (i+1) * f (k+1) (m - i)
termination_by k m => (k, m)
decreasing_by
  all_goals first
    | (apply Prod.Lex.left; omega)
    | (apply Prod.Lex.right; omega)

/-- A346802: `a n = f (n+1) n`. -/
def a (n : ℕ) : ℕ := f (n+1) n

theorem main : ∃ c : ℝ, 0 < c ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n : ℕ => c * (n : ℝ) ^ (2 * (n : ℝ) - 5 / 6) / (Real.exp n * 2 ^ n)) := by
  sorry

end OMA.S_oeis_a346802
