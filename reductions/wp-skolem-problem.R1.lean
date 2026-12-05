import OMAStatements.S_wp_skolem_problem

-- Reduction wp-skolem-problem.R1 of step wp-skolem-problem
-- Credit: @Oceanswave

/-!
# Non-Degenerate Order-`≥ 2` Normalized Recurrence Reduction for the Skolem Problem

Applies a primitive-recursive normalization to any integer linear recurrence instance `(c, x)`:
1. Detects any zero initial value among the first `c.length` terms or all-zero coefficient lists
   immediately (every such sequence hits `0`).
2. Strips all leading zero coefficients from `c` (`k = (c.takeWhile (· = 0)).length`), shifting
   the sequence by `k` steps to obtain an equivalent recurrence `c' = c.drop k` with nonzero
   lowest-order coefficient `c'.getD 0 0 ≠ 0` and exact-length initial list `x'.length = c'.length`.
3. Solves order `1` directly over the integral domain `ℤ` (`a ^ n * x₀ ≠ 0` when `a ≠ 0, x₀ ≠ 0`),
   reducing the Skolem problem to non-degenerate instances of order at least `2` with all initial
   values nonzero.
-/

open OMA.S_wp_skolem_problem

namespace OMA.R_wp_skolem_problem_R1

def H1 : Prop :=
  (ComputablePred (fun p : List ℤ × List ℤ =>
    2 ≤ p.1.length ∧ p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ (∀ z ∈ p.2, z ≠ 0) ∧
      ∃ n : ℕ, seqOf p n = 0)) →
  (ComputablePred (fun p : List ℤ × List ℤ => ∃ n : ℕ, seqOf p n = 0))

def H2 : Prop :=
  ComputablePred (fun p : List ℤ × List ℤ =>
    2 ≤ p.1.length ∧ p.2.length = p.1.length ∧ p.1.getD 0 0 ≠ 0 ∧ (∀ z ∈ p.2, z ≠ 0) ∧
      ∃ n : ℕ, seqOf p n = 0)

theorem main : H1 → H2 → type_of% @OMA.S_wp_skolem_problem.main :=
  fun h1 h2 => h1 h2

end OMA.R_wp_skolem_problem_R1
