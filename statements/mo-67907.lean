import Mathlib

/-!
# The optimal linear sieve for the Jacobsthal problem and the prime 2

Source: https://mathoverflow.net/questions/67907
Credit: @petepp2

For squarefree `n`, let `j_lin(n)` be the supremum of reals `I` for which there are reals
`a_D ≥ 0` (for `D ∣ n`) with `a_1 = 0` and, for every `d ∣ n`,
`-1 ≤ I/d - ∑_{d ∣ D ∣ n} a_D ≤ 1` (the linear-programming relaxation of the Jacobsthal problem).
Let `P_n` be the product of the first `n` primes. Computations up to `n = 75` suggest:

Conjecture: `j_lin(P_n) = 4 · j_lin(P_n / 2)` for every `n ≥ 1`.

We state the conjecture.
-/

namespace OMA.S_mo_67907

/-- The feasible values `I` of the linear program for `n`. -/
def Feasible (n : ℕ) (I : ℝ) : Prop :=
  ∃ a : ℕ → ℝ, (∀ D, 0 ≤ a D) ∧ a 1 = 0 ∧ ∀ d ∈ n.divisors,
    -1 ≤ I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D ∧
      I / d - ∑ D ∈ n.divisors.filter (d ∣ ·), a D ≤ 1

/-- `j_lin(n)`. -/
noncomputable def jlin (n : ℕ) : ℝ := sSup {I | Feasible n I}

/-- The product of the first `n` primes. -/
noncomputable def primorial' (n : ℕ) : ℕ := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i

/-- MathOverflow 67907: `j_lin(P_n) = 4 j_lin(P_n / 2)` for all `n ≥ 1`. -/
theorem main : ∀ n : ℕ, 1 ≤ n → jlin (primorial' n) = 4 * jlin (primorial' n / 2) := by
  sorry

end OMA.S_mo_67907
