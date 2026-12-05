import OMAStatements.S_oeis_a071868

-- Reduction oeis-a071868.R1 of A071868: Number of integers k (1 <= k <= n) such that k^2+1 is prime.
-- Credit: @hafidh561
-- The target is the conjunction of two independent statements, and this file separates them.
--
-- H1: the Hardy-Littlewood constant is well defined: the Euler product
--     prod_{p odd prime} (1 - (-1)^((p-1)/2)/(p-1)) converges, and to a NONZERO real number.
--     This is a standard analytic fact: (-1)^((p-1)/2) is the nontrivial character mod 4, so the
--     exponent sum is sum_p chi(p)/(p-1), which converges because L(1, chi) != 0 (Dirichlet), while
--     sum_p 1/(p-1)^2 converges; the partial products are therefore exp of a convergent series.
--     Mathlib has no such statement.  This hypothesis makes the constant c of the target meaningful.
--
-- H2: the Hardy-Littlewood asymptotic for primes of the form k^2+1, stated for an arbitrary already
--     specified nonzero limit c of the product.  This is the open arithmetic content (it contains
--     Landau's fourth problem: infinitely many primes k^2+1).
--
-- Nothing here is proved about H1 or H2; main only assembles them into the exact target.

namespace OMA.R_oeis_a071868_R1

open Filter Topology

/-- The Euler product defining the Hardy-Littlewood constant converges to a nonzero real number. -/
def H1 : Prop :=
  ∃ c : ℝ, c ≠ 0 ∧ Tendsto (fun N : ℕ => _root_.OMA.S_oeis_a071868.constPartialProd N) atTop (𝓝 c)

/-- Hardy-Littlewood: for the limit `c` of the constant's product, the count `a n` is asymptotic
to `c * n / (2 * log n)`. -/
def H2 : Prop :=
  ∀ c : ℝ, c ≠ 0 →
    Tendsto (fun N : ℕ => _root_.OMA.S_oeis_a071868.constPartialProd N) atTop (𝓝 c) →
    Tendsto (fun n : ℕ =>
      (_root_.OMA.S_oeis_a071868.a n : ℝ) /
        (c * (n : ℝ) / (2 * Real.log (n : ℝ)))) atTop (𝓝 1)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a071868.main := by
  rintro ⟨c, hc0, hc⟩ h2
  exact ⟨c, hc, h2 c hc0 hc⟩

end OMA.R_oeis_a071868_R1
