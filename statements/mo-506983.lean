import Mathlib

/-!
# Squarefree numbers with all prime factors ≡ 1 (mod d)

Source: https://mathoverflow.net/questions/506983
Credit: @MBMMurad

Let SF_d(x) be the set of squarefree natural numbers n ≤ x all of whose prime factors are
congruent to 1 modulo d. The asker believes that c x (log x)^{1/φ(d) - 1} ≤ |SF_d(x)| for some
positive constant c, and asks whether this can be proven with elementary sieve methods. We state the
lower bound itself (for each fixed d, with c depending on d). A comment says that it holds, most
directly via Dirichlet series and Tauberian theorems.

Conventions: d ≥ 1; n ranges over 1, ..., ⌊x⌋ (n = 1 has no prime factors and is counted); the
bound is required for all real x ≥ 2, which for a small enough c is equivalent to requiring it for
large x.
-/

namespace OMA.S_mo_506983

/-- `SF_d(N)`: squarefree `1 ≤ n ≤ N` whose prime factors are all `≡ 1 (mod d)`. -/
def SF (d N : ℕ) : Finset ℕ :=
  (Finset.Icc 1 N).filter fun n => Squarefree n ∧ ∀ p ∈ n.primeFactors, p ≡ 1 [MOD d]

/-- For each `d ≥ 1` some `c > 0` gives `c x (log x)^(1/φ(d) - 1) ≤ |SF_d(x)|` for all `x ≥ 2`. -/
theorem main : ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 2 ≤ x →
    c * x * Real.log x ^ ((1 : ℝ) / (Nat.totient d : ℝ) - 1) ≤ ((SF d ⌊x⌋₊).card : ℝ) := by
  sorry

end OMA.S_mo_506983
