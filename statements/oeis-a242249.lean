import Mathlib

/-!
# OEIS A242249: rooted trees with n nodes and k-colored non-root nodes

Source: https://oeis.org/A242249
Credit: Sudharsan Rajendiran

A242249 is the square array A(n,k) (n, k ≥ 0) of the number of rooted trees with `n` nodes and
`k`-colored non-root nodes. Vaclav Kotesovec (Aug 26 2014) notes that column `k > 0` is
asymptotic to `c(k) d(k)^n / n^(3/2)` with constants depending only on `k`, and conjectures
`d(k) ~ k * exp(1)` (as `k → ∞`).

Conventions: column `k` is characterized by its g.f. `x * Product_{n ≥ 1} 1/(1 - x^n)^(k A(n,k))`
(Geoffrey Critzer), i.e. by `A(0,k) = 0`, `A(1,k) = 1` and the Euler-transform recurrence
`n A(n+1,k) = Sum_{j=1..n} (Sum_{d | j} d k A(d,k)) A(n+1-j,k)` for `n ≥ 1`, which determines the
array uniquely; `main` quantifies over every array satisfying it. The growth constant `d(k)` is
taken as `limsup_{n → ∞} A(n,k)^(1/n)` (which equals `d(k)` given the stated asymptotics), and the
conjecture is stated as `Asymptotics.IsEquivalent` along `k → ∞` in `ℕ`.
-/

namespace OMA.S_oeis_a242249

/-- `A` satisfies the defining recurrence of A242249 (rooted trees with `k`-colored non-root
nodes, counted by number of nodes `n`), in every column `k`. -/
def IsA242249 (A : ℕ → ℕ → ℕ) : Prop :=
  ∀ k : ℕ, A 0 k = 0 ∧ A 1 k = 1 ∧
    ∀ n : ℕ, 1 ≤ n →
      n * A (n + 1) k =
        ∑ j ∈ Finset.Icc 1 n, (∑ d ∈ j.divisors, d * k * A d k) * A (n + 1 - j) k

/-- The exponential growth rate `d(k) = limsup_n A(n,k)^(1/n)` of column `k`. -/
noncomputable def growth (A : ℕ → ℕ → ℕ) (k : ℕ) : ℝ :=
  Filter.limsup (fun n : ℕ => ((A n k : ℝ)) ^ ((1 : ℝ) / n)) Filter.atTop

/-- Kotesovec's conjecture: `d(k) ~ k * exp(1)` as `k → ∞`. -/
theorem main :
    ∀ A : ℕ → ℕ → ℕ, IsA242249 A →
      Asymptotics.IsEquivalent Filter.atTop (growth A) (fun k : ℕ => (k : ℝ) * Real.exp 1) := by
  sorry

end OMA.S_oeis_a242249
