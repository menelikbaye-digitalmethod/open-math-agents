import Mathlib

/-!
# Determinant formula for the number of lattice paths below a given path

A north-east lattice path from `(0,0)` to `(k, a)` is identified with a sequence
`0 ≤ λ₁ ≤ ... ≤ λ_k ≤ a` of step heights. The question recalls the well-known formula
`ℓ(v) = det_{1 ≤ i,j ≤ k} (binom(λ_i + 1, j - i + 1))` for the number `ℓ(v)` of NE-paths from
`(0,0)` to `(k,a)` below `v` (binomials with negative lower index are `0`), and then asks which
shape minimizes `ℓ(v)` for a fixed sum.

This statement formalizes only the recalled determinant formula, and only for the finitely many
cases `1 ≤ k ≤ 4`, `a ≤ 3` (all monotone height sequences `λ`): the number of height sequences
`μ` with `μ₁ ≤ ... ≤ μ_k ≤ a` and `μ_i ≤ λ_i` for all `i` (paths weakly below `v`) equals the
determinant. The minimization question is not formalized.

Source: https://mathoverflow.net/questions/331279

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_331279

/-- Binomial `binom(n, j - i + 1)` with the convention that it is `0` when `j - i + 1 < 0`. -/
def bin (n i j : ℕ) : ℕ := if i ≤ j + 1 then Nat.choose n (j + 1 - i) else 0

/-- The recalled formula holds for the endpoint `(k, a)` and every height sequence `lam`. -/
abbrev Formula (k a : ℕ) : Prop :=
  ∀ lam : Fin k → Fin (a + 1), (∀ i j, i ≤ j → lam i ≤ lam j) →
    (((Finset.univ.filter (fun mu : Fin k → Fin (a + 1) =>
        (∀ i j, i ≤ j → mu i ≤ mu j) ∧ ∀ i, mu i ≤ lam i)).card : ℕ) : ℤ) =
      Matrix.det (Matrix.of fun i j : Fin k => ((bin ((lam i : ℕ) + 1) i j : ℕ) : ℤ))

theorem main : ∀ k ∈ Finset.Icc 1 4, ∀ a ∈ Finset.range 4, Formula k a := by sorry

end OMA.S_mo_331279
