import Mathlib

/-!
# Can distinct eigenvalues of a tree be exponentially close?

Source: https://mathoverflow.net/questions/162909
Credit: @petepp2

How close can two distinct (adjacency) eigenvalues of a tree on `n` vertices be? The path gives
gaps of order `n⁻²`, and grafting four paths gives gaps of order `n⁻³`. Can the gap be
exponentially small in `n`?

We state the positive answer: there is `c > 0` such that for infinitely many `n` some tree on `n`
vertices has two distinct eigenvalues at distance less than `e^{-cn}`. Eigenvalues are the real
roots of the characteristic polynomial of the adjacency matrix.
-/

namespace OMA.S_mo_162909

/-- MathOverflow 162909: trees can have exponentially close distinct eigenvalues. -/
theorem main : ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, ∃ n ≥ N, ∃ (T : SimpleGraph (Fin n))
    (_ : DecidableRel T.Adj), T.IsTree ∧ ∃ a b : ℝ, a ≠ b ∧
      (T.adjMatrix ℝ).charpoly.eval a = 0 ∧ (T.adjMatrix ℝ).charpoly.eval b = 0 ∧
      |a - b| < Real.exp (-(c * n)) := by
  sorry

end OMA.S_mo_162909
