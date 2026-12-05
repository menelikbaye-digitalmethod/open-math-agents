import Mathlib

/-!
# The space of monomial orders is not a ball

Source: https://mathoverflow.net/questions/476147
Credit: @futurum-dev

Fix a positive number of variables k. Give the set of monomial orders on ℕᵏ the
topology with subbasic sets consisting of the orders in which u < v. The author
asks explicitly whether this space is homeomorphic to a k-dimensional ball.
`main` states the negative answer.

A point records the strict comparison of every pair of monomials. Taking the range
identifies presentations of the same order. The discrete Boolean product induces
exactly the stated topology: for distinct u and v a false comparison u < v is
the true comparison v < u, and a diagonal comparison is constantly false.
-/

namespace OMA.S_mo_476147

noncomputable def comparisons {k : ℕ} (m : MonomialOrder (Fin k)) :
    ((Fin k →₀ ℕ) × (Fin k →₀ ℕ)) → Bool :=
  fun p => decide (m.toSyn p.1 < m.toSyn p.2)

abbrev OrderSpace (k : ℕ) := ↥(Set.range (@comparisons.{0} k))

theorem main : ∀ k : ℕ, 1 ≤ k →
    ¬ Nonempty (OrderSpace k ≃ₜ
      ↥(Metric.closedBall (0 : EuclideanSpace ℝ (Fin k)) 1)) := by
  sorry

end OMA.S_mo_476147
