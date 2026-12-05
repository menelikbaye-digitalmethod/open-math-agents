import Mathlib

/-!
# Iwasawa invariants for the two-bridge links of slope 1/n

Cédric Dion and Anwesh Ray, *Topological Iwasawa invariants and arithmetic
statistics*, Theorem 5.12. https://arxiv.org/abs/2203.11422

In the equal-weight specialization, the completed Alexander series of the
slope-1/n family is −((1+X)^n − 1)/(2+X), up to a unit. For an odd prime p,
the reduction of this series modulo p is nonzero, expressing μ = 0.
If n = p^t m with p not dividing m, its order in X is p^t, expressing λ = p^t.
-/

namespace OMA.S_arxiv_2203_11422

noncomputable def reducedAlexander (p n : ℕ) [Fact p.Prime] : PowerSeries (ZMod p) :=
  -(((1 + PowerSeries.X)^n - 1) * (2 + PowerSeries.X)⁻¹)

theorem main : ∀ (p t m : ℕ) [Fact p.Prime], 2 < p → ¬ p ∣ m →
    reducedAlexander p (p^t * m) ≠ 0 ∧
      (reducedAlexander p (p^t * m)).order = ↑(p^t : ℕ) := by
  sorry

end OMA.S_arxiv_2203_11422
