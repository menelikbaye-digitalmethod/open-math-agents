import Mathlib

/-!
# Product of values of a matrix-valued function over $S^1$

Source: https://mathoverflow.net/questions/326727
Credit: @i-kacba

We formalize the proposed dichotomy for maps into SL_d(ℂ) in the last paragraph.
A smaller Lie group means a proper embedded real Lie subgroup of SL_d(ℂ),
including examples such as SU_d. In a finite-dimensional Lie group an embedded
Lie subgroup is closed, and the closed subgroup theorem gives the converse.
Exponential growth means an eventual lower bound by r^n for some r > 1.
-/

namespace OMA.S_mo_326727

open scoped ENNReal NNReal

/-- In descending order of the root index, as in the MathOverflow question. -/
noncomputable def sampledProduct {d : ℕ} (f : Circle → Matrix.SpecialLinearGroup (Fin d) ℂ)
    (n : ℕ) : Matrix.SpecialLinearGroup (Fin d) ℂ :=
  (((List.range n).reverse).map fun k => f (Circle.exp (2 * Real.pi * k / n))).prod

theorem main :
    ∀ (d : ℕ), 1 < d →
      ∀ (f : Circle → Matrix.SpecialLinearGroup (Fin d) ℂ),
        (∀ i j, ∃ p : LaurentPolynomial ℂ, ∀ z : Circle,
          f z i j = LaurentPolynomial.eval₂ (RingHom.id ℂ) (Circle.toUnits z) p) →
        (∃ r : ℝ≥0, 1 < r ∧ ∀ᶠ n : ℕ in Filter.atTop,
          (r : ℝ≥0∞) ^ n ≤ spectralRadius ℂ
            (sampledProduct f n : Matrix (Fin d) (Fin d) ℂ)) ∨
        (∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin d) ℂ),
          H ≠ ⊤ ∧ IsClosed (H : Set (Matrix.SpecialLinearGroup (Fin d) ℂ)) ∧
          Set.range f ⊆ H) := by
  sorry

end OMA.S_mo_326727
