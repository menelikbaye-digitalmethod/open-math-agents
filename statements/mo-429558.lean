import Mathlib

/-!
# Boundary polytope volume approximation of convex bodies in the unit cube

Given a compact convex set `K` in `EuclideanSpace ℝ (Fin d)` contained in `[0, 1]^d` with volume
`1 / 2`, does there exist a polynomial-in-`d` finite subset `S ⊆ frontier K` whose convex hull has
volume bounded below by an absolute constant `δ > 0` independent of `d`?

Source: https://mathoverflow.net/questions/429558
Credit: @CydeWeys
-/

namespace OMA.S_mo_429558

/-- Polynomial-size boundary polytope approximation conjecture for compact convex sets of volume
`1 / 2` in `[0, 1]^d`. -/
theorem main :
    ∃ (A k : ℕ) (δ : ℝ), 0 < δ ∧
      ∀ (d : ℕ) [NeZero d] (K : Set (EuclideanSpace ℝ (Fin d))),
        IsCompact K → Convex ℝ K →
        K ⊆ {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} →
        MeasureTheory.volume K = (1 / 2 : ENNReal) →
        ∃ S : Finset (EuclideanSpace ℝ (Fin d)),
          S.card ≤ A * d ^ k + A ∧
          (S : Set (EuclideanSpace ℝ (Fin d))) ⊆ frontier K ∧
          ENNReal.ofReal δ ≤
            MeasureTheory.volume (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin d)))) := by
  sorry

end OMA.S_mo_429558
