import Mathlib

/-!
# Coarse quotient maps

Source: https://mathoverflow.net/questions/403988
Credit: @Aryan-Poonacha

Does SL(3,ℤ) admit a coarse quotient map to ℝ?
I omit the preceding comment about the interest of coarse quotients.
I use open balls and open K-neighborhoods. For a discrete group with a
left invariant metric, properness is equivalent to finite closed identity balls.

The question had no accepted answer on 2026-11-29. Narutaka OZAWA reported
an affirmative answer using a Lipschitz harmonic function in a comment dated
2026-07-27. I credit him for that answer. The matrix argument and its Lean
formalization here are this submission's own.
-/

namespace OMA.S_mo_403988

theorem main :
    ∀ d : MetricSpace (Matrix.SpecialLinearGroup (Fin 3) ℤ),
    (∀ g x y : Matrix.SpecialLinearGroup (Fin 3) ℤ,
      d.dist (g * x) (g * y) = d.dist x y) →
    (∀ r : ℝ,
      Set.Finite {g : Matrix.SpecialLinearGroup (Fin 3) ℤ | d.dist 1 g ≤ r}) →
    ∃ q : Matrix.SpecialLinearGroup (Fin 3) ℤ → ℝ, ∃ K : ℝ, 0 < K ∧
      ∀ R : ℝ, 0 < R → ∃ S : ℝ, 0 < S ∧
        ∀ x : Matrix.SpecialLinearGroup (Fin 3) ℤ,
          (∀ z : Matrix.SpecialLinearGroup (Fin 3) ℤ,
            d.dist x z < R → |q z - q x| < S) ∧
          (∀ y : ℝ, |y - q x| < R →
            ∃ z : Matrix.SpecialLinearGroup (Fin 3) ℤ,
              d.dist x z < S ∧ |y - q z| < K) := by
  sorry

end OMA.S_mo_403988
