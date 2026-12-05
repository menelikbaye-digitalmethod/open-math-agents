import Mathlib

/-!
# Regularity of bounded divergence-free vector fields with L^2 curl

Question (MathOverflow 487762): Let v be a vector field in L^infty(R^3, R^3) such that
div v = 0, curl v is in L^2(R^3, R^3), and v tends to 0 at infinity. Does it follow that
all entries of nabla v (and hence its symmetric part) belong to L^2(R^3, R)?

Formalized here in weak/distributional form against Schwartz test functions on
EuclideanSpace R (Fin 3): v in L^infty, v -> 0 along cocompact, weak div v = 0, and
weak curl v = omega in L^2 imply that for every j, k : Fin 3, there exists g in L^2(R^3, R)
representing the distributional derivative partial_j v_k.

Source: https://mathoverflow.net/questions/487762
-/

namespace OMA.S_mo_487762

open MeasureTheory Filter
open scoped LineDeriv SchwartzMap

theorem main :
    ∀ (v : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)),
      MemLp v ⊤ volume →
      Tendsto v (cocompact (EuclideanSpace ℝ (Fin 3))) (nhds 0) →
      (∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ),
        ∫ x, ∑ j : Fin 3, v x j * ∂_{EuclideanSpace.single j (1 : ℝ)} φ x = 0) →
      (∃ ω : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        MemLp ω 2 volume ∧
        ∀ Φ : Fin 3 → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ),
          ∫ x,
            (v x 0 * (∂_{EuclideanSpace.single (1 : Fin 3) (1 : ℝ)} (Φ 2) x -
              ∂_{EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} (Φ 1) x) +
            v x 1 * (∂_{EuclideanSpace.single (2 : Fin 3) (1 : ℝ)} (Φ 0) x -
              ∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} (Φ 2) x) +
            v x 2 * (∂_{EuclideanSpace.single (0 : Fin 3) (1 : ℝ)} (Φ 1) x -
              ∂_{EuclideanSpace.single (1 : Fin 3) (1 : ℝ)} (Φ 0) x)) =
          ∫ x, ∑ j : Fin 3, ω x j * Φ j x) →
      ∀ j k : Fin 3,
        ∃ g : EuclideanSpace ℝ (Fin 3) → ℝ,
          MemLp g 2 volume ∧
          ∀ φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ),
            ∫ x, g x * φ x = - ∫ x, v x k * ∂_{EuclideanSpace.single j (1 : ℝ)} φ x := by
  sorry

end OMA.S_mo_487762
