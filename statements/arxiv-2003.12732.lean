import Mathlib

/-!
The realizability question in item (3) of "Categories of quantum walks"
(https://arxiv.org/abs/2003.12732). A coordinate system is expressed via its
strongly continuous unitary representation of the dual of position space,
as in Section 2.1. Uniformity is operator-norm continuity of conjugation by
that representation (Definition 2.8). The continuous-time realization has
the same coordinate system, is strongly continuous, and is uniform at
each time (Definitions 3.2 and 3.3, and Theorem 9.1(3)).
-/

namespace OMA.S_arxiv_2003_12732

abbrev Unitary (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] := H ≃ₗᵢ[ℂ] H

abbrev Coordinates (d : ℕ) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] :=
  Multiplicative (EuclideanSpace ℝ (Fin d)) →* Unitary H

def IsUniform {d : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : Coordinates d H) (u : Unitary H) : Prop :=
  Continuous fun k : EuclideanSpace ℝ (Fin d) =>
    (q (Multiplicative.ofAdd k) * u * q (Multiplicative.ofAdd (-k))).toLinearIsometry.toContinuousLinearMap

def Realizable : Prop :=
  ∀ (d : ℕ) (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ∀ (q : Coordinates d H),
      (∀ x : H, Continuous fun k : EuclideanSpace ℝ (Fin d) => q (Multiplicative.ofAdd k) x) →
      ∀ (u : Unitary H), IsUniform q u →
        ∃ v : Multiplicative ℝ →* Unitary H,
          v (Multiplicative.ofAdd 1) = u ∧
          (∀ x : H, Continuous fun t : ℝ => v (Multiplicative.ofAdd t) x) ∧
          ∀ t : ℝ, IsUniform q (v (Multiplicative.ofAdd t))

theorem main : Realizable := by sorry

end OMA.S_arxiv_2003_12732
