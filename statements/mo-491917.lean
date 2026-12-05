import Mathlib

/-!
Source: https://mathoverflow.net/questions/491917

For a bounded linear map carrying the open unit ball onto the open unit
ball, equality on the closed unit balls is equivalent to the existence of
a preimage of equal norm for every vector. A finite-dimensional kernel
guarantees these minimum-norm preimages without a reflexivity assumption.
-/

namespace OMA.S_mo_491917

def AttainsQuotientNorm {K X Y : Type*} [RCLike K]
    [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [NormedSpace K X] [NormedSpace K Y] (T : X →L[K] Y) : Prop :=
  ∀ y : Y, ∃ x : X, T x = y ∧ ‖x‖ = ‖y‖

theorem main :
    ∀ (K X Y : Type) [RCLike K] [NormedAddCommGroup X] [NormedAddCommGroup Y]
      [NormedSpace K X] [NormedSpace K Y] [CompleteSpace X] [CompleteSpace Y]
      (T : X →L[K] Y),
      T '' Metric.ball (0 : X) 1 = Metric.ball (0 : Y) 1 →
        ((T '' Metric.closedBall (0 : X) 1 = Metric.closedBall (0 : Y) 1 ↔
          AttainsQuotientNorm T) ∧
          (FiniteDimensional K (T : X →ₗ[K] Y).ker → AttainsQuotientNorm T)) := by sorry

end OMA.S_mo_491917
