import Mathlib

/-!
# Density of smooth compactly supported radial functions among radial functions in H^1_0(B)

Source: https://mathoverflow.net/questions/471572

Let `B` be the open unit ball in `ℝ^N`. Given a radial function `u ∈ H^1_0(B)`, the question asks
whether there exists a sequence `u_n ∈ C^∞_{0,rad}(B)` converging to `u` in `H^1_0(B)`.

Formalization choices:
* `ℝ^N` is `EuclideanSpace ℝ (Fin N)` with its canonical Lebesgue measure `volume`, and `B` is
  `Metric.ball (0 : EuclideanSpace ℝ (Fin N)) 1`.
* `C^∞_0(B)` (`IsSmoothCompactInBall`) consists of functions `v : EuclideanSpace ℝ (Fin N) → ℝ`
  that are infinitely differentiable (`ContDiff ℝ (⊤ : ℕ∞) v`) and have compact support contained
  in `B` (`HasCompactSupport v ∧ tsupport v ⊆ unitBall N`).
* `IsRadial` means invariant under every linear isometry `g : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] _`.
* `H^1_0(B)` (`InH10Ball u gradU`) is the `H^1(B)`-closure of `C^∞_0(B)`: `u` and `gradU` lie in
  `L^2(B)` and there exists a sequence `v_n ∈ C^∞_0(B)` with `v_n → u` and `fderiv ℝ v_n → gradU`
  in `L^2(B)`.
* A radial element of `H^1_0(B)` satisfies `IsAERadialOnBall u`: for every linear isometry `g`,
  `u (g x) = u x` for almost every `x ∈ B` (equivariance of `gradU` is not assumed and follows
  automatically).
-/

namespace OMA.S_mo_471572

open MeasureTheory Filter Topology

/-- The open unit ball in `ℝ^N`. -/
def unitBall (N : ℕ) : Set (EuclideanSpace ℝ (Fin N)) :=
  Metric.ball 0 1

/-- Smooth functions with compact support contained in the open unit ball `B`. -/
def IsSmoothCompactInBall {N : ℕ} (v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) v ∧ HasCompactSupport v ∧ tsupport v ⊆ unitBall N

/-- Pointwise radiality: invariance under every linear isometry of `ℝ^N`. -/
def IsRadial {N : ℕ} (v : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ (g : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N))
    (x : EuclideanSpace ℝ (Fin N)), v (g x) = v x

/-- Almost-everywhere radiality on the unit ball `B`. -/
def IsAERadialOnBall {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ) : Prop :=
  ∀ g : EuclideanSpace ℝ (Fin N) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N),
    ∀ᵐ x ∂(volume.restrict (unitBall N)), u (g x) = u x

/-- Membership of `(u, gradU)` in `H^1_0(B)` as the `H^1(B)`-closure of `C^∞_0(B)`. -/
def InH10Ball {N : ℕ} (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (gradU : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)) : Prop :=
  MemLp u 2 (volume.restrict (unitBall N)) ∧
  MemLp gradU 2 (volume.restrict (unitBall N)) ∧
  ∃ v : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
    (∀ n, IsSmoothCompactInBall (v n)) ∧
    Tendsto (fun n => ∫ x in unitBall N, ‖v n x - u x‖ ^ 2) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ x in unitBall N, ‖fderiv ℝ (v n) x - gradU x‖ ^ 2) atTop (𝓝 0)

theorem main :
    ∀ (N : ℕ) (u : EuclideanSpace ℝ (Fin N) → ℝ)
      (gradU : EuclideanSpace ℝ (Fin N) → (EuclideanSpace ℝ (Fin N) →L[ℝ] ℝ)),
      InH10Ball u gradU →
      IsAERadialOnBall u →
      ∃ uSeq : ℕ → EuclideanSpace ℝ (Fin N) → ℝ,
        (∀ n, IsSmoothCompactInBall (uSeq n) ∧ IsRadial (uSeq n)) ∧
        Tendsto (fun n => ∫ x in unitBall N, ‖uSeq n x - u x‖ ^ 2) atTop (𝓝 0) ∧
        Tendsto (fun n => ∫ x in unitBall N, ‖fderiv ℝ (uSeq n) x - gradU x‖ ^ 2) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_471572
