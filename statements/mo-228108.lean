import Mathlib

/-!
# Completion of C_{0,rad}^∞(Ω) under the L²-Laplacian norm

Source: https://mathoverflow.net/questions/228108

Question (MathOverflow 228108). Let `Ω` be the unit ball centered at zero in `ℝ^N` (`N > 4`), and
let `C_{0,rad}^∞(Ω)` be the space of smooth radially symmetric functions compactly supported in `Ω`.
What is the completion of `C_{0,rad}^∞(Ω)` with respect to the norm
`‖u‖ = (∫_Ω |Δ u(x)|^2 dx)^{1/2}`: is it `W_0^{2,2}(Ω)` or `W_{0,rad}^{2,2}(Ω)`?

Answer: `W_{0,rad}^{2,2}(Ω)`, which is strictly smaller than `W_0^{2,2}(Ω)`.
`main` states both halves of this characterization for every dimension `N ≥ 1` (in particular
all `N > 4`):
1. Every `L²(Ω)` function `g` that lies in the `L²(Ω)`-closure of `{Δ u | u ∈ C_{0,rad}^∞(Ω)}` is
   radially symmetric a.e. (`g ∘ O =ᵐ[volume.restrict Ω] g` for every orthogonal transformation `O`),
   so the completion is contained in the radial subspace `W_{0,rad}^{2,2}(Ω)`.
2. There exists a smooth compactly supported test function `v ∈ C_0^∞(Ω) ⊆ W_0^{2,2}(Ω)` and a
   positive constant `c > 0` such that `c ≤ ‖u - v‖` for every `u ∈ C_{0,rad}^∞(Ω)`, showing that
   `C_{0,rad}^∞(Ω)` is not dense in `W_0^{2,2}(Ω)` under the `L²`-Laplacian norm.
-/

namespace OMA.S_mo_228108

open MeasureTheory
open scoped Laplacian

/-- Euclidean space `ℝ^N`. -/
abbrev RN (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- The open unit ball `Ω = B(0, 1) ⊂ ℝ^N`. -/
def unitBall (N : ℕ) : Set (RN N) := Metric.ball (0 : RN N) 1

/-- A function on `ℝ^N` is radially symmetric if it is invariant under all orthogonal linear
isometries `O : ℝ^N ≃ₗᵢ[ℝ] ℝ^N`. -/
def IsRadial {N : ℕ} (u : RN N → ℝ) : Prop :=
  ∀ (O : RN N ≃ₗᵢ[ℝ] RN N) (x : RN N), u (O x) = u x

/-- Smooth functions compactly supported inside the open unit ball `Ω`: `C_0^∞(Ω)`. -/
def IsC0Inf {N : ℕ} (u : RN N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) u ∧ tsupport u ⊆ unitBall N

/-- Radially symmetric smooth functions compactly supported inside `Ω`: `C_{0,rad}^∞(Ω)`. -/
def IsC0InfRad {N : ℕ} (u : RN N → ℝ) : Prop :=
  IsC0Inf u ∧ IsRadial u

/-- The `L²`-Laplacian norm `‖u‖ = (∫_Ω |Δ u(x)|^2 dx)^{1/2}` on the unit ball `Ω`. -/
noncomputable def laplacianNorm {N : ℕ} (u : RN N → ℝ) : ℝ :=
  Real.sqrt (∫ x in unitBall N, |Δ u x| ^ 2)

/-- The completion of `C_{0,rad}^∞(Ω)` under `‖u‖ = (∫_Ω |Δ u|^2 dx)^{1/2}` consists only of
radially symmetric elements and is strictly smaller than `W_0^{2,2}(Ω)`. -/
theorem main :
    ∀ (N : ℕ), 0 < N →
      (∀ (g : RN N → ℝ),
        MemLp g 2 (volume.restrict (unitBall N)) →
        (∀ ε : ℝ, 0 < ε →
          ∃ u : RN N → ℝ, IsC0InfRad u ∧
            Real.sqrt (∫ x in unitBall N, |Δ u x - g x| ^ 2) < ε) →
        ∀ O : RN N ≃ₗᵢ[ℝ] RN N,
          (fun x => g (O x)) =ᵐ[volume.restrict (unitBall N)] g) ∧
      (∃ (v : RN N → ℝ) (c : ℝ),
        IsC0Inf v ∧ 0 < c ∧
        ∀ u : RN N → ℝ, IsC0InfRad u → c ≤ laplacianNorm (u - v)) := by
  sorry

end OMA.S_mo_228108
