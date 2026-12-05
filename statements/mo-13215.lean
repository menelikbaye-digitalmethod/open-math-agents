import Mathlib

/-!
# MathOverflow 13215: approximation of Sobolev functions vanishing on the reduced boundary

Source: https://mathoverflow.net/questions/13215
-- Credit: @max-otc

Let `Ω ⊆ ℝ^N` be open and bounded, `E ⊆ Ω` a Caccioppoli set (finite perimeter),
`U ⊆ Ω` open and `w ∈ W_0^{1,p}(Ω)`. Suppose `∫_E div(η w) = 0` for all
`η ∈ C^1_c(U; ℝ^N)`. Question: is there a sequence `w_n ∈ C^1_c(Ω)` with
`H^{N-1}(U ∩ ∂*E ∩ [w_n ≠ 0]) = 0` and `w_n → w` in `W^{1,p}(Ω)`?
The claim stated below is that such a sequence always exists. (The answer refutes it for `p ≤ N`.)

Conventions:
* `Euc N = ℝ^N` with the Euclidean norm; `1 ≤ N`, `1 ≤ p < ∞`.
* `IsWeakGrad Ω p w g`: `w, g ∈ L^p(Ω)` and `g` is the weak gradient of `w` in `Ω`.
* `w ∈ W_0^{1,p}(Ω)`: the limit in `W^{1,p}(Ω)` of a sequence of `C_c^∞(Ω)` functions.
* `div(η w)` is `w div η + ∇w · η` (weak gradient `g`).
* Caccioppoli: there is a locally finite Borel measure `μ = |D1_E|` and a Borel `ν` with `|ν| = 1`
  `μ`-a.e. (the inner normal) such that `∫_E div φ = - ∫ φ · ν dμ` for all `φ ∈ C^1_c(ℝ^N; ℝ^N)`.
  The theorem quantifies over all such `(μ, ν)`, which are unique `μ`-a.e.
* `∂*E` is the reduced boundary: points `x` with `μ(B_r(x)) > 0` for all `r > 0` such that
  the averages of `ν` over `B_r(x)` w.r.t. `μ` converge, as `r → 0`, to a unit vector.
* Convergence in `W^{1,p}(Ω)`: `L^p(Ω)` convergence of the functions and of their gradients.
-/

namespace OMA.S_mo_13215

open MeasureTheory Filter Topology

/-- Euclidean space `ℝ^N`. -/
abbrev Euc (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- `w ∈ L^p(Ω)` with weak gradient `g ∈ L^p(Ω; ℝ^N)` in `Ω`. -/
def IsWeakGrad {N : ℕ} (Ω : Set (Euc N)) (p : ℝ) (w : Euc N → ℝ) (g : Euc N → Euc N) : Prop :=
  MemLp w (ENNReal.ofReal p) (volume.restrict Ω) ∧
  MemLp g (ENNReal.ofReal p) (volume.restrict Ω) ∧
  ∀ φ : Euc N → ℝ, (∀ k : ℕ, ContDiff ℝ k φ) → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∀ i : Fin N,
      ∫ x in Ω, w x * fderiv ℝ φ x (EuclideanSpace.single i 1)
        = - ∫ x in Ω, g x i * φ x

/-- `(μ, ν)` is the Gauss–Green data of `E`: `D 1_E = ν μ` with `ν` the inner normal. -/
def GaussGreenData {N : ℕ} (E : Set (Euc N)) (μ : Measure (Euc N)) (ν : Euc N → Euc N) : Prop :=
  IsLocallyFiniteMeasure μ ∧ Measurable ν ∧ (∀ᵐ x ∂μ, ‖ν x‖ = 1) ∧
  ∀ φ : Euc N → Euc N, ContDiff ℝ 1 φ → HasCompactSupport φ →
    ∫ x in E, (∑ i : Fin N, fderiv ℝ φ x (EuclideanSpace.single i 1) i)
      = - ∫ x, inner ℝ (φ x) (ν x) ∂μ

/-- The reduced boundary `∂*E` determined by the Gauss–Green data `(μ, ν)`. -/
def reducedBoundary {N : ℕ} (μ : Measure (Euc N)) (ν : Euc N → Euc N) : Set (Euc N) :=
  {x | (∀ r : ℝ, 0 < r → 0 < μ (Metric.ball x r)) ∧
    ∃ v : Euc N, ‖v‖ = 1 ∧
      Tendsto (fun r : ℝ => ((μ (Metric.ball x r)).toReal)⁻¹ • ∫ y in Metric.ball x r, ν y ∂μ)
        (𝓝[>] 0) (𝓝 v)}

theorem main : ∀ (N : ℕ) (p : ℝ), 1 ≤ N → 1 ≤ p →
    ∀ (Ω E U : Set (Euc N)), IsOpen Ω → Bornology.IsBounded Ω →
    MeasurableSet E → E ⊆ Ω → IsOpen U → U ⊆ Ω →
    ∀ (μ : Measure (Euc N)) (ν : Euc N → Euc N), GaussGreenData E μ ν →
    ∀ (w : Euc N → ℝ) (g : Euc N → Euc N), IsWeakGrad Ω p w g →
    (∃ φ : ℕ → Euc N → ℝ,
      (∀ n, (∀ k : ℕ, ContDiff ℝ k (φ n)) ∧ HasCompactSupport (φ n) ∧ tsupport (φ n) ⊆ Ω) ∧
      Tendsto (fun n => eLpNorm (fun x => φ n x - w x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => gradient (φ n) x - g x) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0)) →
    (∀ η : Euc N → Euc N, ContDiff ℝ 1 η → HasCompactSupport η → tsupport η ⊆ U →
      ∫ x in E, (w x * (∑ i : Fin N, fderiv ℝ η x (EuclideanSpace.single i 1) i)
        + inner ℝ (g x) (η x)) = 0) →
    ∃ wn : ℕ → Euc N → ℝ,
      (∀ n, ContDiff ℝ 1 (wn n) ∧ HasCompactSupport (wn n) ∧ tsupport (wn n) ⊆ Ω ∧
        MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1)
          (U ∩ reducedBoundary μ ν ∩ {x | wn n x ≠ 0}) = 0) ∧
      Tendsto (fun n => eLpNorm (fun x => wn n x - w x) (ENNReal.ofReal p) (volume.restrict Ω))
        atTop (𝓝 0) ∧
      Tendsto (fun n => eLpNorm (fun x => gradient (wn n) x - g x) (ENNReal.ofReal p)
        (volume.restrict Ω)) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_13215
