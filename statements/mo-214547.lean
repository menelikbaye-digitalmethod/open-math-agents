import Mathlib

/-!
# MathOverflow 214547: is an SBV function with bounded trace, bounded gradient and
# summable jump essentially bounded?

Source: https://mathoverflow.net/questions/214547
-- Credit: @max-otc

Claim stated (the asker's hoped-for estimate, which the answer refutes by a "wedding cake"
example): for `Ω ⊂ ℝ^N` open, bounded with smooth boundary, and constants `C₁, C₂, C₃ > 0`,
there is a constant `M` such that every `u ∈ SBV(Ω)` with
 (1) `‖T u‖_{L^∞(∂Ω)} < C₁`,
 (2) `‖∇u‖_{L^∞(Ω)} < C₂`,
 (3) `∫_{S_u} |u⁺ - u⁻| dH^{N-1} < C₃`
satisfies `‖u‖_{L^∞(Ω)} ≤ M`.

Conventions:
* `u ∈ SBV(Ω)` is encoded by `SBVDecomp`: `u ∈ L¹(Ω)` and
  `Du = ∇u 𝓛^N⌊Ω + (u⁺ - u⁻) ν_u H^{N-1}⌊S_u` as distributions on `Ω`, with `∇u ∈ L¹`,
  `(u⁺ - u⁻) ∈ L¹(H^{N-1}⌊S_u)`. Here `S_u` is the set of approximate jump points
  (`IsApproxJump`), `ν_u` the unit normal and `u⁺`, `u⁻` the one-sided approximate limits
  (`u⁺` on the side `(y - x)·ν > 0`).
* The trace `T u` is `t` with `lim r^{-N} ∫_{Ω ∩ B_r(x)} |u - t x| = 0` for `H^{N-1}`-a.e.
  `x ∈ ∂Ω`.
* Smooth boundary: locally `Ω = {φ < 0}` for a `C^∞` function `φ` with nonvanishing gradient.
* `‖·‖_{L^∞} < C` means the essential supremum is bounded by some `c < C`.
-/

open scoped ContDiff

namespace OMA.S_mo_214547

/-- Euclidean space `ℝ^N`. -/
abbrev E (N : ℕ) := EuclideanSpace ℝ (Fin N)

/-- Open set with `C^∞` boundary (locally a sublevel set of a smooth function with
nonvanishing gradient). -/
def SmoothBoundary {N : ℕ} (Ω : Set (E N)) : Prop :=
  ∀ x ∈ frontier Ω, ∃ U : Set (E N), IsOpen U ∧ x ∈ U ∧ ∃ φ : E N → ℝ,
    ContDiff ℝ ∞ φ ∧ (∀ y ∈ U, fderiv ℝ φ y ≠ 0) ∧ Ω ∩ U = {y ∈ U | φ y < 0}

/-- `x` is an approximate jump point with normal `ν`, upper value `a` and lower value `b`. -/
def IsApproxJump {N : ℕ} (u : E N → ℝ) (x : E N) (ν : E N) (a b : ℝ) : Prop :=
  ‖ν‖ = 1 ∧ a ≠ b ∧
  Filter.Tendsto (fun r : ℝ => (r ^ N)⁻¹ *
      ∫ y in {y | y ∈ Metric.ball x r ∧ 0 < inner ℝ (y - x) ν}, |u y - a|
        ∂MeasureTheory.volume) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) ∧
  Filter.Tendsto (fun r : ℝ => (r ^ N)⁻¹ *
      ∫ y in {y | y ∈ Metric.ball x r ∧ inner ℝ (y - x) ν < 0}, |u y - b|
        ∂MeasureTheory.volume) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

/-- The approximate jump set of `u` in `Ω`. -/
def JumpSet {N : ℕ} (Ω : Set (E N)) (u : E N → ℝ) : Set (E N) :=
  {x | x ∈ Ω ∧ ∃ ν a b, IsApproxJump u x ν a b}

/-- Divergence of a vector field. -/
noncomputable def div {N : ℕ} (φ : E N → E N) (x : E N) : ℝ :=
  ∑ i : Fin N, fderiv ℝ φ x (EuclideanSpace.single i 1) i

/-- `u ∈ SBV(Ω)` with the decomposition `Du = ∇u 𝓛^N + (u⁺ - u⁻) ν H^{N-1}⌊S_u`,
where `g = ∇u`, `ν = ν_u`, `up = u⁺`, `um = u⁻`. -/
def SBVDecomp {N : ℕ} (Ω : Set (E N)) (u : E N → ℝ) (g : E N → E N) (ν : E N → E N)
    (up um : E N → ℝ) : Prop :=
  MeasureTheory.IntegrableOn u Ω MeasureTheory.volume ∧
  MeasureTheory.Integrable g (MeasureTheory.volume.restrict Ω) ∧
  (∀ x ∈ JumpSet Ω u, IsApproxJump u x (ν x) (up x) (um x)) ∧
  MeasureTheory.AEStronglyMeasurable ν
    ((MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1)).restrict (JumpSet Ω u)) ∧
  MeasureTheory.Integrable (fun x => up x - um x)
    ((MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1)).restrict (JumpSet Ω u)) ∧
  ∀ φ : E N → E N, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * div φ x ∂MeasureTheory.volume =
      -(∫ x in Ω, inner ℝ (g x) (φ x) ∂MeasureTheory.volume)
      - ∫ x in JumpSet Ω u, (up x - um x) * inner ℝ (ν x) (φ x)
          ∂(MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1))

theorem main : ∀ (N : ℕ), 1 ≤ N → ∀ (Ω : Set (E N)), IsOpen Ω → Bornology.IsBounded Ω →
    SmoothBoundary Ω →
    MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1) (frontier Ω) < ⊤ →
    ∀ C₁ C₂ C₃ : ℝ, 0 < C₁ → 0 < C₂ → 0 < C₃ →
    ∃ M : ℝ, ∀ (u : E N → ℝ) (g ν : E N → E N) (up um t : E N → ℝ),
      SBVDecomp Ω u g ν up um →
      (∀ᵐ x ∂((MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1)).restrict (frontier Ω)),
        Filter.Tendsto (fun r : ℝ => (r ^ N)⁻¹ *
          ∫ y in Ω ∩ Metric.ball x r, |u y - t x| ∂MeasureTheory.volume)
          (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)) →
      (∃ c < C₁, ∀ᵐ x ∂((MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1)).restrict
          (frontier Ω)), |t x| ≤ c) →
      (∃ c < C₂, ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), ‖g x‖ ≤ c) →
      (∫ x in JumpSet Ω u, |up x - um x|
          ∂(MeasureTheory.Measure.hausdorffMeasure ((N : ℝ) - 1))) < C₃ →
      ∀ᵐ x ∂(MeasureTheory.volume.restrict Ω), |u x| ≤ M := by
  sorry

end OMA.S_mo_214547
