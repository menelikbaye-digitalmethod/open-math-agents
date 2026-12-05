import Mathlib

/-!
# MathOverflow 217515: Strong law of large number for semimartingale

Source: https://mathoverflow.net/questions/217515
Credit: @YevhenDiachenko0

The post asks whether every semimartingale `X` satisfies `X_t / ⟨X⟩_t → 0` as `t → ∞`
(as Brownian motion does). Conventions: time is `ℝ≥0`; a semimartingale is the standard notion
`X = X₀ + M + A` with `X₀` `ℱ₀`-measurable, `M` a càdlàg local martingale (localised by stopping
times `τₙ ↑ ∞` a.s. with each stopped process `M^{τₙ}` a martingale), `M₀ = 0`, and `A` adapted,
càdlàg, `A₀ = 0`, of bounded variation on every `[0, t]` (càdlàg is asked of every path).
`⟨X⟩` is read as the quadratic variation: a process `Q` such that for every `t` the sums of
squared increments of `X` along partitions `0 = p₀ ≤ p₁ ≤ … ≤ p_N = t` converge in probability
to `Q t` as the mesh tends to `0`. The claim is stated for every probability space, filtration and
such `X`, `Q`, with the limit holding almost surely (real division, so `x / 0 = 0`).
-/

open MeasureTheory Filter Topology NNReal

namespace OMA.S_mo_217515

/-- Every path is càdlàg: right-continuous, with a left limit at every `t > 0`. -/
def IsCadlag {Ω : Type} (X : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ ω : Ω, ∀ t : ℝ≥0, ContinuousWithinAt (fun s => X s ω) (Set.Ici t) t ∧
    (0 < t → ∃ l : ℝ, Tendsto (fun s => X s ω) (𝓝[<] t) (𝓝 l))

/-- Local martingale: càdlàg, and there are stopping times `τₙ`, nondecreasing in `n`, with
`τₙ → ∞` almost surely, such that every stopped process `M^{τₙ}` is a martingale. -/
def IsLocalMartingale {Ω : Type} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 m)
    (P : Measure Ω) (M : ℝ≥0 → Ω → ℝ) : Prop :=
  IsCadlag M ∧ ∃ τ : ℕ → Ω → WithTop ℝ≥0, (∀ n, IsStoppingTime ℱ (τ n)) ∧
    (∀ ω, Monotone (fun n => τ n ω)) ∧
    (∀ᵐ ω ∂P, ∀ t : ℝ≥0, ∀ᶠ n in atTop, (t : WithTop ℝ≥0) ≤ τ n ω) ∧
    ∀ n, Martingale (stoppedProcess M (τ n)) ℱ P

/-- Semimartingale: `X = X₀ + M + A` with `M` a local martingale, `M₀ = 0`, and `A` an adapted
càdlàg process with `A₀ = 0` whose paths have bounded variation on every `[0, t]`. -/
def IsSemimartingale {Ω : Type} [m : MeasurableSpace Ω] (ℱ : Filtration ℝ≥0 m)
    (P : Measure Ω) (X : ℝ≥0 → Ω → ℝ) : Prop :=
  StronglyMeasurable[ℱ 0] (X 0) ∧
  ∃ M A : ℝ≥0 → Ω → ℝ, IsLocalMartingale ℱ P M ∧ (∀ ω, M 0 ω = 0) ∧
    Adapted ℱ A ∧ IsCadlag A ∧ (∀ ω, A 0 ω = 0) ∧
    (∀ ω, ∀ t : ℝ≥0, BoundedVariationOn (fun s => A s ω) (Set.Icc 0 t)) ∧
    ∀ t ω, X t ω = X 0 ω + M t ω + A t ω

/-- Sum of squared increments of `X` along `p 0 ≤ p 1 ≤ … ≤ p N`. -/
noncomputable def qvSum {Ω : Type} (X : ℝ≥0 → Ω → ℝ) (p : ℕ → ℝ≥0) (N : ℕ) (ω : Ω) : ℝ :=
  ∑ i ∈ Finset.range N, (X (p (i + 1)) ω - X (p i) ω) ^ 2

/-- `Q` is the quadratic variation `⟨X⟩` of `X`: for every `t`, the sums of squared increments
along partitions of `[0, t]` converge in probability to `Q t` as the mesh tends to `0`. -/
def IsQuadVar {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (X Q : ℝ≥0 → Ω → ℝ) : Prop :=
  ∀ t : ℝ≥0, ∀ δ : ℝ, 0 < δ → ∀ η : ℝ, 0 < η → ∃ μ : ℝ≥0, 0 < μ ∧
    ∀ (N : ℕ) (p : ℕ → ℝ≥0), p 0 = 0 → p N = t → Monotone p →
      (∀ i < N, p (i + 1) - p i < μ) →
      P {ω | δ < |qvSum X p N ω - Q t ω|} < ENNReal.ofReal η

theorem main : ∀ (Ω : Type) [m : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (ℱ : Filtration ℝ≥0 m) (X Q : ℝ≥0 → Ω → ℝ), IsSemimartingale ℱ P X → IsQuadVar P X Q →
    ∀ᵐ ω ∂P, Tendsto (fun t => X t ω / Q t ω) atTop (𝓝 0) := by
  sorry

end OMA.S_mo_217515
