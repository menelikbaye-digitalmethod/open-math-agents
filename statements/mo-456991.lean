import Mathlib

/-!
# MathOverflow 456991: Compactness of the unit ball in the space of Radon measures w.r.t. the Kantorovich-Rubinstein norm

Source: https://mathoverflow.net/questions/456991
Credit: @YevhenDiachenko0

`(X, d)` is a metric space with base point `x₀`, `M₀¹(X)` is the space of balanced (`μ(X) = 0`)
signed Radon measures with finite first moment, and
`‖μ‖_KR = sup { ∫ f dμ : f 1-Lipschitz, f(x₀) = 0 }`. The question: is
`M = { μ ∈ M₀¹(X) : |μ|(X) ≤ 1, ∫ d(x, x₀) d|μ|(x) ≤ 1 }` compact for the KR norm, when
(i) `X` is locally compact, (ii) `X` is the unit ball of a Banach space, (iii) `X` is a Banach
space?

Conventions. Measures are finite signed Borel measures (`SignedMeasure X`); `|μ|` is the total
variation `μ⁺ + μ⁻` and Radon means that `|μ|` is inner regular with respect to compact sets;
`∫ f dμ` is `∫ f dμ⁺ - ∫ f dμ⁻` for the Jordan decomposition. The supremum defining the KR norm
is taken in the extended reals. Compactness of `M` in the normed space `(M₀¹(X), ‖·‖_KR)` is
stated as sequential compactness (equivalent in a metric space): every sequence in `M` has a
subsequence converging in KR norm to an element of `M`. The unit ball is the closed unit ball
with base point `0`. The statement says that at least one of the three scenarios has a positive
answer (for all spaces of that kind); its negation says that all three fail.
-/

namespace OMA.S_mo_456991

open MeasureTheory Filter Topology

/-- `∫ f dμ` for a signed measure `μ`, through its Jordan decomposition. -/
noncomputable def sInt {X : Type} [MeasurableSpace X] (μ : SignedMeasure X) (f : X → ℝ) : ℝ :=
  ∫ x, f x ∂μ.toJordanDecomposition.posPart - ∫ x, f x ∂μ.toJordanDecomposition.negPart

/-- The Kantorovich-Rubinstein norm (supremum in the extended reals). -/
noncomputable def KR {X : Type} [MetricSpace X] [MeasurableSpace X] (x₀ : X)
    (μ : SignedMeasure X) : EReal :=
  ⨆ f : {f : X → ℝ // LipschitzWith 1 f ∧ f x₀ = 0}, ((sInt μ f.1 : ℝ) : EReal)

/-- The set `M`: balanced signed Radon measures with total variation at most `1` and first
moment at most `1`. -/
def M {X : Type} [MetricSpace X] [MeasurableSpace X] (x₀ : X) : Set (SignedMeasure X) :=
  {μ | μ.totalVariation.InnerRegular ∧ μ Set.univ = 0 ∧ μ.totalVariation Set.univ ≤ 1 ∧
    ∫⁻ x, ENNReal.ofReal (dist x x₀) ∂μ.totalVariation ≤ 1}

/-- `M` is (sequentially) compact for the KR norm. -/
def KRCompact (X : Type) [MetricSpace X] [MeasurableSpace X] (x₀ : X) : Prop :=
  ∀ u : ℕ → SignedMeasure X, (∀ n, u n ∈ M x₀) →
    ∃ μ ∈ M x₀, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => KR x₀ (u (φ n) - μ)) atTop (𝓝 0)

theorem main :
    (∀ (X : Type) [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [LocallyCompactSpace X]
      (x₀ : X), KRCompact X x₀) ∨
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E],
      KRCompact (Metric.closedBall (0 : E) 1) ⟨0, Metric.mem_closedBall_self zero_le_one⟩) ∨
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
      [MeasurableSpace E] [BorelSpace E], KRCompact E 0) := by
  sorry

end OMA.S_mo_456991
