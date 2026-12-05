import Mathlib

/-!
# Is there a way to detect instantaneous states of a Feller Process from its infinitesimal generator?

Source: https://mathoverflow.net/questions/426390
Credit: @i-kacba

We use the compact subspace topology inherited from `ℝ`. The author's comment about
nonzero singleton indicators in the generator domain is read as describing their example.
-/

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace OMA.S_mo_426390

/-- The state space `{0} ∪ {1/n | n ≥ 1}`. -/
abbrev E := ↥(insert (0 : ℝ) (range fun n : ℕ => 1 / ((n : ℝ) + 1)))

instance : CompactSpace E :=
  isCompact_iff_compactSpace.mp
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).isCompact_insert_range

/-- The accumulation point of the state space. -/
def origin : E := ⟨0, mem_insert _ _⟩

/-- A right-continuous Markov family with a strongly continuous transition semigroup.
`law x` is the law used when the process starts at `x`. -/
structure FellerProcess (Ω : Type*) [MeasurableSpace Ω] where
  law : E → ProbabilityMeasure Ω
  X : ℝ≥0 → Ω → E
  measurable_X : ∀ t, Measurable (X t)
  starts_at : ∀ x, ∀ᵐ ω ∂(law x : Measure Ω), X 0 ω = x
  right_continuous : ∀ x, ∀ᵐ ω ∂(law x : Measure Ω),
    ∀ s, ContinuousWithinAt (fun t => X t ω) (Ioi s) s
  markov : ∀ x s t (B : Set E), MeasurableSet B →
    (law x : Measure Ω)[(X (s + t) ⁻¹' B).indicator (fun _ => (1 : ℝ)) |
      Filtration.natural X (fun r => (measurable_X r).stronglyMeasurable) s]
      =ᵐ[(law x : Measure Ω)]
      fun ω => ((law (X s ω) : Measure Ω) (X t ⁻¹' B)).toReal
  T : ℝ≥0 → C(E, ℝ) →L[ℝ] C(E, ℝ)
  T_apply : ∀ t f x, T t f x = ∫ ω, f (X t ω) ∂(law x : Measure Ω)
  T_zero : ∀ f, T 0 f = f
  T_add : ∀ s t f, T (s + t) f = T s (T t f)
  strongly_continuous : ∀ f, Continuous (fun t => T t f)

/-- The graph of `f ↦ Gf(0)` on the domain of the generator. The difference quotient
must converge in `C(E, ℝ)` with its supremum norm. -/
def FellerProcess.localGenerator {Ω : Type*} [MeasurableSpace Ω] (P : FellerProcess Ω) :
    Set (C(E, ℝ) × ℝ) :=
  {p | ∃ g : C(E, ℝ),
    Tendsto (fun t : ℝ≥0 => (t : ℝ)⁻¹ • (P.T t p.1 - p.1)) (𝓝[>] 0) (𝓝 g) ∧
      g origin = p.2}

/-- For a path starting at `0`, this says `inf {t ≥ 0 | w t ≠ 0} = 0`.
If a right-continuous path is nonzero at some `t ∈ (0, ε)`, openness of `{0}ᶜ`
keeps it nonzero on a right interval at `t`. The intersection with `(t, ε)`
contains a rational time. Positive rational bounds `ε` suffice by cofinality
at `0`, so the event agrees almost surely with a countably defined measurable event. -/
def ExitsImmediately (w : ℝ≥0 → E) : Prop :=
  ∀ ε : ℝ≥0, 0 < ε → ∃ t ∈ Ioo 0 ε, w t ≠ origin

/-- Under the law starting at `0`, the first exit from `0` has time zero almost surely. -/
def FellerProcess.instantaneousAtZero {Ω : Type*} [MeasurableSpace Ω]
    (P : FellerProcess Ω) : Prop :=
  ∀ᵐ ω ∂(P.law origin : Measure Ω), ExitsImmediately (fun t => P.X t ω)

/-- Can one predicate on the local generator graph detect instantaneity at `0` for
all such Feller processes? -/
theorem main :
    ∃ detects : Set (C(E, ℝ) × ℝ) → Prop,
      ∀ (Ω : Type*) [MeasurableSpace Ω] (P : FellerProcess Ω),
        detects P.localGenerator ↔ P.instantaneousAtZero := by
  sorry

end OMA.S_mo_426390
