import Mathlib

/-! The domains of generators of Markov processes and moment of hitting times
https://mathoverflow.net/questions/362713 -/

namespace OMA.S_mo_362713

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

abbrev Path (M : Type*) [TopologicalSpace M] := C(ℝ≥0, M)

/-- The coordinate sigma field on continuous paths. -/
instance {M : Type*} [TopologicalSpace M] [MeasurableSpace M] : MeasurableSpace (Path M) :=
  MeasurableSpace.comap (fun w : Path M => (w : ℝ≥0 → M)) inferInstance

noncomputable def expTime (s : ℝ≥0∞) : ℝ≥0∞ :=
  if s = ∞ then ∞ else ENNReal.ofReal (Real.exp s.toReal)

noncomputable def hitting {M : Type*} [TopologicalSpace M] (w : Path M) (K : Set M) : ℝ≥0∞ :=
  ⨅ t : {t : ℝ≥0 // w t ∈ K}, (t.val : ℝ≥0∞)

/-- The strong Markov identity tested on events in the stopping-time sigma field. -/
def StrongMarkov {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (P : M → Measure (Path M)) : Prop :=
  let F := fun t : ℝ≥0 => ⨆ s : ℝ≥0, ⨆ (_ : s ≤ t),
    MeasurableSpace.comap (fun w : Path M => w s) ‹MeasurableSpace M›
  ∀ (x : M) (τ : Path M → ℝ≥0),
    (∀ t : ℝ≥0, MeasurableSet[F t] {w | τ w ≤ t}) →
    ∀ (A : Set (Path M)),
    (∀ t : ℝ≥0, MeasurableSet[F t] (A ∩ {w | τ w ≤ t})) →
    ∀ (u : ℝ≥0) (B : Set M), MeasurableSet B →
      (∫⁻ w in A, B.indicator (fun _ => (1 : ℝ≥0∞)) (w (τ w + u)) ∂P x) =
      ∫⁻ w in A, P (w (τ w)) {v | v u ∈ B} ∂P x

noncomputable def transition {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (P : M → Measure (Path M)) (t : ℝ≥0) (f : M → ℝ) (x : M) : ℝ :=
  ∫ w, f (w t) ∂P x

noncomputable def moment {M : Type*} [TopologicalSpace M] [MeasurableSpace M]
    (P : M → Measure (Path M)) (K : Set M) (x : M) : ℝ≥0∞ :=
  ∫⁻ w, expTime (hitting w K) ∂P x

theorem main :
    ∀ (M : Type) [MetricSpace M] [LocallyCompactSpace M] [TopologicalSpace.SeparableSpace M]
      [MeasurableSpace M] [BorelSpace M]
      (μ : Measure M) [IsFiniteMeasure μ]
      (P : M → Measure (Path M)),
      (∀ x, IsProbabilityMeasure (P x)) → Measurable P →
      (∀ x, ∀ᵐ w ∂P x, w 0 = x) →
      StrongMarkov P →
      (∀ (t : ℝ≥0) (f g : M → ℝ), Measurable f → Measurable g →
        (∃ c, ∀ x, |f x| ≤ c) → (∃ c, ∀ x, |g x| ≤ c) →
        (∫ x, f x * transition P t g x ∂μ) = ∫ x, transition P t f x * g x ∂μ) →
      ∀ K : Set M, IsCompact K →
      (∀ x, AEMeasurable (hitting · K) (P x)) →
      (∃ C : ℝ≥0∞, C < ∞ ∧ ∀ x, moment P K x ≤ C) →
      let h : M → ℝ := fun x => (moment P K x).toReal
      ∃ (q : ℝ≥0 → Lp ℝ 2 μ) (H : Lp ℝ 2 μ),
        (⇑H =ᵐ[μ] h) ∧
        (∀ t : ℝ≥0, ⇑(q t) =ᵐ[μ] fun x => ((t : ℝ)⁻¹) * (transition P t h x - h x)) ∧
        Tendsto q (𝓝[Set.Ioi 0] 0) (𝓝 (-H)) := by
  sorry

end OMA.S_mo_362713
