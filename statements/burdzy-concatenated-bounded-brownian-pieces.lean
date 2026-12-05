import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Process.Adapted
import Mathlib.Probability.Process.Stopping

/-!
# Bounded Brownian concatenations and a Brownian origin

Source: Krzysztof Burdzy, My favorite open problems, Problem 8,
https://sites.math.washington.edu/~burdzy/open_mathjax.php.
Credit: @OriRune

The stopped pieces are independent but need not be identically distributed. We use
Brownian stopping times with respect to usual filtrations as in Burdzy and Scheutzow,
https://arxiv.org/abs/1302.6958, Definition 2.2. A real-valued shift may be chosen on a
probability-space extension, as in the formulation in the linked October 2026 draft.
The theorem states the original question in its affirmative form, not a verdict on
that draft's purported counterexample.
-/

namespace OMA.S_burdzy_concatenated_bounded_brownian_pieces

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal

universe u

/-- A standard Brownian motion relative to a usual filtration, with a finite stopping time.
Almost-surely finite times can be represented by finite versions because the filtration
contains the probability-null sets at time zero. -/
def BrownianPiece {Ω : Type u} [m : MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ≥0 → Ω → ℝ) (T : Ω → ℝ≥0) : Prop :=
  IsBrownianReal B P ∧ ∃ F : Filtration ℝ≥0 m,
    F.IsRightContinuous ∧ (∀ s : Set Ω, P s = 0 → MeasurableSet[F 0] s) ∧
      StronglyAdapted F B ∧ IsStoppingTime F (fun ω => (T ω : WithTop ℝ≥0)) ∧
      ∀ s t : ℝ≥0, s ≤ t →
        Indep (F s) (MeasurableSpace.comap (fun ω => B t ω - B s ω) inferInstance) P

/-- A pathwise concatenation with left and right endpoints escaping to infinity.
The two limits express divergence of the corresponding sums of the nonnegative durations. -/
def Concatenates {Ω : Type u} (B : ℤ → ℝ≥0 → Ω → ℝ) (T : ℤ → Ω → ℝ≥0)
    (S : ℤ → Ω → ℝ) (X : ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  Continuous (fun t => X t ω) ∧ S 0 ω = 0 ∧ X 0 ω = 0 ∧
    Tendsto (fun k : ℕ => S (k : ℤ) ω) atTop atTop ∧
    Tendsto (fun k : ℕ => S (-(k : ℤ)) ω) atTop atBot ∧
    ∀ k : ℤ, S (k + 1) ω - S k ω = (T k ω : ℝ) ∧
      ∀ t : ℝ≥0, t < T k ω → X (S k ω + (t : ℝ)) ω - X (S k ω) ω = B k t ω

/-- At a random origin, both recentered halves are independent standard Brownian motions. -/
def HasBrownianOrigin {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) : Prop :=
  ∃ U : Ω → ℝ, AEMeasurable U P ∧
    let F : ℝ≥0 → Ω → ℝ := fun t ω => X (U ω + (t : ℝ)) ω - X (U ω) ω
    let R : ℝ≥0 → Ω → ℝ := fun t ω => X (U ω - (t : ℝ)) ω - X (U ω) ω
    IsBrownianReal F P ∧ IsBrownianReal R P ∧
      IndepFun (fun ω t => F t ω) (fun ω t => R t ω) P

/-- The extension projects measurably to the original probability space with law `P`. -/
def HasBrownianOriginOnExtension {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ → Ω → ℝ) : Prop :=
  ∃ (Ω' : Type u) (_ : MeasurableSpace Ω') (P' : Measure Ω') (_ : IsProbabilityMeasure P')
    (π : Ω' → Ω), Measurable π ∧ Measure.map π P' = P ∧
      HasBrownianOrigin P' (fun t ω' => X t (π ω'))

theorem main :
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (B : ℤ → ℝ≥0 → Ω → ℝ) (T : ℤ → Ω → ℝ≥0) (S : ℤ → Ω → ℝ)
      (X : ℝ → Ω → ℝ) (c : ℝ),
      (∀ k, BrownianPiece P (B k) (T k)) →
      iIndepFun (fun k ω => (T k ω, fun t => B k (min t (T k ω)) ω)) P →
      (∀ t, AEMeasurable (X t) P) →
      (∀ᵐ ω ∂P, ∀ k, (T k ω : ℝ) < c) →
      (∀ᵐ ω ∂P, Concatenates B T S X ω) → HasBrownianOriginOnExtension P X := by
  sorry

end OMA.S_burdzy_concatenated_bounded_brownian_pieces
