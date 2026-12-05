import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRight
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# First-exit tests for supermartingales

Source: https://mathoverflow.net/questions/138520

For continuous paths and finite interval exits, first extend the
deterministic-time test to random interior anchors by strict dyadic
ceilings. On the event of starting inside the interval the eventual
exit is unchanged, and both start and exit values are bounded by the
interval. This gives the conditional test by summing over the countable
rounded times and taking dominated limits. Outside the interval exit
is immediate.

Stop the process at an outer interval, then use exits from neighboring
spatial grid points. The sampled values form a discrete supermartingale.
At the first spatial step ending after the observation time, the stopped
value differs from the observed value by at most the grid interval width.
Continuity on a compact time interval bounds the number of preceding grid
crossings. Optional sampling, shrinking the mesh and localization give
the continuous-path conclusion. Lean checks the pathwise grid facts, the
interior rounded-start integral step, ladder stopping and mean transfer.

For càdlàg paths, the two equiprobable trajectories defined below have
finite exits from bounded intervals. Before time 1, the expectation of
the interval-exit payoff is at most zero. After time 1 both trajectories
are nonincreasing. Nonetheless the mean at time 1 is 1/2. Lean checks the
counterexample's actual conditional expectation in its natural filtration.
-/

open Set Filter MeasureTheory
open scoped ENNReal Topology

namespace ExitSupermartingale

noncomputable section

/-- A fair coin chooses which jump occurs. Both branches decrease after their jump. -/
def trajectory (heads : Bool) (t : ℝ) : ℝ :=
  if heads then (if t<1 then 0 else 1-max 0 (t-2))
  else (if t<2 then 0 else 1-t)

def exitSet (heads : Bool) (s a b : ℝ) : Set ℝ :=
  {t | s ≤ t ∧ (trajectory heads t ≤ a ∨ b ≤ trajectory heads t)}

def firstExit (heads : Bool) (s a b : ℝ) : ℝ := sInf (exitSet heads s a b)

def observe (s : ℝ) (f : Bool → ℝ) (heads : Bool) : ℝ :=
  if s<1 then (f false+f true)/2 else f heads

def fairCoin : Measure Bool :=
  (1/2 : ℝ≥0∞) • (Measure.dirac false + Measure.dirac true)

abbrev observation (s : ℝ) : MeasurableSpace Bool := if s<1 then ⊥ else ⊤

abbrev naturalObservation (s : ℝ) : MeasurableSpace Bool :=
  ⨆ t : Iic s, MeasurableSpace.comap (fun h : Bool => trajectory h t) (borel ℝ)

end

end ExitSupermartingale

namespace SpatialExit

noncomputable section

def IsExit (x : ℝ → ℝ) (a b start finish : ℝ) : Prop :=
  start ≤ finish ∧ x finish ∉ Ioo a b ∧ ∀ t ∈ Ico start finish, x t ∈ Ioo a b

def insideValue (a b anchor value : ℝ) : ℝ := by
  classical
  exact if anchor ∈ Ioo a b then value else 0

end

end SpatialExit

namespace OMA.S_mo_138520

open ExitSupermartingale SpatialExit

theorem main :
    (∀ (heads : Bool) (t : ℝ),
      ContinuousWithinAt (trajectory heads) (Ici t) t ∧
      ∃ l : ℝ, Tendsto (trajectory heads) (𝓝[<] t) (𝓝 l)) ∧
    (∀ (heads : Bool) (s a b : ℝ),
      IsLeast (exitSet heads s a b) (firstExit heads s a b)) ∧
    (∀ (s a b : ℝ),
      fairCoin[(fun h => trajectory h (firstExit h s a b))|naturalObservation s] ≤ᵐ[fairCoin]
      fun h => trajectory h s) ∧
    (∀ (σ : ℕ → Bool → ℝ)
    (large : ∀ b, Tendsto (fun n => σ n b) atTop atTop),
      ∃ n, (∫ b, trajectory b (min 0 (σ n b)) ∂fairCoin) <
      ∫ b, trajectory b (min 1 (σ n b)) ∂fairCoin) ∧
    (∀ (x : ℝ → ℝ) (a b s u : ℝ) (hExit : IsExit x a b s u)
    (hInside : x s ∈ Ioo a b) (round : ℕ → ℝ) (hRound : Tendsto round atTop (𝓝 s))
    (hAfter : ∀ k, s ≤ round k),
      ∀ᶠ k in atTop, IsExit x a b (round k) u ∧ x (round k) ∈ Ioo a b) ∧
    (∀ (x : ℝ → ℝ) (hx : Continuous x) (a b s u : ℝ)
    (hExit : IsExit x a b s u) (hInside : x s ∈ Ioo a b),
      x u ∈ Icc a b ∧ (x u = a ∨ x u = b)) ∧
    (∀ (x : ℝ → ℝ) (a b s t u δ : ℝ) (hExit : IsExit x a b s u)
    (hStart : s ≤ t) (hEnd : t ≤ u) (hBoundary : x u ∈ Icc a b)
    (hWidth : b - a ≤ δ),
      |x u - x t| ≤ δ) ∧
    (∀ (x : ℝ → ℝ) (s t ε : ℝ) (hε : 0 < ε)
    (hx : ContinuousOn x (Icc s t)) (clock : ℕ → ℝ) (hClock : Monotone clock)
    (hStep : ∀ k, ε ≤ |x (clock (k + 1)) - x (clock k)|),
      ¬ ∀ k, clock k ∈ Icc s t) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (f g : Ω → ℝ) (hg : Integrable g μ)
    (hApprox : ∀ δ : ℝ, 0 < δ → ∃ h : Ω → ℝ, Integrable h μ ∧
      (∀ᵐ ω ∂μ, |g ω - h ω| ≤ δ) ∧ (∫ ω, h ω ∂μ) ≤ ∫ ω, f ω ∂μ),
      (∫ ω, g ω ∂μ) ≤ ∫ ω, f ω ∂μ) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : ℕ → Ω → ℝ) (N : Ω → ℕ) (hN : Measurable N)
    (hY : ∀ k, Integrable (Y k) μ) (B : Ω → ℝ) (hB : Integrable B μ)
    (hBound : ∀ k ω, |Y k ω| ≤ B ω)
    (hStep : ∀ k, (∫ ω in {ω | k < N ω}, Y (k + 1) ω ∂μ) ≤
      ∫ ω in {ω | k < N ω}, Y k ω ∂μ),
      (∫ ω, Y (N ω) ω ∂μ) ≤ ∫ ω, Y 0 ω ∂μ) ∧
    (∀ (Ω : Type*) [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] (X : ℝ → Ω → ℝ) (a b : ℝ) (S U : Ω → ℝ)
    (roundStart roundExit : ℕ → Ω → ℝ)
    (hPath : ∀ᵐ ω ∂μ,
      Continuous (fun t => X t ω) ∧ X (S ω) ω ∈ Ioo a b ∧
      IsExit (fun t => X t ω) a b (S ω) (U ω) ∧
      Tendsto (fun k => roundStart k ω) atTop (𝓝 (S ω)) ∧
      (∀ k, S ω ≤ roundStart k ω) ∧
      ∀ k, IsExit (fun t => X t ω) a b (roundStart k ω) (roundExit k ω))
    (hStartMeas : ∀ k,
      AEStronglyMeasurable (fun ω => insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω)) μ)
    (hExitMeas : ∀ k,
      AEStronglyMeasurable (fun ω => insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω)) μ)
    (hMeans : ∀ k, (∫ ω, insideValue a b (X (roundStart k ω) ω) (X (roundExit k ω) ω) ∂μ) ≤
      ∫ ω, insideValue a b (X (roundStart k ω) ω) (X (roundStart k ω) ω) ∂μ),
      (∫ ω, X (U ω) ω ∂μ) ≤ ∫ ω, X (S ω) ω ∂μ) := by
  sorry

end OMA.S_mo_138520
