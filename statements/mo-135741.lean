import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.Basic
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Reachability in dynamic random graphs

Source: https://mathoverflow.net/questions/135741

At time $t$, distinct planar nodes are adjacent when their Euclidean distance
is strictly less than $r$. A temporal path can wait at a node and can traverse
an edge at its contact time. Contact times are nondecreasing and lie in
$[0,T]$. The event requires the specified source to reach each node in a set
of targets. A singleton gives a single destination and the full set gives
reachability to every node.

The probability is a supremum of finite graph probabilities on nested time grids
that include both endpoints. These are computed from the joint laws of the
sampled positions. This part works with any coupling and almost surely continuous
paths. The continuous-time event is measurable in the completed probability
space. For Brownian motion the formula uses the sampled coordinates, arbitrary
initial positions, and speed multipliers on the standard Brownian displacements. For independent coordinates the joint law is explicitly
the product of the laws obtained by summing independent Gaussian time
increments. Each increment has variance equal to the elapsed time, and each
coordinate starts with displacement zero.
-/

namespace OMA.S_mo_135741

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

noncomputable section

universe u

abbrev Plane := PiLp 2 (fun _ : Fin 2 ↦ ℝ)

/-- A step may wait or traverse an edge at the arrival time. -/
def Step {ι : Type*} {n : ℕ} (time : ι → ℝ≥0) (x : ι → Fin n → Plane) (r : ℝ)
    (p q : ι × Fin n) : Prop :=
  time p.1 ≤ time q.1 ∧ (p.2 = q.2 ∨ dist (x q.1 p.2) (x q.1 q.2) < r)

/-- Temporal reachability from the initial time to the final time. -/
def Reaches {ι : Type*} {n : ℕ} (time : ι → ℝ≥0) (x : ι → Fin n → Plane) (r : ℝ)
    (lo hi : ι) (a b : Fin n) : Prop :=
  Relation.ReflTransGen (Step time x r) (lo, a) (hi, b)

/-- Dyadic times in the time horizon, together with its endpoints. -/
def timeGrid (T : ℝ≥0) (m : ℕ) : Finset ℝ≥0 :=
  insert 0 (insert T ((Finset.range (⌊T * (2 : ℝ≥0) ^ m⌋₊ + 1)).image
    (fun j : ℕ ↦ (j : ℝ≥0) / (2 : ℝ≥0) ^ m)))

def timeStart (T : ℝ≥0) : Set.Iic T := ⟨0, Set.mem_Iic.mpr (by positivity)⟩

def timeEnd (T : ℝ≥0) : Set.Iic T := ⟨T, Set.mem_Iic.mpr le_rfl⟩

def gridStart (T : ℝ≥0) (m : ℕ) : timeGrid T m := ⟨0, by simp [timeGrid]⟩

def gridEnd (T : ℝ≥0) (m : ℕ) : timeGrid T m := ⟨T, by simp [timeGrid]⟩

/-- The event of reaching every specified target by time $T$. -/
def reachEvent {Ω : Type*} {n : ℕ} (X : ℝ≥0 → Ω → Fin n → Plane)
    (r : ℝ) (T : ℝ≥0) (a : Fin n) (targets : Set (Fin n)) : Set Ω :=
  {ω | ∀ b ∈ targets, Reaches Subtype.val (fun t : Set.Iic T ↦ X t ω) r
    (timeStart T) (timeEnd T) a b}

/-- The same event in the finite directed graph on sampled times and nodes. -/
def gridEvent {n : ℕ} (r : ℝ) (T : ℝ≥0) (a : Fin n) (targets : Set (Fin n))
    (m : ℕ) : Set (timeGrid T m → Fin n → Plane) :=
  {x | ∀ b ∈ targets, Reaches Subtype.val x r (gridStart T m) (gridEnd T m) a b}

def sampledLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {n : ℕ}
    (X : ℝ≥0 → Ω → Fin n → Plane) (T : ℝ≥0) (m : ℕ) :
    Measure (timeGrid T m → Fin n → Plane) :=
  μ.map (fun ω t ↦ X t ω)

/-- The probability can be recovered from the joint laws at finitely many times. -/
def SampledFormula : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (X : ℝ≥0 → Ω → Fin n → Plane)
    (r : ℝ) (T : ℝ≥0) (a : Fin n) (targets : Set (Fin n)),
    (∀ t, AEMeasurable (X t) μ) →
    (∀ᵐ ω ∂μ, Continuous (fun t ↦ X t ω)) →
    NullMeasurableSet (reachEvent X r T a targets) μ ∧
    μ (reachEvent X r T a targets) =
      ⨆ m : ℕ, sampledLaw μ X T m (gridEvent r T a targets m)

def positions {n : ℕ} (initial : Fin n → Plane) (speed : Fin n → ℝ≥0)
    (w : Fin n × Fin 2 → ℝ) (i : Fin n) : Plane :=
  initial i + (speed i : ℝ) • WithLp.toLp 2 (fun k ↦ w (i, k))

def brownianPositions {Ω : Type*} {n : ℕ} (initial : Fin n → Plane)
    (speed : Fin n → ℝ≥0) (W : (Fin n × Fin 2) → ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) : Fin n → Plane :=
  positions initial speed (fun i ↦ W i t ω)

def brownianGridEvent {n : ℕ} (initial : Fin n → Plane) (speed : Fin n → ℝ≥0)
    (r : ℝ) (T : ℝ≥0) (a : Fin n) (targets : Set (Fin n)) (m : ℕ) :
    Set ((Fin n × Fin 2) → timeGrid T m → ℝ) :=
  (fun w t ↦ positions initial speed (fun i ↦ w i t)) ⁻¹' gridEvent r T a targets m

/-- The centered real Gaussian measure of variance `v`, including the
point mass at zero when the variance vanishes. -/
def centeredGaussian (v : ℝ≥0) : Measure ℝ :=
  if v = 0 then Measure.dirac 0
  else volume.withDensity (fun x ↦ ENNReal.ofReal
    (Real.exp (-(x ^ 2) / (2 * v)) / Real.sqrt (2 * Real.pi * v)))

/-- The preceding time in a finite schedule, or zero before its first sample. -/
def previousTime (I : Finset ℝ≥0) (t : ℝ≥0) : ℝ≥0 :=
  (insert 0 (I.filter (fun s ↦ s < t))).max' (by simp)

/-- A standard real Brownian coordinate sampled at a finite set of times.
The independent increments are summed up to each sample time. -/
def brownianCoordinateLaw (I : Finset ℝ≥0) : Measure (I → ℝ) :=
  (Measure.pi (fun t : I ↦ centeredGaussian (t.val - previousTime I t.val))).map
    (fun jump t ↦ ∑ s : I, if s.val ≤ t.val then jump s else 0)

/-- A standard scalar Brownian motion, specified by its finite-dimensional
laws and almost sure path continuity. -/
structure BrownianCoordinate {Ω : Type*} [MeasurableSpace Ω]
    (W : ℝ≥0 → Ω → ℝ) (μ : Measure Ω) : Prop where
  aemeasurable : ∀ t, AEMeasurable (W t) μ
  continuous_path : ∀ᵐ ω ∂μ, Continuous (fun t ↦ W t ω)
  sampled_law : ∀ I : Finset ℝ≥0,
    μ.map (fun ω (t : I) ↦ W t ω) = brownianCoordinateLaw I

/-- The finite-dimensional formula for Brownian motion, with an explicit
product of Gaussian measures in the independent model. -/
def BrownianFormula : Prop :=
  ∀ {Ω : Type u} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (n : ℕ) (initial : Fin n → Plane) (speed : Fin n → ℝ≥0)
    (W : (Fin n × Fin 2) → ℝ≥0 → Ω → ℝ) (r : ℝ) (T : ℝ≥0)
    (a : Fin n) (targets : Set (Fin n)),
    (∀ i, BrownianCoordinate (W i) μ) →
    (μ (reachEvent (brownianPositions initial speed W) r T a targets) =
      ⨆ m : ℕ, (μ.map (fun ω i (t : timeGrid T m) ↦ W i t ω))
        (brownianGridEvent initial speed r T a targets m)) ∧
    (iIndepFun (fun i ω t ↦ W i t ω) μ →
      μ (reachEvent (brownianPositions initial speed W) r T a targets) =
        ⨆ m : ℕ, (Measure.pi (fun _ : Fin n × Fin 2 ↦
          brownianCoordinateLaw (timeGrid T m)))
          (brownianGridEvent initial speed r T a targets m))

/-- Continuous-time reachability probabilities are given by the finite sampled
graph formulas, including the Gaussian product formula for independent motions. -/
theorem main : SampledFormula ∧ BrownianFormula := by sorry

end

end OMA.S_mo_135741
