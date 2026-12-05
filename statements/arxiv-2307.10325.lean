import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Algebra.Order.Floor.Ring

/-!
# Sharp Wasserstein asymptotics for Brownian occupation on the flat torus

Source: https://arxiv.org/abs/2307.10325, Mariani–Trevisan, §1.3(1).
The interlacement constant is characterized by Theorem 1.1 for the unit ball,
with the Brownian Green-function normalization of §3.1. The torus is
represented by the half-open unit cube with its flat periodic distance.
The transportation functional is the cost, without taking a p-th root.
Credit: @OriRune
-/

namespace OMA.S_arxiv_2307_10325

open Filter MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal BigOperators Topology

noncomputable section

abbrev Vec (d : ℕ) := Fin d → ℝ

def euclideanNorm {d : ℕ} (x : Vec d) : ℝ :=
  Real.sqrt (∑ j : Fin d, (x j) ^ 2)

def flatDistance {d : ℕ} (x y : Vec d) : ℝ :=
  euclideanNorm fun j => min |x j - y j| (1 - |x j - y j|)

def fundamentalCube (d : ℕ) : Set (Vec d) :=
  {x | ∀ j, 0 ≤ x j ∧ x j < 1}

def unitBall (d : ℕ) : Set (Vec d) :=
  {x | euclideanNorm x < 1}

def ballInitial (d : ℕ) : Measure (Vec d) :=
  Measure.map (fun x : Vec d => fun j => x j / euclideanNorm x)
    (Measure.pi fun _ : Fin d => gaussianReal 0 1)

def ballCapacity (d : ℕ) : ℝ :=
  2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2 - 1)

def transportCost {d : ℕ} (p : ℝ) (dist : Vec d → Vec d → ℝ)
    (μ ν : Measure (Vec d)) : ℝ :=
  sInf {r | ∃ π : Measure (Vec d × Vec d),
    Measure.map Prod.fst π = μ ∧ Measure.map Prod.snd π = ν ∧
      r = ∫ z, dist z.1 z.2 ^ p ∂π}

def uniformCost {d : ℕ} (p : ℝ) (dist : Vec d → Vec d → ℝ)
    (S : Set (Vec d)) (μ : Measure (Vec d)) : ℝ :=
  transportCost p dist (μ.restrict S) ((μ S / volume S) • volume.restrict S)

variable {Ω : Type} [MeasurableSpace Ω]

abbrev Motion (d : ℕ) (Ω : Type) := ℕ → Fin d → ℝ≥0 → Ω → ℝ

def BrownianSample {d : ℕ} (P : Measure Ω) (W : Motion d Ω)
    (Y : ℕ → Ω → Vec d) (μ : Measure (Vec d)) : Prop :=
  (∀ i j, IsBrownianReal (W i j) P) ∧
  (∀ i j, ∀ᵐ ω ∂P, Continuous (fun t => W i j t ω)) ∧
  (iIndepFun (fun ij : ℕ × Fin d => fun ω t => W ij.1 ij.2 t ω) P) ∧
  (∀ i, AEMeasurable (Y i) P ∧ Measure.map (Y i) P = μ) ∧
  iIndepFun Y P ∧
  IndepFun (fun ω i => Y i ω) (fun ω i j t => W i j t ω) P

def path {d : ℕ} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (i : ℕ) (ω : Ω) (t : ℝ) : Vec d :=
  fun j => Y i ω j + W i j t.toNNReal ω

def ballOccupation {d : ℕ} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (n : ℕ) (ω : Ω) : Measure (Vec d) :=
  ∑ i ∈ Finset.range n, Measure.map (path W Y i ω) (volume.restrict (Set.Ici (0 : ℝ)))

def torusOccupation {d : ℕ} (W : Motion d Ω) (Y : ℕ → Ω → Vec d)
    (T : ℝ) (ω : Ω) : Measure (Vec d) :=
  Measure.map (fun (t : ℝ) j => Int.fract (path W Y 0 ω t j))
    (volume.restrict (Set.Icc (0 : ℝ) T))

def exponent (d : ℕ) (p : ℝ) : ℝ := 1 - p / ((d : ℝ) - 2)

theorem main :
    ∀ (d : ℕ) (p : ℝ), 0 < p →
      (((d = 3 ∨ d = 4) ∧ p < ((d : ℝ) - 2) / 2) ∨ 5 ≤ d) →
      ∃ c : ℝ, 0 < c ∧
        ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
          (W₁ W₂ : Motion d Ω) (Y₁ Y₂ : ℕ → Ω → Vec d),
          BrownianSample P W₁ Y₁ (ballInitial d) →
          BrownianSample P W₂ Y₂ (volume.restrict (fundamentalCube d)) →
          Tendsto (fun n : ℕ =>
            (∫ ω, uniformCost p (fun x y => euclideanNorm (x - y)) (unitBall d)
              (ballOccupation W₁ Y₁ n ω) ∂P) /
                (((n : ℝ) / ballCapacity d) ^ exponent d p * (volume (unitBall d)).toReal))
            atTop (𝓝 c) ∧
          Tendsto (fun T : ℝ =>
            (∫ ω, uniformCost p flatDistance (fundamentalCube d)
              (torusOccupation W₂ Y₂ T ω) ∂P) / (T ^ exponent d p))
            atTop (𝓝 c) := by
  sorry

end

end OMA.S_arxiv_2307_10325
