import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Rat

/-! The generalized Perron–Frobenius question at https://mathoverflow.net/questions/308204. -/

namespace OMA.S_mo_308204

open MeasureTheory
open scoped ENNReal

variable {d : ℕ} {V E : Type*}

def prepend (e : E) (p : ℕ → E) : ℕ → E
  | 0 => e
  | n + 1 => p n

/-- The state-conditioned laws of the Markov edge shift. The transition weight
at a vertex is zero for edges that cannot be taken from that vertex. -/
def IsMarkovLaw [MeasurableSpace E] (target : E → V) (weight : V → E → ℝ≥0∞)
    (ν : V → Measure (ℕ → E)) : Prop :=
  (∀ v, ∑' e, weight v e = 1) ∧
    ∀ v, ν v = Measure.sum fun e => weight v e • (ν (target e)).map (prepend e)

def PositiveWord (target : E → V) (weight : V → E → ℝ≥0∞) :
    V → List E → V → Prop
  | v, [], t => v = t
  | v, e :: w, t => 0 < weight v e ∧ PositiveWord target weight (target e) w t

noncomputable def wordWeight (target : E → V) (weight : V → E → ℝ≥0∞) :
    V → List E → ℝ≥0∞
  | _, [] => 1
  | v, e :: w => weight v e * wordWeight target weight (target e) w

def product (A : E → Matrix (Fin d) (Fin d) ℤ) (p : ℕ → E) :
    ℕ → Matrix (Fin d) (Fin d) ℤ
  | 0 => 1
  | n + 1 => A (p 0) * product A (fun k => p (k + 1)) n

def cone (A : E → Matrix (Fin d) (Fin d) ℤ) (p : ℕ → E) :
    Set (Fin d → ℝ) :=
  ⋂ n : ℕ, ((product A p n).map (Int.castRingHom ℝ)).mulVec '' {x | ∀ i, 0 ≤ x i}

/-- A generalized Perron–Frobenius vector is the sum-one generator of the
intersection of the nested images of the nonnegative cone. -/
def IsDirection (A : E → Matrix (Fin d) (Fin d) ℤ) (p : ℕ → E) (x : Fin d → ℝ) :
    Prop :=
  (∑ i, x i) = 1 ∧ cone A p = {y | ∃ t : ℝ, 0 ≤ t ∧ y = t • x}

def wordMatrix (A : E → Matrix (Fin d) (Fin d) ℤ) (w : List E) :
    Matrix (Fin d) (Fin d) ℤ :=
  (w.map A).prod

def rationalTranspose (B : Matrix (Fin d) (Fin d) ℤ) :
    (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) :=
  (B.transpose.map (Int.castRingHom ℚ)).mulVecLin

/-- A sufficient condition for rational independence is a positive-probability
return word whose transposed product has no nonzero proper rational invariant
subspace under any positive power. Its vertex must be reachable from every
state by a word with probability bounded below uniformly in the starting
state. This reachability condition holds in a finite irreducible Markov chain. -/
theorem main :
    ∀ (d : ℕ) (V E : Type) [MeasurableSpace E],
      ∀ (target : E → V) (weight : V → E → ℝ≥0∞) (ν : V → Measure (ℕ → E))
        (A : E → Matrix (Fin d) (Fin d) ℤ) (μ : (ℕ → E) → (Fin d → ℝ))
        (a : V) (w : List E),
        (∀ v, IsProbabilityMeasure (ν v)) →
        IsMarkovLaw target weight ν →
        (∀ e, (A e).det = 1 ∨ (A e).det = -1) →
        (∀ e i j, 0 ≤ A e i j) →
        (∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ v, ∃ u,
          PositiveWord target weight v u a ∧ δ ≤ wordWeight target weight v u) →
        PositiveWord target weight a w a →
        (∀ (W : Submodule ℚ (Fin d → ℚ)) (n : ℕ), W ≠ ⊥ → W ≠ ⊤ → 0 < n →
          W.map ((rationalTranspose (wordMatrix A w)) ^ n) ≠ W) →
        Measurable μ →
        (∀ v, ∀ᵐ p ∂ν v, IsDirection A p (μ p)) →
        ∀ v, ∀ᵐ p ∂ν v, LinearIndependent ℚ (μ p) := by
  sorry

end OMA.S_mo_308204
