import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.MetricSpace.HausdorffDistance

open scoped ContDiff

namespace OMA.S_arxiv_2512_23204

abbrev Domain (n : ℕ) := Fin n → ℝ
abbrev Values := Fin 2 → ℝ

/-- The Hessian of the scalar linear combination of the graph coordinates. -/
noncomputable def hessian {n : ℕ} (f : Domain n → Values) (x : Domain n)
    (θ : Values) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of (fun i j =>
    ∑ ℓ : Fin 2, θ ℓ * iteratedFDeriv ℝ 2 (fun y => f y ℓ) x
      ![Pi.single i (1 : ℝ), Pi.single j (1 : ℝ)])

def graph {n : ℕ} (X : Set (Domain n)) (f : Domain n → Values) :
    Set (Domain n × Values) :=
  {z | z.1 ∈ X ∧ z.2 = f z.1}

/-- Count numerator and denominator pairs with the source sup-norm distance. -/
noncomputable def rationalCount {n : ℕ} (M : Set (Domain n × Values))
    (Q : ℕ) (δ : ℝ) : ℕ :=
  Nat.card {a : ((Fin n → ℤ) × (Fin 2 → ℤ)) × ℕ //
    1 ≤ a.2 ∧ a.2 ≤ Q ∧
      Metric.infDist
        ((fun i => (a.1.1 i : ℝ) / (a.2 : ℝ)),
         (fun i => (a.1.2 i : ℝ) / (a.2 : ℝ))) M ≤ δ / (a.2 : ℝ)}

def AdmissibleExponent (n : ℕ) (e : ℝ) : Prop :=
  ∀ (U X : Set (Domain n)) (f : Domain n → Values),
    IsOpen U → IsOpen X → X.Nonempty → IsCompact (closure X) →
    closure X ⊆ U → ContDiffOn ℝ ∞ f U →
    (∀ x ∈ U, ∀ θ : Values, (∑ i : Fin 2, (θ i) ^ 2) = 1 →
      (hessian f x θ).det ≠ 0) →
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : ℕ) (δ : ℝ), 1 ≤ Q → 0 < δ → δ < 1 / 4 →
      (rationalCount (graph X f) Q δ : ℝ) ≤ C *
        (δ ^ 2 * (Q : ℝ) ^ (n + 1) + Real.rpow (Q : ℝ) ((n : ℝ) + 1 - e))

/-- Hickman, Srivastava and Wright, Conjecture 1.4, with Definition 1.2
expressed as the least upper bound of the admissible exponents. -/
theorem main :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → Even n →
      IsLUB {e : ℝ | AdmissibleExponent n e} (2 : ℝ) := by
  sorry

end OMA.S_arxiv_2512_23204
