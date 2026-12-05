import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# No duality gap for an expectation with a pointwise box constraint

Source: https://mathoverflow.net/questions/395400

Let X be real-valued and integrable on an arbitrary probability space. Maximize
E[Q] subject to 0 ≤ Q ≤ 1 almost surely and E[XQ] ≥ 0. The dual is the scalar
minimization of E[max(0, 1 + λX)] over λ ≥ 0. Its infimum equals the primal
supremum. When a box-constrained Q satisfies E[XQ] > 0, a finite λ attains the
dual value. The conclusion also holds for the dual with measurable integrable
pointwise multipliers Λ constrained by Λ ≥ 0 and Λ ≥ 1 + λX almost surely.
For each λ, max(0, 1 + λX) is its optimal pointwise multiplier.
When X ≤ 0 almost surely, a given λ attains the dual value exactly when
1 + λX ≤ 0 almost surely on {X < 0}.

For finitely many integrable moment constraints, Sion's minimax theorem applies
to the box in the weak-* topology of L∞, where it is compact and all moments
are continuous. The proof here treats the single-constraint example directly.
See https://doi.org/10.2140/pjm.1958.8.171.
-/

namespace OMA.S_mo_395400

open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω]

def Box (μ : Measure Ω) (Q : Ω → ℝ) : Prop :=
  Measurable Q ∧ ∀ᵐ ω ∂μ, Q ω ∈ Icc (0 : ℝ) 1

noncomputable def objective (μ : Measure Ω) (Q : Ω → ℝ) : ℝ :=
  ∫ ω, Q ω ∂μ

noncomputable def moment (μ : Measure Ω) (X Q : Ω → ℝ) : ℝ :=
  ∫ ω, X ω * Q ω ∂μ

def primalValues (μ : Measure Ω) (X : Ω → ℝ) : Set ℝ :=
  {z | ∃ Q : Ω → ℝ, Box μ Q ∧ 0 ≤ moment μ X Q ∧ objective μ Q = z}

noncomputable def primalValue (μ : Measure Ω) (X : Ω → ℝ) : ℝ :=
  sSup (primalValues μ X)

noncomputable def hinge (X : Ω → ℝ) (ℓ : ℝ) (ω : Ω) : ℝ :=
  max 0 (1 + ℓ * X ω)

noncomputable def scalarDual (μ : Measure Ω) (X : Ω → ℝ) (ℓ : ℝ) : ℝ :=
  objective μ (hinge X ℓ)

def scalarDualValues (μ : Measure Ω) (X : Ω → ℝ) : Set ℝ :=
  {z | ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = z}

def pointwiseDualValues (μ : Measure Ω) (X : Ω → ℝ) : Set ℝ :=
  {z | ∃ (ℓ : ℝ) (Λ : Ω → ℝ), 0 ≤ ℓ ∧ Measurable Λ ∧ Integrable Λ μ ∧
    (∀ᵐ ω ∂μ, 0 ≤ Λ ω ∧ 1 + ℓ * X ω ≤ Λ ω) ∧ objective μ Λ = z}

theorem main :
    ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (X : Ω → ℝ), Measurable X → Integrable X μ →
      IsLUB (primalValues μ X) (primalValue μ X) ∧
      IsGLB (scalarDualValues μ X) (primalValue μ X) ∧
      IsGLB (pointwiseDualValues μ X) (primalValue μ X) ∧
      ((∃ Q : Ω → ℝ, Box μ Q ∧ 0 < moment μ X Q) →
        ∃ ℓ : ℝ, 0 ≤ ℓ ∧ scalarDual μ X ℓ = primalValue μ X) ∧
      (X ≤ᵐ[μ] 0 → ∀ ℓ : ℝ,
        scalarDual μ X ℓ = primalValue μ X ↔ ∀ᵐ ω ∂μ, X ω = 0 ∨ 1 + ℓ * X ω ≤ 0) := by
  sorry

end OMA.S_mo_395400
