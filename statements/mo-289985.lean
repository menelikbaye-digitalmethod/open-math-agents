import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# A vanishing integral inner product of rational matrix functions

Source: https://mathoverflow.net/questions/289985
Question by Ludwig (2018, CC BY-SA 3.0).

A rational matrix function is represented here by its restriction to the
unit circle z = exp(i θ). Each entry has numerator and denominator
polynomials, with denominator nonzero on the entire circle. This is exactly
the relevant rational-function restriction; no off-circle values are used.
In particular the restrictions are continuous and all integrands below are
integrable on the compact interval. Moving the finite trace inside the
integral gives the source's normalized scalar pairing.

This is the main general implication. The later, separate question where
P(z) is a scalar function times a fixed positive matrix is not asserted.
-/

namespace OMA.S_mo_289985

open scoped ComplexOrder

noncomputable def circlePoint (θ : ℝ) : ℂ := Complex.exp ((θ : ℂ) * Complex.I)

def RationalOnCircle {n m : ℕ} (F : ℝ → Matrix (Fin n) (Fin m) ℂ) : Prop :=
  ∀ i j, ∃ p q : Polynomial ℂ,
    (∀ θ : ℝ, q.eval (circlePoint θ) ≠ 0) ∧
    ∀ θ : ℝ, F θ i j = p.eval (circlePoint θ) / q.eval (circlePoint θ)

noncomputable def delta {n m : ℕ} (P : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (A B : Matrix (Fin m) (Fin n) ℂ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  A.conjTranspose * P θ * B + B.conjTranspose * P θ * A

noncomputable def pairing {n m : ℕ}
    (G : ℝ → Matrix (Fin n) (Fin m) ℂ) (P : ℝ → Matrix (Fin m) (Fin m) ℂ)
    (A B : Matrix (Fin m) (Fin n) ℂ) (X : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
    ∫ θ in (-Real.pi)..Real.pi,
      Matrix.trace ((G θ).conjTranspose * X * G θ * (G θ).conjTranspose *
        delta P A B θ * G θ)

theorem main :
    ∀ (n m : ℕ), 0 < n → 0 < m →
      ∀ (G : ℝ → Matrix (Fin n) (Fin m) ℂ)
        (P : ℝ → Matrix (Fin m) (Fin m) ℂ)
        (A B : Matrix (Fin m) (Fin n) ℂ),
        RationalOnCircle G → RationalOnCircle P →
        (∀ θ, Function.Injective (G θ).mulVec) →
        (∀ θ, (P θ).PosDef) →
        (∀ X : Matrix (Fin n) (Fin n) ℂ, X.IsHermitian → pairing G P A B X = 0) →
          ∀ θ, (G θ).conjTranspose * delta P A B θ * G θ = 0 := by
  sorry

end OMA.S_mo_289985
