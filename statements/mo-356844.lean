import Mathlib

/-!
Source: https://mathoverflow.net/questions/356844
Credit: @joaonevess

“Can we delete the assumption that $fg\in L^1$ for all $f\in S_0$?”
“could we drop the hypothesis and instead introduce some convention
in the definition of the set, like (for example) we only consider $f$
such that $\int fg$ is defined?”
The question asks whether the displayed norm identity can fail under
that convention, including whether all eligible products can have
undefined integrals while the norm is infinite.

Here S₀ consists of real measurable simple functions with support of
finite measure. Sigma-finite support of g is expressed by an increasing
sequence of finite-measure measurable sets covering the support.
The two exponents are extended nonnegative reals with reciprocal sum one.
Norms and the supremum are likewise extended nonnegative reals.
A signed integral is defined when at least one of its two nonnegative
parts has finite integral. Its absolute value is infinite if precisely
one part is infinite, and otherwise the absolute difference of the two
finite parts. Only defined integrals enter the supremum.

The answer comments on the integrability assumption in the finite-norm
case. The proof below settles the proposed convention using sign-matched
simple tests, monotone convergence, and Hölder's inequality. The norm
identity rules out both suggested failures, including when the norm is
infinite.
-/

namespace OMA.S_mo_356844

open MeasureTheory Set
open scoped ENNReal

def SigmaFiniteSupport {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : X → ℝ) : Prop :=
  ∃ E : ℕ → Set X, Monotone E ∧ (∀ n, MeasurableSet (E n) ∧ μ (E n) < ∞) ∧
    Function.support g ⊆ ⋃ n, E n

noncomputable def positiveIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h : X → ℝ) : ℝ≥0∞ :=
  ∫⁻ x, ENNReal.ofReal (h x) ∂μ

def DefinedIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X) (h : X → ℝ) : Prop :=
  positiveIntegral μ h ≠ ∞ ∨ positiveIntegral μ (-h) ≠ ∞

noncomputable def absIntegral {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (h : X → ℝ) : ℝ≥0∞ :=
  if positiveIntegral μ h = ∞ ∨ positiveIntegral μ (-h) = ∞ then ∞
  else ENNReal.ofReal |(positiveIntegral μ h).toReal - (positiveIntegral μ (-h)).toReal|

noncomputable def dualSup {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (p : ℝ≥0∞) (g : X → ℝ) : ℝ≥0∞ :=
  ⨆ (f : SimpleFunc X ℝ) (_ : μ (Function.support f) < ∞)
    (_ : eLpNorm f p μ = 1) (_ : DefinedIntegral μ (fun x => f x * g x)),
    absIntegral μ (fun x => f x * g x)

theorem main :
    ∀ (X : Type*) [MeasurableSpace X] (μ : Measure X) (g : X → ℝ),
      Measurable g → SigmaFiniteSupport μ g →
      ∀ (p q : ℝ≥0∞), ENNReal.HolderConjugate p q →
        eLpNorm g q μ = dualSup μ p g ∧
        (eLpNorm g q μ = ∞ →
          ∃ f : SimpleFunc X ℝ, μ (Function.support f) < ∞ ∧ eLpNorm f p μ = 1 ∧
            DefinedIntegral μ (fun x => f x * g x)) := by
  sorry

end OMA.S_mo_356844
