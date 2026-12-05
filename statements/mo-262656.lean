import Mathlib

/-! # Does this Sobolev-space like construction have a name?
https://mathoverflow.net/questions/262656

The proposed identification, specialized to arbitrary nonempty open sets of the real line.
Functions are continuous representatives; the second coordinate of a limit in the mixed
norm is its distributional derivative. -/
namespace OMA.S_mo_262656
open Set MeasureTheory Filter Topology

/-- The bounded part of the classical generating class, where the proposed norm is finite. -/
def Generator (U : Set ℝ) (g : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 1 g U ∧ IntegrableOn g U ∧ IntegrableOn (deriv g) U ∧
  ∃ M : ℝ, ∀ x ∈ U, |g x| ≤ M

/-- Uniform approximation on the domain together with L¹ convergence of derivatives. -/
def InClosure (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ d : ℝ → ℝ, IntegrableOn d U ∧ ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ,
    Generator U g ∧ (∀ x ∈ U, |g x - f x| ≤ ε) ∧
    (∫ x in U, |deriv g x - d x|) ≤ ε

/-- Inhomogeneous Sobolev membership using the weak derivative. -/
def Sobolev (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  IntegrableOn f U ∧ ∃ d : ℝ → ℝ, IntegrableOn d U ∧
    ∀ φ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      (∫ x in U, f x * deriv φ x) = -(∫ x in U, d x * φ x)

/-- Compact superlevel sets characterize vanishing at infinity for continuous functions. -/
def InCzero (U : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ContinuousOn f U ∧ ∀ ε : ℝ, 0 < ε → IsCompact {x : ℝ | x ∈ U ∧ ε ≤ |f x|}

theorem main : ∀ U : Set ℝ, IsOpen U → U.Nonempty → ∀ f : ℝ → ℝ,
    InClosure U f ↔ InCzero U f ∧ Sobolev U f := by sorry
end OMA.S_mo_262656
