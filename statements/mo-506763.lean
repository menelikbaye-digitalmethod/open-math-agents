import Mathlib
/-! # Conditions for continuity of Dirichlet eigenfunctions divided by a boundary-vanishing function
https://mathoverflow.net/questions/506763

A sufficient rate condition and its simultaneous realizability. The argument works for any finite family of continuous Dirichlet data, without using their eigenvalue equations. -/
namespace OMA.S_mo_506763
open Set Filter Topology

def Admissible {X : Type*} [TopologicalSpace X] {J : ℕ} (Ω : Set X) (η : Fin J → X → ℝ) (φ : X → ℝ) : Prop :=
  ContinuousOn φ (closure Ω) ∧ (∀ x ∈ Ω, 0 < φ x) ∧ (∀ x ∈ frontier Ω, φ x = 0) ∧
  ∀ j x, x ∈ Ω → |η j x| ≤ φ x ^ 2

theorem main : ∀ {X : Type*} [MetricSpace X] {Ω : Set X}, IsOpen Ω → Ωᶜ.Nonempty →
    ∀ {J : ℕ} (η : Fin J → X → ℝ), (∀ j, ContinuousOn (η j) (closure Ω)) →
    (∀ j x, x ∈ frontier Ω → η j x = 0) →
    (∃ φ, Admissible Ω η φ) ∧ ∀ φ, Admissible Ω η φ → ∀ j, ∃ f : X → ℝ,
      ContinuousOn f (closure Ω) ∧ (∀ x ∈ Ω, f x = η j x / φ x) ∧
      ∀ x ∈ frontier Ω, f x = 0 ∧ Tendsto (fun y => η j y / φ y) (𝓝[Ω] x) (𝓝 (f x)) := by sorry
end OMA.S_mo_506763
