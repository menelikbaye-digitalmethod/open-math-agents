import Mathlib

/-!
# Viscosity solutions to an eikonal equation with zero boundary values

Source: https://mathoverflow.net/questions/118879
Credit: @dzako

The source's earlier post specifies strict increase in the second argument:
https://math.stackexchange.com/questions/278384/viscosity-solutions .
The domain is nonempty, open, bounded, and connected in finite-dimensional
Euclidean space. A solution is continuous up to the boundary. The standard
first-order viscosity tests use a C¹ function touching from above or below.
The norm of its differential is the Euclidean gradient norm. Ambient functions
represent solutions on the closure, so uniqueness means equality there.
-/

namespace OMA.S_mo_118879

open Set

def IsDirichletSolution {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Ω : Set E) (f : E → ℝ → ℝ) (u : E → ℝ) : Prop :=
  ContinuousOn u (closure Ω) ∧ (∀ x ∈ frontier Ω, u x = 0) ∧
    ∀ x ∈ Ω, ∀ φ : E → ℝ, ContDiffAt ℝ 1 φ x →
      (IsLocalMax (fun y => u y - φ y) x → ‖fderiv ℝ φ x‖ ≤ f x (u x)) ∧
      (IsLocalMin (fun y => u y - φ y) x → f x (u x) ≤ ‖fderiv ℝ φ x‖)

theorem main :
    ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      [FiniteDimensional ℝ E] [Nontrivial E] (Ω : Set E),
      IsOpen Ω → Bornology.IsBounded Ω → IsConnected Ω →
      ∀ f : E → ℝ → ℝ, (∀ x ∈ Ω, ∀ s, 0 ≤ f x s) →
      (∀ x ∈ Ω, StrictMono (f x)) →
      ∃ u, IsDirichletSolution Ω f u ∧
        ∀ v, IsDirichletSolution Ω f v → EqOn u v (closure Ω) := by
  sorry

end OMA.S_mo_118879
