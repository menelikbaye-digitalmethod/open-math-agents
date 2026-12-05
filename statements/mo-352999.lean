import Mathlib

/-! # On functional equation `f ∘ exp = exp ∘ Df` on a Riemannian manifold or a Lie Group
Source: https://mathoverflow.net/questions/352999
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_352999

/-- Smooth self maps commuting with an exponential, given as a map on the tangent bundle. -/
def IsSolution {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (exponential : TangentBundle 𝓘(ℝ, E) M → M) (f : M → M) : Prop :=
  ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f ∧
    f ∘ exponential = exponential ∘ tangentMap 𝓘(ℝ, E) 𝓘(ℝ, E) f

abbrev Solutions {E M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M]
    (exponential : TangentBundle 𝓘(ℝ, E) M → M) :=
  {f : M → M // IsSolution exponential f}

abbrev ZeroModel := Fin 0 → ℝ
instance intCharts : ChartedSpace ZeroModel ℤ := ChartedSpace.ofDiscreteTopology

/-- The exponential of the zero-dimensional additive Lie group `ℤ`: every
fiber consists only of the zero vector, and its exponential is its base point.
This is also the Riemannian exponential of the zero-dimensional manifold. -/
def intExp : TangentBundle 𝓘(ℝ, ZeroModel) ℤ → ℤ := fun v => v.1

/-- The equation for the ordinary real line in its standard tangent coordinates. -/
abbrev RealSolutions := {f : ℝ → ℝ // ContDiff ℝ ⊤ f ∧
  ∀ x v : ℝ, f (x + v) = f x + deriv f x * v}

/-- No universal finite-dimensional manifold structure exists with the usual
function-space topology: even for a zero-dimensional Lie group (also a
Riemannian manifold), the full solution space is not locally compact in its
topology of pointwise convergence (which here also equals compact-open).
For any nontrivial base, the constants prevent a group under composition.
On the additive real line the natural parameter space is indeed a plane. -/
theorem main :
    (LieAddGroup 𝓘(ℝ, ZeroModel) ∞ ℤ ∧
      (∀ f : ℤ → ℤ, IsSolution intExp f) ∧
      (∀ n : ℕ, ¬ Nonempty (ChartedSpace (Fin n → ℝ) (Solutions intExp)))) ∧
    (∀ (E M : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [TopologicalSpace M] [ChartedSpace E M] [Nontrivial M]
      (exponential : TangentBundle 𝓘(ℝ, E) M → M),
      (∀ x : M, exponential ⟨x, 0⟩ = x) →
      ¬ (∀ f : Solutions exponential, ∃ g : Solutions exponential,
        g.val ∘ f.val = id ∧ f.val ∘ g.val = id)) ∧
    (∃ e : (ℝ × ℝ) ≃ₜ RealSolutions, ∀ p x, (e p).val x = p.1 * x + p.2) := by sorry

end OMA.S_mo_352999
