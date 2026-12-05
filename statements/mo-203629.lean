import Mathlib

/-!
# Almost-everywhere convergence of Neumann eigenfunction gradient expansions

Source: https://mathoverflow.net/questions/203629

On a bounded domain, use a real Neumann eigenbasis listed by
nondecreasing eigenvalue. The Neumann condition is encoded in the
variational eigenfunction equation with arbitrary Sobolev test
functions. The sum is interpreted as the limit of ordinary initial
partial sums.
-/

-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

namespace OMA.S_mo_203629

open Filter MeasureTheory
open scoped ContDiff InnerProductSpace Topology

/-- Euclidean space with its standard coordinate basis. -/
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

/-- An `L²` function with an `L²` distributional gradient on the domain. -/
def HasWeakGradient {d : ℕ} (Ω : Set (Space d)) (u : Space d → ℝ)
    (g : Space d → Space d) : Prop :=
  MemLp u 2 (volume.restrict Ω) ∧ MemLp g 2 (volume.restrict Ω) ∧
  ∀ (φ : Space d → ℝ), ContDiff ℝ ∞ φ → tsupport φ ⊆ Ω → HasCompactSupport φ →
    ∀ i : Fin d, (∫ x in Ω, u x * (fderiv ℝ φ x) (EuclideanSpace.single i 1)) =
      -(∫ x in Ω, g x i * φ x)

/-- A full orthonormal Neumann eigenbasis and its weak gradients. -/
structure NeumannBasis {d : ℕ} (Ω : Set (Space d)) where
  eigenvalue : ℕ → ℝ
  value : ℕ → Space d → ℝ
  gradient : ℕ → Space d → Space d
  ordered : Monotone eigenvalue
  weakGradient : ∀ j, HasWeakGradient Ω (value j) (gradient j)
  orthonormal : Orthonormal ℝ (fun j => (weakGradient j).1.toLp (value j))
  total : Dense (Submodule.span ℝ (Set.range
    (fun j => (weakGradient j).1.toLp (value j))) : Set (Lp ℝ 2 (volume.restrict Ω)))
  equation : ∀ j (v : Space d → ℝ) (dv : Space d → Space d),
    HasWeakGradient Ω v dv →
    (∫ x in Ω, ⟪gradient j x, dv x⟫_ℝ) = eigenvalue j * ∫ x in Ω, value j x * v x

/-- The termwise gradient expansion converges to the weak gradient almost everywhere. -/
theorem main :
    ∀ (d : ℕ) (_hd : 0 < d) (Ω : Set (Space d)),
      IsOpen Ω → IsConnected Ω → Bornology.IsBounded Ω →
      ∀ (basis : NeumannBasis Ω) (u : Space d → ℝ) (g : Space d → Space d),
        HasWeakGradient Ω u g →
        ∀ᵐ x ∂volume.restrict Ω,
          Tendsto (fun N : ℕ => ∑ j ∈ Finset.range N,
            (∫ y in Ω, u y * basis.value j y) • basis.gradient j x) atTop (𝓝 (g x)) := by
  sorry

end OMA.S_mo_203629
