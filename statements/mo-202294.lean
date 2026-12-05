import Mathlib
/-! # Regarding the upper half-plane model for the principal series representations of GL₂(ℝ)
Source: https://mathoverflow.net/questions/202294

We test the proposed realization for the trivial inducing character (unnormalized induction). A model of a complex representation must at least be complex-linearly isomorphic to its image. The target measure is hyperbolic area. Even allowing arbitrary boundary data at infinity and not imposing equivariance does not rescue the realization.
-/
namespace OMA.S_mo_202294
open MeasureTheory Filter
open scoped Topology
abbrev G := GL (Fin 2) ℝ
/-- Continuous induced functions for the trivial character: left invariant under the upper triangular subgroup. -/
def induced : Submodule ℂ C(G, ℂ) where
  carrier := {F | ∀ b : G, (b.val 1 0 = 0) → ∀ g, F (b*g) = F g}
  zero_mem' := by simp
  add_mem' := by intro f g hf hg b hb a; change f (b*a) + g (b*a) = f a + g a; rw [hf b hb, hg b hb]
  smul_mem' := by intro c f hf b hb a; change c • f (b*a) = c • f a; rw [hf b hb]
/-- Classical harmonic extension on the open half-plane, with a continuous boundary trace at finite points. Values of `u` below the real axis are ignored. -/
def dirichlet (f : ℝ → ℝ) (u : ℂ → ℝ) : Prop :=
  ContDiffOn ℝ 2 u {z | 0 < z.im} ∧
  (∀ z : ℂ, 0 < z.im → z.im^2 *
    (deriv (fun x : ℝ => deriv (fun t : ℝ => u (z + (t : ℂ))) x) 0 +
     deriv (fun y : ℝ => deriv (fun t : ℝ => u (z + (t : ℂ)*Complex.I)) y) 0) = 0) ∧
  ∀ x : ℝ, Tendsto u (𝓝[{z : ℂ | 0 < z.im}] (x : ℂ)) (𝓝 (f x))
/-- Counterexample to the general proposal: even for this inducing character there is no faithful complex subspace model filled by such real-valued solutions. -/
theorem main : ¬ ∃ T : induced →ₗ[ℂ] Lp ℂ 2 (volume : Measure UpperHalfPlane),
    Function.Injective T ∧ ∀ v, ∃ (f : ℝ → ℝ) (u : ℂ → ℝ), dirichlet f u ∧
      ∀ᵐ z : UpperHalfPlane, T v z = (u z : ℂ) := by sorry
end OMA.S_mo_202294
