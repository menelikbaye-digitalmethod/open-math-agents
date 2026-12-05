import Mathlib

/-! # How to define (and compute) the Cartan-Killing form of the group of volume-preserving diffeomorphisms?
https://mathoverflow.net/questions/309443
-/
namespace OMA.S_mo_309443

/-- The vertical shears `f(x) ∂/∂y` of the flat `2π`-periodic two-torus,
represented by their smooth periodic scalar coefficients. -/
def shears : Submodule ℝ (ℝ → ℝ) where
  carrier := {f | ContDiff ℝ ⊤ f ∧ Function.Periodic f (2 * Real.pi)}
  zero_mem' := ⟨contDiff_const, fun _ => rfl⟩
  add_mem' := by
    rintro f g ⟨hf, pf⟩ ⟨hg, pg⟩
    exact ⟨hf.add hg, fun x => congrArg₂ (· + ·) (pf x) (pg x)⟩
  smul_mem' := by
    rintro c f ⟨hf, pf⟩
    exact ⟨contDiff_const.mul hf, fun x => congrArg (c * ·) (pf x)⟩

/-- For the divergence-free translation `X = ∂/∂x`, the coefficient of
`[X,[X,f(x) ∂/∂y]]` is `f''`. This adjoint square has no bounded extension
in any faithful normed linear realization of the shears, in particular in
the usual `L²` completion. Thus the ordinary operator-trace prescription
for the Killing form fails already on the flat two-torus. -/
theorem main :
    ∀ (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
      (ι : shears →ₗ[ℝ] H), Function.Injective ι →
      ¬ ∃ A : H →L[ℝ] H, ∀ f g : shears,
        (g : ℝ → ℝ) = deriv (deriv (f : ℝ → ℝ)) → A (ι f) = ι g := by sorry
end OMA.S_mo_309443
