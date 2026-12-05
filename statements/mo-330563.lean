import Mathlib

/-!
# Milnor numbers of the real and imaginary parts of a holomorphic germ

Source: https://mathoverflow.net/questions/330563
Credit: @saphitv

The Milnor number is the dimension of the local analytic algebra modulo its
Jacobian ideal. We use the usual finite Milnor number, and include finiteness
of both real algebras in the conclusion. The same space of n complex
coordinates supplies the 2n real coordinates after restriction of scalars.
-/

namespace OMA.S_mo_330563

open Filter
open scoped Topology

variable (𝕜 E : Type*) [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Scalars act on germs by constant functions. -/
noncomputable instance germAlgebra : Algebra 𝕜 (Germ (𝓝 (0 : E)) 𝕜) :=
  ((Germ.coeRingHom (𝓝 (0 : E))).comp (Pi.constRingHom E 𝕜)).toAlgebra

/-- The ring of germs analytic at the origin. -/
def localAnalytic : Subalgebra 𝕜 (Germ (𝓝 (0 : E)) 𝕜) where
  carrier := {g | ∃ u : E → 𝕜, AnalyticAt 𝕜 u 0 ∧ Germ.ofFun u = g}
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u * v, hu.mul hv, rfl⟩
  add_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u + v, hu.add hv, rfl⟩
  algebraMap_mem' c := ⟨fun _ => c, analyticAt_const, rfl⟩
  one_mem' := ⟨fun _ => 1, analyticAt_const, rfl⟩
  zero_mem' := ⟨fun _ => 0, analyticAt_const, rfl⟩

/-- All constant directional derivatives generate the same ideal as the coordinate partials. -/
noncomputable def jacobian (f : E → 𝕜) : Ideal (localAnalytic 𝕜 E) :=
  Ideal.span {g | ∃ v : E, g.val = Germ.ofFun (fun x => fderiv 𝕜 f x v)}

abbrev milnorAlgebra (f : E → 𝕜) := (localAnalytic 𝕜 E) ⧸ jacobian 𝕜 E f

theorem main : ∀ (n : ℕ) (f : (Fin n → ℂ) → ℂ), AnalyticAt ℂ f 0 →
    FiniteDimensional ℂ (milnorAlgebra ℂ _ f) →
    FiniteDimensional ℝ (milnorAlgebra ℝ _ (Complex.re ∘ f)) ∧
    FiniteDimensional ℝ (milnorAlgebra ℝ _ (Complex.im ∘ f)) ∧
    Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.re ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ _ f)) ^ 2 ∧
    Module.finrank ℝ (milnorAlgebra ℝ _ (Complex.im ∘ f)) =
      (Module.finrank ℂ (milnorAlgebra ℂ _ f)) ^ 2 := by
  sorry

end OMA.S_mo_330563
