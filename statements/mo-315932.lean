import Mathlib

/-!
# A smooth pullback can annihilate a regular contact form

Source: https://mathoverflow.net/questions/315932

Equal ranks of the Pfaffian forms do not guarantee that a smooth map over
the common base has a nondegenerate pullback. The first-jet example uses
the contact form du − p dx and the regular Lagrangian (p²/2) dx on both
sides. If pullback is separately assumed to take one Pfaffian subspace
onto the other, equality of their finite ranks gives an isomorphism on
those subspaces.
-/

namespace OMA.S_mo_315932

abbrev Jet := ℝ × ℝ × ℝ

def dx : Jet →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)

def du : Jet →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def dp : Jet →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))

def contact (x : Jet) : Jet →L[ℝ] ℝ := du - x.2.2 • dx

noncomputable def exterior (x v w : Jet) : ℝ :=
  fderiv ℝ (fun y => contact y w) x v - fderiv ℝ (fun y => contact y v) x w

noncomputable def contactVolume (x v w z : Jet) : ℝ :=
  contact x v * exterior x w z - contact x w * exterior x v z +
    contact x z * exterior x v w

noncomputable def lagrangian (p : ℝ) : ℝ := p ^ 2 / 2

def collapse : Jet →L[ℝ] Jet := dx.prod 0

theorem main :
    (ContDiff ℝ ⊤ (collapse : Jet → Jet) ∧
      (∀ x, dx (collapse x) = dx x) ∧
      (∀ x, ∃ v w z, contactVolume x v w z ≠ 0) ∧
      (∀ p, deriv (deriv lagrangian) p = 1) ∧
      (∀ x, (contact (collapse x)).comp (fderiv ℝ (collapse : Jet → Jet) x) = 0)) ∧
    (∀ {U W : Type*} [AddCommGroup U] [AddCommGroup W]
      [Module ℝ U] [Module ℝ W] (T : U →ₗ[ℝ] W)
      (F : Submodule ℝ (Module.Dual ℝ W)) (G : Submodule ℝ (Module.Dual ℝ U))
      [FiniteDimensional ℝ F] [FiniteDimensional ℝ G],
      F.map T.dualMap = G → Module.finrank ℝ F = Module.finrank ℝ G →
      ∃ e : F ≃ₗ[ℝ] G, ∀ w : F, (e w : Module.Dual ℝ U) = T.dualMap w) := by
  sorry

end OMA.S_mo_315932
