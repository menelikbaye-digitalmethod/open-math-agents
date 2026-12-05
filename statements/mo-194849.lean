import Mathlib

namespace OMA.S_mo_194849

def dualMap {V : Type*} [AddCommGroup V] [Module ℝ V]
    (f : V →ₗ[ℝ] V) : Module.Dual ℝ V →ₗ[ℝ] Module.Dual ℝ V where
  toFun φ := φ.comp f
  map_add' φ ψ := by
    ext v
    simp [LinearMap.comp_apply, LinearMap.add_apply]
  map_smul' a φ := by
    ext v
    simp [LinearMap.comp_apply, LinearMap.smul_apply]

noncomputable def invariants {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    (ρ : G → V →ₗ[ℝ] V) : Submodule ℝ V :=
  ⨅ g : G, LinearMap.ker (ρ g - LinearMap.id)

noncomputable def dualInvariants {G V : Type*} [Group G] [AddCommGroup V] [Module ℝ V]
    (ρ : G → V →ₗ[ℝ] V) : Submodule ℝ (Module.Dual ℝ V) :=
  ⨅ g : G, LinearMap.ker (dualMap (ρ g⁻¹) - LinearMap.id)

abbrev V : Type := Fin 3 → ℝ

def rhoFun (g : Multiplicative (ℝ × ℝ)) (v : V) : V :=
  ![v 0 + (Multiplicative.toAdd g).1 * v 1 + (Multiplicative.toAdd g).2 * v 2, v 1, v 2]

def rho (g : Multiplicative (ℝ × ℝ)) : V →ₗ[ℝ] V where
  toFun := rhoFun g
  map_add' v w := by
    ext i
    fin_cases i <;> simp [rhoFun] <;> ring
  map_smul' a v := by
    ext i
    fin_cases i <;> simp [rhoFun] <;> ring

theorem main :
    (∀ g h : Multiplicative (ℝ × ℝ), rho (g * h) = (rho g).comp (rho h)) ∧
    (rho 1 = LinearMap.id) ∧
    Module.finrank ℝ ↥(invariants rho) ≠
      Module.finrank ℝ ↥(dualInvariants rho) := by
  sorry

end OMA.S_mo_194849
