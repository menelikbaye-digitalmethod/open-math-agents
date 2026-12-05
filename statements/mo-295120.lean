import Mathlib

/-! # Proving that system is Hamiltonian
Source: https://mathoverflow.net/questions/295120 -/
namespace OMA.S_mo_295120

abbrev Vec := Fin 3 → ℝ

/-- Kinetic plus gravitational energy density, in momentum variables. -/
noncomputable def energy (m : Vec) (r g z : ℝ) : ℝ := (∑ i, m i ^ 2) / (2*r) + r*g*z

/-- Coadjoint equation of the incompressible semidirect-product Lie–Poisson
operator, including the pressure multiplier. Rows are derivative directions. -/
noncomputable def momentumRhs (v m : Vec) (r : ℝ) (D : Fin 3 → Vec)
    (Dm : Fin 3 → Vec) (db dp : Vec) (i : Fin 3) : ℝ :=
  -(∑ j, (v j * Dm j i + m j * D i j)) - r * db i - dp i

theorem main :
    (∀ (m dm : Vec) (r dr g z : ℝ), 0 < r →
      HasDerivAt (fun s : ℝ => energy (fun i => m i + s * dm i) (r+s*dr) g z)
        ((∑ i, (m i / r) * dm i) + (g*z - (∑ i, (m i / r)^2)/2)*dr) 0) ∧
    (∀ (v vt dρ dp dz : Vec) (D : Fin 3 → Vec) (ρ ρt g : ℝ), 0 < ρ →
      (((∑ i, D i i) = 0 ∧ ρt = -(∑ j, v j * dρ j) ∧
        ∀ i, ρ * vt i + ρt * v i =
          momentumRhs v (fun j => ρ*v j) ρ D
            (fun j k => dρ j * v k + ρ * D j k)
            (fun k => g*dz k - ∑ j, v j * D k j) dp i) ↔
      ((∑ i, D i i) = 0 ∧ ρt = -(∑ j, v j * dρ j) ∧
        ∀ i, vt i = -dp i / ρ - ((∑ j, v j * D i j) + g*dz i) +
          ∑ j, v j * (D i j - D j i)))) := by sorry
end OMA.S_mo_295120
