import Mathlib

/-!
# Closed geodesics avoiding finitely many points in a closed hyperbolic surface

Source: https://mathoverflow.net/questions/195094
-- Credit: @max-otc

Claim (Federico Vigolo): for a closed hyperbolic surface `Σ` and any finite collection of
points `x_1, ..., x_n ∈ Σ`, there exists a closed geodesic `γ` containing none of them.

Conventions: `Σ = ℍ / Γ`, where `Γ` is a subgroup of `SL(2, ℝ)` such that
* `Γ` acts freely on `ℍ` (only `±1` have fixed points), so `Σ` is a surface;
* `Γ` acts properly discontinuously (equivalently, `Γ` is discrete);
* `ℍ / Γ` is compact: some compact `K ⊆ ℍ` meets every `Γ`-orbit.

Points of `Σ` are given by lifts `x i : ℍ`. A closed geodesic of `Σ` is the projection of the
axis of some hyperbolic `g ∈ Γ` (`|tr g| > 2`). The axis of `g` is the set of points of `ℍ`
minimizing the hyperbolic displacement `dist z (g • z)`. The geodesic passes through the
projection of `x i` iff some `Γ`-translate `h • x i` lies on the axis.
-/

open scoped UpperHalfPlane

namespace OMA.S_mo_195094

/-- The axis of `g`: the points of `ℍ` minimizing the displacement `dist z (g • z)`. -/
def axis (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) : Set ℍ :=
  {z | ∀ w : ℍ, dist z (g • z) ≤ dist w (g • w)}

theorem main :
    ∀ Γ : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (∀ g ∈ Γ, ∀ z : ℍ, g • z = z →
        g = 1 ∨ (g : Matrix (Fin 2) (Fin 2) ℝ) = -1) →
      (∀ K : Set ℍ, IsCompact K →
        {g : Matrix.SpecialLinearGroup (Fin 2) ℝ |
          g ∈ Γ ∧ (((fun z : ℍ => g • z) '' K) ∩ K).Nonempty}.Finite) →
      (∃ K : Set ℍ, IsCompact K ∧ ∀ z : ℍ, ∃ g ∈ Γ, g • z ∈ K) →
      ∀ (n : ℕ) (x : Fin n → ℍ),
        ∃ g ∈ Γ, 2 < |Matrix.trace (g : Matrix (Fin 2) (Fin 2) ℝ)| ∧
          ∀ i : Fin n, ∀ h ∈ Γ, h • x i ∉ axis g := by
  sorry

end OMA.S_mo_195094
