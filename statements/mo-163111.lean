import Mathlib

open Matrix

namespace OMA.S_mo_163111

-- Source https://mathoverflow.net/questions/163111.
-- From the smaller complement S, recover the complement of F using a solve
-- with d right-hand sides and the inverse of a d-by-d matrix.
theorem main : ∀ (a d f : ℕ)
    (A : Matrix (Fin a) (Fin a) ℝ) (B : Matrix (Fin a) (Fin d) ℝ)
    (C : Matrix (Fin a) (Fin f) ℝ) (D : Matrix (Fin d) (Fin d) ℝ)
    (E : Matrix (Fin d) (Fin f) ℝ) (F : Matrix (Fin f) (Fin f) ℝ),
    (fromBlocks (fromBlocks A B Bᵀ D) (fromRows C E) (fromRows C E)ᵀ F).PosDef →
    let Af := A - C * F⁻¹ * Cᵀ
    let Bf := B - C * F⁻¹ * Eᵀ
    let Df := D - E * F⁻¹ * Eᵀ
    ∀ S : Matrix (Fin a) (Fin a) ℝ, S = Af - Bf * Df⁻¹ * Bfᵀ →
      ∃! Z : Matrix (Fin f) (Fin d) ℝ,
        F * Z = Eᵀ ∧
          let Bz := B - C * Z
          let Dz := D - E * Z
          fromBlocks Af Bf Bfᵀ Df =
            fromBlocks (S + Bz * Dz⁻¹ * Bzᵀ) Bz Bzᵀ Dz := by sorry

end OMA.S_mo_163111
