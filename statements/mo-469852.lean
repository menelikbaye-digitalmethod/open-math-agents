import Mathlib

/-! # Theorem of highest weight of semisimple Lie algebras: what fails for a reductive Lie algebra
Source: https://mathoverflow.stackexchange.com/questions/469852

A normalized central coordinate `p` is invisible to brackets, while it supports
arbitrary scalar weights. Roots and coroot brackets therefore cannot detect the
central part of a highest weight. The statement below isolates these two facts:
a central element forces every Lie weight on a common eigenvector to vanish there,
and every scalar occurs there on a one-dimensional irreducible module whose
weight vanishes on all brackets.
-/
namespace OMA.S_mo_469852

theorem main :
    letI : LieRing (Module.End ℂ ℂ) := LieRing.ofAssociativeRing
    letI : LieAlgebra ℂ (Module.End ℂ ℂ) := LieAlgebra.ofAssociativeAlgebra
    ∀ (L : Type*) [LieRing L] [LieAlgebra ℂ L]
      (H : LieSubalgebra ℂ L) (c : H), (∀ x : L, ⁅(c : L), x⁆ = 0) →
      ∀ (p : L →ₗ[ℂ] ℂ), (∀ x y : L, p ⁅x,y⁆ = 0) → p c = 1 →
      (∀ α : H →ₗ[ℂ] ℂ, (∃ v : L, v ≠ 0 ∧ ∀ h : H, ⁅(h : L),v⁆ = α h • v) → α c = 0) ∧
      (∀ (a : ℂ), ∃ (ρ : L →ₗ⁅ℂ⁆ Module.End ℂ ℂ) (lam : H →ₗ[ℂ] ℂ),
        lam c = a ∧ (∀ h : H, (∃ x y : L, (h : L) = ⁅x,y⁆) → lam h = 0) ∧
        (∀ h : H, ∀ v, ρ h v = lam h * v) ∧
        (∀ W : Submodule ℂ ℂ, (∀ x v, v ∈ W → ρ x v ∈ W) → W = ⊥ ∨ W = ⊤)) := by sorry

end OMA.S_mo_469852
