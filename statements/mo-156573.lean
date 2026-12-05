import Mathlib

/-! # Symmetric product of global sections on a curve
https://mathoverflow.net/questions/156573

Counterexample to both proposed converses on the complete curve P¹ with D = d·∞.
In the affine trivialization, global sections are polynomials of degree at most d;
nonvanishing at infinity means that the coefficient of degree d is nonzero.
The first two projective coordinates have ratio X on the affine chart, giving a
rational inverse from the image to P¹. -/
namespace OMA.S_mo_156573
open Polynomial

noncomputable def products (s : Fin 4 → ℂ[X]) : Submodule ℂ ℂ[X] :=
  Submodule.span ℂ (Set.range fun p : Fin 4 × Fin 4 => s p.1 * s p.2)

theorem main : ∃ (d : ℕ) (s : Fin 4 → ℂ[X]), 0 < d ∧
    (∀ i, (s i).natDegree ≤ d) ∧ (∀ z : ℂ, ∃ i, (s i).eval z ≠ 0) ∧
    (∃ i, (s i).coeff d ≠ 0) ∧ LinearIndependent ℂ s ∧
    s 0 = 1 ∧ s 1 = X ∧
    2 * 4 < Module.finrank ℂ (products s) := by sorry
end OMA.S_mo_156573
