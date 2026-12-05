import Mathlib

/-!
# Updating the inverse of a real symmetric matrix pencil

Source: https://mathoverflow.net/questions/145622
Credit: @marcusbuffett

Precompute a denominator polynomial and a matrix of numerator polynomials from
the pencil XA+B. At every subsequent positive shift, scalar evaluations detect
singularity and give every inverse entry. The block labels describe the
prescribed diagonal blocks of B.
-/

namespace OMA.S_mo_145622

open Matrix Polynomial

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ) (block : Fin n → Fin n),
    A.IsSymm → B.IsSymm → IsUnit A → IsUnit B →
    (∀ i j, block i ≠ block j → B i j = 0) →
    let P : Matrix (Fin n) (Fin n) ℝ[X] := fun i j => X * C (A i j) + C (B i j)
    ∀ s : ℝ, 0 < s →
      (IsUnit (s • A + B) ↔ P.det.eval s ≠ 0) ∧
      (P.det.eval s ≠ 0 → ∀ i j,
        ((s • A + B)⁻¹) i j = (P.adjugate i j).eval s / P.det.eval s) := by sorry

end OMA.S_mo_145622
