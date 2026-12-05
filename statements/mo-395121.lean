import Mathlib

/-!
# Derivative of an inverse Gram square root sandwich

Source: https://mathoverflow.net/questions/395121
Credit: @Aryan-Poonacha

Daniel Li asks for the partial derivative of (AᵀA)⁻¹ᐟ² D (AᵀA)⁻¹ᐟ²
with respect to Aᵢⱼ. I use real matrices with invertible Gram matrix and
the principal square root. The alternative scalar contraction and request
for a reference are left out. There was no accepted answer on 2026-11-29.
Carlo Beenakker gave the square-root product rule and Kronecker-sum
formula in his answer of 2021-06-12. Only the Lean formalization is this
submission's own.
-/

namespace OMA.S_mo_395121
open Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator Kronecker

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def gram {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Mat n := Aᵀ * A

noncomputable def root {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : Mat n :=
  CFC.sqrt (gram A)⁻¹

noncomputable def kroneckerSum {n : ℕ} (S : Mat n) :=
  (1 : Mat n) ⊗ₖ S + Sᵀ ⊗ₖ (1 : Mat n)

/-- Invert the Kronecker sum using Mathlib's column vectorization. -/
noncomputable def solve {n : ℕ} (S G : Mat n) : Mat n :=
  fun i j => ((kroneckerSum S)⁻¹ *ᵥ G.vec) (j,i)

theorem main : ∀ {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (hA : (gram A).det ≠ 0)
    (d : Fin n → ℝ) (i : Fin m) (j : Fin n),
    let E := Matrix.single i j (1 : ℝ)
    let B := (gram A)⁻¹
    let S := root A
    let G := -(B * (Eᵀ * A + Aᵀ * E) * B)
    let H := solve S G
    let D := Matrix.diagonal d
    HasDerivAt (fun t : ℝ => root (A + t • E) * D * root (A + t • E))
      (H * D * S + S * D * H) 0 := by
  sorry

end OMA.S_mo_395121
