import Mathlib

namespace OMA.S_mo_125277

open Polynomial

noncomputable def pencil {n : ℕ} (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ)
    (t : ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  fun i j => ((Matrix.diagonal d i j : ℝ) : ℂ) + (t : ℂ) * (Complex.I * (B i j : ℂ))

theorem main : ∀ (n : ℕ) (d : Fin n → ℝ) (B : Matrix (Fin n) (Fin n) ℝ),
    B.IsSymm → ∃ (q : Polynomial ℂ) (p : Matrix (Fin n) (Fin n) (Polynomial ℂ)),
      ∀ t : ℝ, q.eval (t : ℂ) = (pencil d B t).det ∧
        (q.eval (t : ℂ) ≠ 0 → ∀ i j, (pencil d B t)⁻¹ i j =
          (p i j).eval (t : ℂ) / q.eval (t : ℂ)) := by sorry

end OMA.S_mo_125277
