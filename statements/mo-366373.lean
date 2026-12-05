import Mathlib

/-!
# Solving a sum of inverses for B: the case of a single term

The question asks how to solve sum_{i=1}^n (A_i + B)^(-1) = K for the matrix B, given square matrices
A_i and K, all of full rank. We formalize only the case n = 1 (a single summand), over the reals and
for every matrix size: if A + B and K are invertible, then (A + B)^(-1) = K holds exactly when
B = K^(-1) - A, so the unique solution is B = K^(-1) - A.

Source: https://mathoverflow.net/questions/366373
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_366373

theorem main : ∀ (m : ℕ) (A B K : Matrix (Fin m) (Fin m) ℝ),
    IsUnit (A + B).det → IsUnit K.det →
    ((A + B)⁻¹ = K ↔ B = K⁻¹ - A) := by
  sorry

end OMA.S_mo_366373
