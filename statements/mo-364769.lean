import Mathlib

/-!
# Finding a non-negative similar matrix

Source: https://mathoverflow.net/questions/364769

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

For the explicit matrices B and P in the question, the displayed candidate
for P⁻¹ is correct, but their stated product P⁻¹ B P is not: its actual
value is the matrix shown below. This checks the example, not the general
similarity question.
-/
namespace OMA.S_mo_364769

theorem main :
    let B : Matrix (Fin 2) (Fin 2) ℤ := !![0,-1;1,2]
    let P : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;1,1]
    let Q : Matrix (Fin 2) (Fin 2) ℤ := !![1,0;-1,1]
    P*Q = 1 ∧ Q*P = 1 ∧ Q*B*P = !![-1,-1;4,3] ∧
      Q*B*P ≠ !![1,0;1,1] := by
  sorry
end OMA.S_mo_364769