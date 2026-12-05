import Mathlib

/-!
# One-letter Pauli words

Source: https://mathoverflow.net/questions/351608

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The three nonidentity Pauli matrices are pairwise noncommuting. This is the
one-letter case behind the unique partition into three singleton abelian
pieces; the general partition-counting question is not treated here.
-/
namespace OMA.S_mo_351608

def X : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def Y : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def Z : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem main : X * Y ≠ Y * X ∧ X * Z ≠ Z * X ∧ Y * Z ≠ Z * Y := by
  sorry
end OMA.S_mo_351608