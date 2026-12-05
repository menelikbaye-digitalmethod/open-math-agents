import Mathlib

/-!
# Characteristic polynomial under pointwise conjugation

Source: https://mathoverflow.net/questions/451754

Formalization: AI-generated with Codex (model GPT-6), submitted by @Genbox.

The pointwise conjugation used in the question preserves the characteristic
polynomial of a two-dimensional matrix over any field. This is the algebraic part of the
spectral-weight comparison; the construction of a Galois representation
and its purity are not established here.
-/
namespace OMA.S_mo_451754

theorem main : ∀ (K : Type*) [Field K]
    (C : (Matrix (Fin 2) (Fin 2) K)ˣ) (A : Matrix (Fin 2) (Fin 2) K),
    ((↑(C⁻¹) : Matrix (Fin 2) (Fin 2) K) * A * (↑C : Matrix (Fin 2) (Fin 2) K)).charpoly = A.charpoly := by
  sorry
end OMA.S_mo_451754