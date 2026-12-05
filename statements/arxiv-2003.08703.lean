import Mathlib

/-!
# The determinant and block reduction of the icosian Gram matrix

Neil Dummigan and Dan Fretwell, *Automorphic forms for some even unimodular
lattices*, the Gram-matrix calculation in the proof of Lemma 6.2.
https://arxiv.org/abs/2003.08703

The displayed Gram matrix in the icosian basis has determinant one and
is congruent to the first displayed block-diagonal matrix. The change of
basis is valid over the localization at two, where five is a unit.
The calculation uses the golden-ratio relation τ² = τ + 1, which gives
τ⁻¹ = τ − 1.
-/

namespace OMA.S_arxiv_2003_08703

def gram {R : Type*} [CommRing R] (τ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![2, 0, τ, 1 - τ;
     0, 2, τ - 1, τ;
     τ, τ - 1, 2, 0;
     1 - τ, τ, 0, 2]

def blocks {R : Type*} [CommRing R] (τ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![2, τ, 0, 0;
     τ, 2, 0, 0;
     0, 0, 4 + 2 * τ, -1 - 3 * τ;
     0, 0, -1 - 3 * τ, 4 + 2 * τ]

theorem main : ∀ {R : Type*} [CommRing R] (τ : R), τ ^ 2 = τ + 1 →
    IsUnit (5 : R) → (gram τ).det = 1 ∧
      ∃ P : Matrix (Fin 4) (Fin 4) R, IsUnit P.det ∧
        P.transpose * gram τ * P = blocks τ := by
  sorry

end OMA.S_arxiv_2003_08703
