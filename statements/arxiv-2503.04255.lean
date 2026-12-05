import Mathlib

/-!
# Hadamard factorization of the star inner product

Hicham Tarif and Nadir Maaroufi, *A Constructive Approach for Building
Wavelet Bases in L²(ℝᵈ, ℝᵐ) with Optimal Properties*, Proposition 3.2.
https://arxiv.org/abs/2503.04255

A two-component L² function is specified by its two scalar L² coordinates.
For two separable vector-valued functions on ℝ², the matrix of integrated
coordinate products is the Hadamard product of the corresponding matrices
for the factors on ℝ.
-/

open MeasureTheory

namespace OMA.S_arxiv_2503_04255

noncomputable def starPair {X : Type*} [MeasureSpace X]
    (f g : Fin 2 → X → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => ∫ x, f i x * g j x

def separable (f g : Fin 2 → ℝ → ℝ) (i : Fin 2) (z : ℝ × ℝ) : ℝ :=
  f i z.1 * g i z.2

theorem main : ∀ (f g r u : Fin 2 → Lp ℝ 2 (volume : Measure ℝ)),
    starPair (separable (fun i => f i) (fun i => g i))
        (separable (fun i => r i) (fun i => u i)) =
      (starPair (fun i => f i) (fun i => r i)).hadamard
        (starPair (fun i => g i) (fun i => u i)) := by
  sorry

end OMA.S_arxiv_2503_04255
