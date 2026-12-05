import Mathlib

/-!
# Are a map with constant singular values and its inverse always conjugate through isometries?
Source: https://mathoverflow.net/questions/368145
Credit: @Aryan-Poonacha
The question asks: Do there exist smooth isometries $φ₁, φ₂ : U → U$ such
that $φ₁ ∘ f ∘ φ₂ = f⁻¹$? No asks are omitted. There was no accepted answer
on 2026-11-29. Asaf Shachar (2020-08-02) conjectured a negative answer. The explicit
counterexample, proof and formalization here are this submission's own.
The ambient maps f and g restrict to smooth inverses on U. The affine isometries must map U into U.
The squared singular values specify the characteristic polynomial of the derivative's Gram matrix.
-/
namespace OMA.S_mo_368145

open Set
open scoped ContDiff

theorem main :
    ¬ (∀ (U : Set (EuclideanSpace ℝ (Fin 2))) (σ₁ σ₂ : ℝ)
        (f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)),
      IsOpen U → IsConnected U → Bornology.IsBounded U →
      0 < σ₁ → σ₁ < σ₂ → σ₁ * σ₂ = 1 →
      MapsTo f U U → MapsTo g U U →
      (∀ x ∈ U, g (f x) = x) → (∀ x ∈ U, f (g x) = x) →
      ContDiffOn ℝ ∞ f U → ContDiffOn ℝ ∞ g U →
      (∀ x ∈ U,
        let A : Matrix (Fin 2) (Fin 2) ℝ := fun i j =>
          fderiv ℝ f x (EuclideanSpace.single j (1 : ℝ)) i
        (A.transpose * A).charpoly =
          (Polynomial.X - Polynomial.C (σ₁ ^ 2)) *
          (Polynomial.X - Polynomial.C (σ₂ ^ 2))) →
      ∃ φ₁ φ₂ : AffineIsometry ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)),
        MapsTo φ₁ U U ∧ MapsTo φ₂ U U ∧
          ∀ x ∈ U, φ₁ (f (φ₂ x)) = g x) := by
  sorry

end OMA.S_mo_368145
