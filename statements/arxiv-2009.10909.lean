import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
Cao and Toda, Counting perverse coherent systems on Calabi–Yau 4-folds,
Lemma 1.10. The weights are normalized by subtracting the slope of the
whole representation from each of its two weights.
-/

namespace OMA.S_arxiv_2009_10909

open Module

variable {U W : Type*} [AddCommGroup U] [AddCommGroup W] [Module ℂ U] [Module ℂ W]

def Stable (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : End ℂ U) (d : End ℂ W) (s t : ℝ) : Prop :=
  s * finrank ℂ U + t * finrank ℂ W = 0 ∧
  ∀ (P : Submodule ℂ U) (Q : Submodule ℂ W),
    (∀ i x, x ∈ P → a i x ∈ Q) → (∀ i y, y ∈ Q → b i y ∈ P) →
    (∀ x, x ∈ P → c x ∈ P) → (∀ y, y ∈ Q → d y ∈ Q) →
    (P ≠ ⊥ ∨ Q ≠ ⊥) → (P ≠ ⊤ ∨ Q ≠ ⊤) →
    s * finrank ℂ P + t * finrank ℂ Q < 0

theorem main : ∀ {U W : Type*} [AddCommGroup U] [AddCommGroup W]
    [Module ℂ U] [Module ℂ W] [FiniteDimensional ℂ U] [FiniteDimensional ℂ W]
    (a : Fin 2 → U →ₗ[ℂ] W) (b : Fin 2 → W →ₗ[ℂ] U)
    (c : End ℂ U) (d : End ℂ W) (s t : ℝ)
    (aba : ∀ i j j' x, a i (b j (a j' x)) = a j' (b j (a i x)))
    (bab : ∀ i j j' y, b i (a j (b j' y)) = b j' (a j (b i y)))
    (ca : ∀ i x, d (a i x) = a i (c x))
    (db : ∀ j y, c (b j y) = b j (d y)),
    Stable a b c d s t →
    (finrank ℂ U = 1 ∧ finrank ℂ W = 1) ∨ a = 0 ∨ b = 0 := by
  sorry

end OMA.S_arxiv_2009_10909
