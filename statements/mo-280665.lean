import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Uniform Kazhdan constants for two-parameter transvection generators

Source — https://mathoverflow.net/questions/280665

For each coprime pair of integers p and q, the generators in the question are
the transvections with coefficient p or q in every off-diagonal position of
SL(3, ℤ). The proposed lower bound is one positive constant for all such
pairs, all unitary representations without invariant vectors, and all unit vectors.
-/

namespace OMA.S_mo_280665

universe u

abbrev SL3Z := Matrix.SpecialLinearGroup (Fin 3) ℤ

def generators (p q : ℤ) : Set SL3Z :=
  { g | ∃ (i j : Fin 3) (h : i ≠ j),
      g = Matrix.SpecialLinearGroup.transvection h p ∨
      g = Matrix.SpecialLinearGroup.transvection h q }

theorem main :
    ∃ ε : ℝ, 0 < ε ∧
      ∀ p q : ℤ, IsCoprime p q →
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (π : SL3Z →* (H ≃ₗᵢ[ℂ] H)),
          (∀ v : H, (∀ g : SL3Z, π g v = v) → v = 0) →
          ∀ v : H, ‖v‖ = 1 → ∃ g ∈ generators p q, ε ≤ ‖v - π g v‖ := by
  sorry

end OMA.S_mo_280665
