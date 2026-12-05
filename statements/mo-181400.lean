import Mathlib

/-!
# Hilbert triples

Source: https://mathoverflow.net/questions/181400
Credit: @marcusbuffett

For a dense continuous embedding i : V → H, the pivot embedding into
the dual of V is i†i under the Riesz identification of V with its dual.
It occurs in the time weak-derivative identity. Using V itself as the
pivot gives the identity embedding, which changes this identity for a
proper dense embedding.
-/

namespace OMA.S_mo_181400

open scoped InnerProductSpace ContDiff
open MeasureTheory Set ContinuousLinearMap

def weakTimeDerivative {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (j : V →L[ℝ] V) (u du : ℝ → V) : Prop :=
  ∀ (test : ℝ → ℝ), ContDiff ℝ ∞ test → tsupport test ⊆ Ioo 0 1 →
    ∀ v : V,
      (∫ t in Ioo (0 : ℝ) 1, deriv test t * ⟪j (u t), v⟫_ℝ) =
        -(∫ t in Ioo (0 : ℝ) 1, test t * ⟪du t, v⟫_ℝ)

theorem main :
    ∀ (V H : Type) [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
      [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
      (i : V →L[ℝ] H) (hd : DenseRange i),
      (∀ u du, weakTimeDerivative (i.adjoint ∘L i) u du ↔
        ∀ (test : ℝ → ℝ), ContDiff ℝ ∞ test → tsupport test ⊆ Ioo 0 1 →
          ∀ v : V,
            (∫ t in Ioo (0 : ℝ) 1, deriv test t * ⟪i (u t), i v⟫_ℝ) =
              -(∫ t in Ioo (0 : ℝ) 1, test t * ⟪du t, v⟫_ℝ)) ∧
      ((i.adjoint ∘L i) = 1 ↔ Isometry i) ∧
      (¬ Function.Surjective i → ∃ x y : V, ⟪i x, i y⟫_ℝ ≠ ⟪x, y⟫_ℝ) := by
  sorry

end OMA.S_mo_181400
