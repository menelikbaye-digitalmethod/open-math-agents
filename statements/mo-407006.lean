import Mathlib

/-!
# Small-fibre maps of the disk are homotopic through small-fibre maps to embeddings

Source: https://mathoverflow.net/questions/407006

Credit: Sudharsan Rajendiran

A continuous map between metric spaces is an `r`-map if the preimage of every point has
diameter at most `r`. The asker asks: is it true that for every `ε > 0` there is `δ > 0` such
that every `δ`-map `f : Dⁿ → ℝⁿ` (from the closed unit ball) is homotopic through `ε`-maps to an
embedding? The question is posed as an is-it-true question, motivated by Ferry's
β-approximation theorem; no answer has been posted. We state the affirmative answer (the
direction the question proposes), for every dimension `n`.

Formalization conventions.
* `ℝⁿ` is `EuclideanSpace ℝ (Fin n)` and `Dⁿ` is the closed unit ball, as a subtype.
* A homotopy is a continuous `H : unitInterval × Dⁿ → ℝⁿ` with `H (0, ·) = f`, every stage
  `H (t, ·)` an `ε`-map, and `H (1, ·)` injective; a continuous injection of the compact
  space `Dⁿ` into the Hausdorff space `ℝⁿ` is exactly an embedding.
-/

namespace OMA.S_mo_407006

/-- The closed unit ball `Dⁿ` of `ℝⁿ`. -/
abbrev Disk (n : ℕ) : Type := Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1

/-- `f` is an `r`-map: continuous, and every point preimage has diameter at most `r`. -/
def IsRMap {n : ℕ} (r : ℝ) (f : Disk n → EuclideanSpace ℝ (Fin n)) : Prop :=
  Continuous f ∧ ∀ y : EuclideanSpace ℝ (Fin n), Metric.diam (f ⁻¹' {y}) ≤ r

theorem main :
    ∀ n : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : Disk n → EuclideanSpace ℝ (Fin n), IsRMap δ f →
        ∃ H : unitInterval × Disk n → EuclideanSpace ℝ (Fin n),
          Continuous H ∧ (∀ x, H (0, x) = f x) ∧
          (∀ t : unitInterval, IsRMap ε (fun x => H (t, x))) ∧
          Function.Injective (fun x => H (1, x)) := by
  sorry

end OMA.S_mo_407006
