import Mathlib

/-!
# Representing three partitions by mutually parallel lines in the plane

Source: https://mathoverflow.net/questions/312107
Credit: @harryxo

The source asks when three distinct partitions of a finite set admit a drawing
with a separate line for each part in its color. The blue lines are horizontal,
the green lines are parallel to the diagonal, and the red lines are vertical.

Formalization notes
* `Fin n` labels the elements of the set, and a setoid records each partition.
  Injectivity of the family of setoids gives three distinct partitions.
* A placement assigns plane coordinates to each label. The constants labeling
  lines of the three colors are y, y−x, and x, respectively. Two labels are in
  the same part exactly when their line constants agree for that color.
* The criterion uses the span of the linear equations that identify line
  constants within the parts. Every equation that would identify different
  parts must lie outside this span. This is a test by row reduction.
-/

namespace OMA.S_mo_312107

abbrev Placement (n : ℕ) := Fin n → ℝ × ℝ

noncomputable def lineValue (color : Fin 3) : (ℝ × ℝ) →ₗ[ℝ] ℝ :=
  ![LinearMap.snd ℝ ℝ ℝ, LinearMap.snd ℝ ℝ ℝ - LinearMap.fst ℝ ℝ ℝ,
    LinearMap.fst ℝ ℝ ℝ] color

noncomputable def lineDifference {n : ℕ} (color : Fin 3) (i j : Fin n) :
    Placement n →ₗ[ℝ] ℝ :=
  (lineValue color).comp (LinearMap.proj i) - (lineValue color).comp (LinearMap.proj j)

def Faithful {n : ℕ} (parts : Fin 3 → Setoid (Fin n)) (p : Placement n) : Prop :=
  ∀ color i j, (parts color).r i j ↔ lineValue color (p i) = lineValue color (p j)

def withinBlockSpan {n : ℕ} (parts : Fin 3 → Setoid (Fin n)) :
    Submodule ℝ (Placement n →ₗ[ℝ] ℝ) :=
  Submodule.span ℝ {f | ∃ color i j, (parts color).r i j ∧ f = lineDifference color i j}

theorem main : ∀ n : ℕ, 0 < n → ∀ parts : Fin 3 → Setoid (Fin n), Function.Injective parts →
    ((∃ p : Placement n, Faithful parts p) ↔
      ∀ color i j, ¬ (parts color).r i j → lineDifference color i j ∉ withinBlockSpan parts) := by
  sorry

end OMA.S_mo_312107
