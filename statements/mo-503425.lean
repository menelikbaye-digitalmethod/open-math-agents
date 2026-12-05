import Mathlib

/-! Source: https://mathoverflow.net/questions/503425 -/

namespace OMA.S_mo_503425

def balls (E X : Set ℝ) : Set (Set ℝ) :=
  {U | ∃ x ∈ X, U = E ∩ Metric.ball x 1}

def centers : Set ℝ := {-(1 / 4), 1 / 4}

def augmented : Set ℝ := centers ∪ {-1, 1}

abbrev SmallCover := {U // U ∈ balls centers centers}
abbrev LargeCover := {U // U ∈ balls augmented centers}

/-- The object assignment of the proposed unit-ball thickening cannot be
made into a functor over metric pairs. On the inclusion from the two
centers to the four-point ambient space and reflection on both ambient
spaces, cover transport would have to satisfy the stated containment and
commutativity constraints. The same obstruction applies after rescaling
the real line to any positive ball radius. -/
theorem main :
    ¬ ∃ (inc : SmallCover → LargeCover)
        (reflectSmall : SmallCover → SmallCover)
        (reflectLarge : LargeCover → LargeCover),
      (∀ U : SmallCover, (U : Set ℝ) ⊆ ↑(inc U)) ∧
      (∀ U : SmallCover, (fun x : ℝ => -x) '' (U : Set ℝ) ⊆ ↑(reflectSmall U)) ∧
      (∀ U : LargeCover, (fun x : ℝ => -x) '' (U : Set ℝ) ⊆ ↑(reflectLarge U)) ∧
      (∀ U : SmallCover, inc (reflectSmall U) = reflectLarge (inc U)) := by sorry

end OMA.S_mo_503425
