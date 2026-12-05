import Mathlib

/-!
# Can Borsuk's conjecture fail only on infinite sets in some dimension?

Source: https://mathoverflow.net/questions/196319
Credit: @romechenko

This is the last question in the post. We use sets of positive finite
diameter and allow covers by at most d + 1 sets. Such a cover can be made
disjoint by assigning each point to its first covering set.
-/

namespace OMA.S_mo_196319

open Set

abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)

def HasBorsukCover {d : ℕ} (S : Set (Space d)) : Prop :=
  ∃ parts : Fin (d + 1) → Set (Space d),
    (⋃ i, parts i) = S ∧ ∀ i, Metric.ediam (parts i) < Metric.ediam S

theorem main :
    ∃ d : ℕ,
      (∃ S : Set (Space d),
        0 < Metric.ediam S ∧ Metric.ediam S < ⊤ ∧ ¬ HasBorsukCover S) ∧
      (∀ T : Set (Space d), T.Finite → 0 < Metric.ediam T → HasBorsukCover T) := by
  sorry

end OMA.S_mo_196319
