import Mathlib

/-!
# The higher-dimensional Erdős–Ulam question

Source: https://mathoverflow.net/questions/484679 (Timothy Chow)
Credit: @lozeio

For each dimension at least three, Chow asks whether Euclidean space has a
dense set whose distinct points are pairwise at rational distance.
-/

namespace OMA.S_mo_484679

theorem main : ∀ n : ℕ, 3 ≤ n →
    ∃ S : Set (EuclideanSpace ℝ (Fin n)), Dense S ∧
      S.Pairwise (fun x y => dist x y ∈ Set.range (Rat.cast : ℚ → ℝ)) := by
  sorry

end OMA.S_mo_484679
