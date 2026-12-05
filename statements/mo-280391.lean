import Mathlib

/-!
# Covering a space by cones
Source: https://mathoverflow.net/questions/280391

Every nonempty subset of Euclidean `n`-space is covered by at most `2^n`
translated closed coordinate orthants, all having a vertex in the subset.
-/
namespace OMA.S_mo_280391

theorem main :
    ∀ (n : ℕ) (X : Set (Fin n → ℝ)),
      X.Nonempty →
        ∃ (v : Fin n → ℝ), v ∈ X ∧
          ∀ x ∈ X, ∃ s : Fin n → Bool,
            ∀ i : Fin n,
              (if s i then v i ≤ x i else x i ≤ v i) := by
  sorry

end OMA.S_mo_280391
