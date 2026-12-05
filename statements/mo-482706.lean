import Mathlib

/-! # Geometric interpretation of flags and the role of the rook monoid and Kazhdan–Lusztig theory in M_n(C)

https://mathoverflow.net/questions/482706

For the conjugation action (not the two-sided action), even on the full-rank stratum there cannot be a list of orbit representatives indexed by the rook monoid.
-/
namespace OMA.S_mo_482706

/-- Partial permutations, encoded as partial injections on the coordinate indices. -/
abbrev Rook (n : ℕ) := {f : Fin n → Option (Fin n) // ∀ i j k, f i = some k → f j = some k → i = j}

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

theorem main : ∀ n : ℕ, 0 < n → ¬ ∃ rep : Rook n → Mat n,
    ∀ A : Mat n, IsUnit A → ∃ r : Rook n, ∃ b : Mat n,
      IsUnit b ∧ b.IsUpperTriangular ∧ b * rep r * b⁻¹ = A := by sorry

end OMA.S_mo_482706
