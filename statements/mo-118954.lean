import Mathlib

namespace OMA.S_mo_118954

open Matrix Polynomial UniqueFactorizationMonoid

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

noncomputable def determinantPoly {n : ℕ} (A B D : Mat n) : ℂ[X] :=
  (Matrix.of (fun i j => C (A i j) + X * C (B i j) + X^2 * C (D i j))).det

theorem main : ∀ (n k : ℕ) (A B D : Mat n),
    (∃ s : Finset ℂ, s.card = k ∧ ∀ z : ℂ,
      z ∈ s ↔ ∃ x : Fin n → ℂ, x ≠ 0 ∧ (A + z • B + z^2 • D) *ᵥ x = 0) ↔
    determinantPoly A B D ≠ 0 ∧ (radical (determinantPoly A B D)).natDegree = k := by
  sorry

end OMA.S_mo_118954
