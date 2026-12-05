import Mathlib

namespace OMA.S_mo_199171

abbrev Cube (n : ℕ) := Fin n → ZMod 2

def Covers {n : ℕ} (r ρ : ℕ) (X : Finset (Cube n)) : Prop :=
  ∀ x : Cube n, hammingDist x 0 = r → ∃ c ∈ X, hammingDist x c ≤ ρ

/-- Can a covering with the minimum number of radius-ρ balls have its
centers equal to the radius-r sphere intersected with a linear subspace?
As in the source clarification, optimality compares with unrestricted
centers in the cube.
Source: https://mathoverflow.net/questions/199171 -/
theorem main :
    ∀ (n r ρ : ℕ), ρ < r → r ≤ n →
      ∃ (X : Finset (Cube n)) (L : Submodule (ZMod 2) (Cube n)),
        (∀ x, x ∈ X ↔ hammingDist x 0 = r ∧ x ∈ L) ∧
        Covers r ρ X ∧
        ∀ Y : Finset (Cube n), Covers r ρ Y → X.card ≤ Y.card := by
  sorry

end OMA.S_mo_199171
