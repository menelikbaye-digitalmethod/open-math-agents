import Mathlib

/-! Source: https://mathoverflow.net/questions/109635 -/

namespace OMA.S_mo_109635

abbrev Cube (n : ℕ) := Fin n → Bool

/-- Ambient Hamming isometries that preserve the given code. -/
def CodeAut {n : ℕ} (S : Set (Cube n)) :=
  {e : Equiv.Perm (Cube n) // (∀ x y, hammingDist (e x) (e y) = hammingDist x y) ∧
    (∀ x, e x ∈ S ↔ x ∈ S)}

theorem main : ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    ∀ S : Set (Cube n), S.Pairwise (fun x y => 5 ≤ hammingDist x y) →
      (Nat.card (CodeAut S) : ℝ) ≤ (n.factorial : ℝ) / (n : ℝ) ^ (c * n) := by sorry

end OMA.S_mo_109635
