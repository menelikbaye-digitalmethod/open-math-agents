import Mathlib

/-!
# Characterizing invertible nonnegative matrices with bounded sums

Source: https://mathoverflow.net/questions/77549
Credit: @Air-crypto

The four Penrose equations specify the Moore–Penrose inverse `B`.
The criterion uses a linear system and one linear inequality, with
coefficients computed from A. Positive semidefinite uses the real symmetric
convention. The entries of A lie in the closed unit interval.
-/

namespace OMA.S_mo_77549

open Matrix
open scoped BigOperators

/-- The defining equations for the Moore–Penrose inverse. -/
def IsMoorePenrose {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  A * B * A = A ∧ B * A * B = B ∧
  (A * B).transpose = A * B ∧ (B * A).transpose = B * A

theorem main : ∀ (n : ℕ) (A B : Matrix (Fin n) (Fin n) ℝ),
    A.PosSemidef → (∀ i j, A i j ∈ Set.Icc (0 : ℝ) 1) → IsMoorePenrose A B →
    let e : Fin n → ℝ := fun _ => 1
    (∑ i, (B *ᵥ e) i) ≤ (n : ℝ) ↔
      ∃ z : Fin n → ℝ,
        (A.transpose * A * A.transpose) *ᵥ z = A.transpose *ᵥ e ∧
        (∑ i, (A.transpose *ᵥ z) i) ≤ (n : ℝ) := by
  sorry

end OMA.S_mo_77549
