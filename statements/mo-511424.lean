import Mathlib

/-!
# Regular polygons on circles sharing a common point

Đào Thanh Oai (MathOverflow 511424) asks whether one can select different
vertices of a regular n-gon, one from each of n given circles through a common
point, and for which n the answer is always affirmative. The permutation below
means that the input order need not be the cyclic order of the vertices.
The centers, distances and choices follow YevhenDiachenko0's statement #111898.
This statement includes the original classification follow-up.
Source: https://mathoverflow.net/questions/511424
-/

namespace OMA.S_mo_511424
open Complex
noncomputable section

def phase (n : ℕ) (i : Fin n) : ℂ := exp (2 * Real.pi * I * (i.val:ℂ) / (n:ℂ))

def RegularCircles (n : ℕ) : Prop :=
  ∀ (c : Fin n → ℂ) (r : Fin n → ℝ) (p : ℂ),
    (∀ i, 0 < r i) → (∀ i j, i ≠ j → c i ≠ c j ∨ r i ≠ r j) →
    (∀ i, dist p (c i) = r i) →
    ∃ z w : ℂ, w ≠ 0 ∧ ∃ σ : Equiv.Perm (Fin n),
      ∀ i, dist (z + w * phase n (σ i)) (c i) = r i

theorem main : ∀ n : ℕ, 3 ≤ n → (RegularCircles n ↔ n = 3) := by
  sorry

end
end OMA.S_mo_511424
