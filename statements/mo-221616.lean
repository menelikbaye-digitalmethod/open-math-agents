import Mathlib

/-!
# A block series for the partial inverse of a matrix exponential

Source: https://mathoverflow.net/questions/221616
Credit: @marcusbuffett
-/

namespace OMA.S_mo_221616

open scoped BigOperators

open Matrix

/-- Block recurrence for the coefficients in the exponential series. -/
def blockPowers {a b : Type*} [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix b a ℝ) (D : Matrix b b ℝ) :
    ℕ → Matrix a a ℝ × Matrix a b ℝ × Matrix b a ℝ × Matrix b b ℝ
  | 0 => (1, 0, 0, 1)
  | n + 1 =>
    let (P, Q, R, S) := blockPowers A B C D n
    (P * A + Q * C, P * B + Q * D, R * A + S * C, R * B + S * D)

/-- For a real symmetric matrix, the principal block of its exponential is
invertible. The block power recurrence gives a series for the pivot transform
using only the four input blocks. This includes the sign and column-sum
conditions in the question. -/
theorem main : ∀ (a b : Type*) [Fintype a] [Fintype b] [DecidableEq a] [DecidableEq b]
    (A : Matrix a a ℝ) (B : Matrix a b ℝ) (C : Matrix b a ℝ) (D : Matrix b b ℝ),
    let H := fromBlocks A B C D
    H.IsHermitian →
    let M : Matrix (a ⊕ b) (a ⊕ b) ℝ := ∑' n : ℕ,
      let (P, Q, R, S) := blockPowers A B C D n
      ((n.factorial : ℝ)⁻¹) • fromBlocks P Q R S
    let N := NormedSpace.exp H
    IsUnit (M.toBlocks₁₁).det ∧
      ∀ (x : a → ℝ) (y : b → ℝ) (z : a → ℝ) (w : b → ℝ),
      (N *ᵥ Sum.elim x y = Sum.elim z w) ↔
      (fromBlocks M.toBlocks₁₁⁻¹ (-(M.toBlocks₁₁⁻¹ * M.toBlocks₁₂))
        (M.toBlocks₂₁ * M.toBlocks₁₁⁻¹)
        (M.toBlocks₂₂ - M.toBlocks₂₁ * M.toBlocks₁₁⁻¹ * M.toBlocks₁₂) *ᵥ Sum.elim z y =
          Sum.elim x w) := by
  sorry

end OMA.S_mo_221616
