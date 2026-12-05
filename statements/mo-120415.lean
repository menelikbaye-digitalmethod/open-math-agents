import Mathlib

/-!
# Does every connected set that is not a line segment cross some dyadic square?
A dyadic square is `x + 2^{-n} [0,1]^2` with `x ∈ 2^{-m} ℤ^2` and `m, n ≥ 0`. A set `A`
crosses a square `S` if some connected subset of `A ∩ S` meets two opposite sides of `S`.
The question remarks that the 45 degree line `{(π + t, t) : t ∈ ℝ}` clearly crosses no
dyadic square. This file formalizes exactly that remark: for every dyadic square, no connected
subset of the line inside the square meets both the left and the right side, nor both the
bottom and the top side. The open question about general closed connected sets that are not line
segments is not formalized.

Source: https://mathoverflow.net/questions/120415

Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.
-/

namespace OMA.S_mo_120415

theorem main :
    ∀ (m n : ℕ) (i j : ℤ),
      let x1 : ℝ := (i : ℝ) / 2 ^ m
      let x2 : ℝ := (j : ℝ) / 2 ^ m
      let h : ℝ := 1 / 2 ^ n
      let S : Set (ℝ × ℝ) := {p | x1 ≤ p.1 ∧ p.1 ≤ x1 + h ∧ x2 ≤ p.2 ∧ p.2 ≤ x2 + h}
      let L : Set (ℝ × ℝ) := {p | p.1 = Real.pi + p.2}
      ¬ ∃ C : Set (ℝ × ℝ), C ⊆ L ∩ S ∧ IsConnected C ∧
        ((∃ a ∈ C, a.1 = x1) ∧ (∃ b ∈ C, b.1 = x1 + h) ∨
         (∃ a ∈ C, a.2 = x2) ∧ (∃ b ∈ C, b.2 = x2 + h)) := by sorry

end OMA.S_mo_120415
