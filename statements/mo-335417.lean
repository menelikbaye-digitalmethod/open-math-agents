import Mathlib

/-!
Source: https://mathoverflow.net/questions/335417
Formalization: AI-generated with Codex, submitted by @Genbox.

The shoelace formula shows that every polygon with integer-coordinate
vertices has half-integral area. In particular, a prescribed area of 1/3
is impossible, providing a simple negative instance for the decision problem.
Here the integer xᵢ,yᵢ are the vertices and next gives the cyclic successor;
simplicity of the polygon is not needed for this arithmetic obstruction.
-/
namespace OMA.S_mo_335417

theorem main : ∀ (n : ℕ) (x y : Fin n → ℤ) (next : Fin n → Fin n),
    let D : ℤ := ∑ i, (x i * y (next i) - y i * x (next i))
    (∃ k : ℤ, (|(D)| : ℚ) / 2 = (k : ℚ) / 2) ∧
    (|(D)| : ℚ) / 2 ≠ 1 / 3 := by
  sorry

end OMA.S_mo_335417
