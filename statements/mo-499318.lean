import Mathlib

/-! # A higher dimensional version of the Bruhat decomposition
https://mathoverflow.net/questions/499318

Obstruction to a finite Bruhat list: infinitely many pairwise inequivalent real
2 by 2 by 2 arrays, even with nonzero Cayley hyperdeterminant. -/
namespace OMA.S_mo_499318
abbrev M := Matrix (Fin 2) (Fin 2) ℝ
abbrev Tensor := Fin 2 → Fin 2 → Fin 2 → ℝ
def upper (U : M) : Prop := U 1 0 = 0 ∧ U.det ≠ 0
noncomputable def act (U V W : M) (T : Tensor) : Tensor := fun i j k =>
  ∑ a, ∑ b, ∑ c, U i a * V j b * W k c * T a b c
/- Discriminant of the determinant pencil of the two slices. -/
noncomputable def disc (T : Tensor) : ℝ :=
  (T 0 0 0 * T 1 1 1 + T 1 0 0 * T 0 1 1 - T 0 0 1 * T 1 1 0 - T 1 0 1 * T 0 1 0)^2 -
  4 * (T 0 0 0 * T 0 1 1 - T 0 0 1 * T 0 1 0) * (T 1 0 0 * T 1 1 1 - T 1 0 1 * T 1 1 0)

theorem main : ∃ F : ℕ → Tensor, (∀ n, disc (F n) ≠ 0) ∧
  ∀ n m, ∀ U V W : M, upper U → upper V → upper W → act U V W (F n) = F m → n = m := by sorry
end OMA.S_mo_499318
