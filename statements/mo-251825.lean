import Mathlib

/-!
# Strict Loewner monotonicity of a compressed diagonal expression

Source: https://mathoverflow.net/questions/251825
Credit: @marcusbuffett

For positive diagonal entries and positive parameter, the diagonal entries
of the inverse of D + a I are the reciprocals of dᵢ + a.
-/

namespace OMA.S_mo_251825

noncomputable def T {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (d : Fin m → ℝ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  let D := Matrix.diagonal d
  let P := Matrix.diagonal fun i => (d i + a)⁻¹
  let B := A.transpose * D * P * A
  B * (A.transpose * P * D * P * A)⁻¹ * B

theorem main : ∀ (m n : ℕ) (hm : n < m) (A : Matrix (Fin m) (Fin n) ℝ)
    (hA : A.transpose * A = 1) (d : Fin m → ℝ) (hd : ∀ i, 0 < d i)
    (a b : ℝ) (hb : 0 < b) (hab : b < a),
    (T A d a - T A d b).PosDef := by sorry

end OMA.S_mo_251825
