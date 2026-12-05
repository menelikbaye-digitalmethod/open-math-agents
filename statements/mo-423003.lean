import Mathlib

/-! # On continuous seminorms on Fréchet-Stein algebras
https://mathoverflow.net/questions/423003

Use the constant tower on the product of two 2-adic fields, with identity
bonding maps. Its inverse limit identifies diagonally with the same algebra.
The positive two-sided norm bounds certify that the new norm has the very same
uniformity, hence the same already complete, noetherian completion.
-/
namespace OMA.S_mo_423003
abbrev K := ℚ_[2]
abbrev A := K × K
noncomputable def projection (_ : ℕ) : A →ₐ[K] A := AlgHom.id K A
noncomputable def stageNorm (n : ℕ) (x : A) : ℝ := ‖projection n x‖
theorem main : CompleteSpace A ∧ IsNoetherianRing A ∧ Module.Flat A A ∧
    (∀ n, Continuous (projection n) ∧ DenseRange (projection n)) ∧
    ∃ q : Seminorm K A, Continuous q ∧ IsNonarchimedean q ∧ q 1 = 1 ∧
      (∀ x y, q (x * y) ≤ q x * q y) ∧
      (∀ x, ‖x‖ ≤ q x ∧ q x ≤ 2 * ‖x‖) ∧
      ¬ ∃ n, ∀ x, q x ≤ stageNorm n x := by sorry
end OMA.S_mo_423003
