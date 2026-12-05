import Mathlib
/-! # The odd off-diagonal generator on polynomial differential forms
https://mathoverflow.net/questions/96765
-/
namespace OMA.S_mo_96765
open TensorProduct MvPolynomial
abbrev P (n : ℕ) := MvPolynomial (Fin n) ℂ
abbrev E (n : ℕ) := ExteriorAlgebra ℂ (Fin n → ℂ)
abbrev Forms (n : ℕ) := TensorProduct ℂ (P n) (E n)
noncomputable def dx {n : ℕ} (i : Fin n) : E n := ExteriorAlgebra.ι ℂ (Pi.single i 1)
noncomputable def wedge {n : ℕ} (s : List (Fin n)) : E n := (s.map dx).prod
/-- The odd substitution X i ↦ dx i, dx i ↦ 0 extends to the exterior derivative:
its action has the partial-derivative formula and obeys the signed product rule. -/
theorem main : ∀ n : ℕ, ∃ D : Forms n →ₗ[ℂ] Forms n,
 (∀ i : Fin n, D ((X i : P n) ⊗ₜ[ℂ] (1 : E n)) = (1 : P n) ⊗ₜ[ℂ] dx i) ∧
 (∀ i : Fin n, D ((1 : P n) ⊗ₜ[ℂ] dx i) = 0) ∧
 (∀ (p : P n) (a : E n), D (p ⊗ₜ[ℂ] a) = ∑ i, pderiv i p ⊗ₜ[ℂ] (dx i * a)) ∧
 (∀ (p q : P n) (s : List (Fin n)) (b : E n),
 D ((p ⊗ₜ[ℂ] wedge s) * (q ⊗ₜ[ℂ] b)) = D (p ⊗ₜ[ℂ] wedge s) * (q ⊗ₜ[ℂ] b) + ((-1 : ℂ)^s.length) • ((p ⊗ₜ[ℂ] wedge s) * D (q ⊗ₜ[ℂ] b))) := by sorry
end OMA.S_mo_96765
