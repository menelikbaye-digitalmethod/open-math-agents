import Mathlib
/-! # The spectra of Hodge-Laplace operators
https://mathoverflow.net/questions/461948

For arbitrary positive definite Gram matrices in fixed real bases, the nonzero spectrum is the union of the squared singular-value spectra of the two differentials (computed separately with their new metrics). Use the defining Gram equations for the metric adjoints P,Q. -/
namespace OMA.S_mo_461948
open Matrix
abbrev M (i j : ℕ) := Matrix (Fin i) (Fin j) ℝ
def Eig {n : ℕ} (T : M n n) (r : ℝ) := ∃ v : Fin n → ℝ, v ≠ 0 ∧ T *ᵥ v = r • v
theorem main : ∀ {a b c : ℕ} (F : M b a) (G : M c b), G * F = 0 → ∀ (A : M a a) (B : M b b) (C : M c c), A.PosDef → B.PosDef → C.PosDef → ∀ (P : M a b) (Q : M b c), A * P = F.transpose * B → B * Q = G.transpose * C → ∀ r : ℝ, r ≠ 0 → (Eig (F * P + Q * G) r ↔ Eig (P * F) r ∨ Eig (G * Q) r) := by sorry
end OMA.S_mo_461948
