import Mathlib
/-! # Centralizers in the 3-by-3 upper unitriangular group
For n = 3, two upper unitriangular matrices over the field with p elements
commute exactly when the products of their adjacent superdiagonal entries
satisfy the displayed relation. This describes the centralizer asked about.
Source: https://mathoverflow.net/questions/362173
Formalization: AI-generated with Codex, submitted by @Genbox.
-/
namespace OMA.S_mo_362173
def U {R : Type*} [Zero R] [One R] (a b c : R) : Matrix (Fin 3) (Fin 3) R :=
  !![1, a, c; 0, 1, b; 0, 0, 1]
theorem main : ∀ (p : ℕ) (a b c x y z : ZMod p),
  U a b c * U x y z = U x y z * U a b c ↔ a*y=x*b := by sorry
end OMA.S_mo_362173