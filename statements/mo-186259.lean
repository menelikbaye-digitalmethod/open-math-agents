import Mathlib

namespace OMA.S_mo_186259

def jump (a b t : ℝ) := a * max t 0 - b * max (-t) 0

def Resonant {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) (a b : ℝ) : Prop :=
  ∃ x : Fin n → ℝ, x ≠ 0 ∧ ∀ i, M.mulVec x i = jump a b (x i)

def dirichlet : Matrix (Fin 2) (Fin 2) ℝ := !![2, -1; -1, 2]

theorem main :
    (∀ (n : ℕ) (M : Matrix (Fin n) (Fin n) ℝ) (t : ℝ),
      Resonant M t t ↔ ∃ x : Fin n → ℝ, x ≠ 0 ∧ M.mulVec x = t • x) ∧
    (∀ a b : ℝ, Resonant dirichlet a b ↔
      a = 1 ∨ b = 1 ∨ (2 < a ∧ (a-2)*(b-2) = 1)) := by
  sorry

end OMA.S_mo_186259
