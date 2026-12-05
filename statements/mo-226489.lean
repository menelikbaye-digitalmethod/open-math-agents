import Mathlib

namespace OMA.S_mo_226489

def InTable (n x : ℕ) : Prop := 1 ≤ x ∧ x ≤ 2 ^ n

/-- The defining laws of the classical Laver tables on the one-based
carriers {1, ..., 2^n}. -/
def IsLaverFamily (op : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ n : ℕ,
    (∀ x y, InTable n x → InTable n y → InTable n (op n x y)) ∧
    (∀ x, InTable n x → op n x 1 = if x = 2 ^ n then 1 else x + 1) ∧
    (∀ x y z, InTable n x → InTable n y → InTable n z →
      op n x (op n y z) = op n (op n x y) (op n x z))

def jump (op : ℕ → ℕ → ℕ → ℕ) (m n x y : ℕ) : ℕ :=
  let scale := 2 ^ (n - m)
  op n (x * scale) (y * scale) / scale

/-- MathOverflow 226489, the periodicity question for the entire sequence
of jump tables, beginning with n = m. -/
theorem main :
    ∀ op : ℕ → ℕ → ℕ → ℕ, IsLaverFamily op →
      ∀ m : ℕ, ∃ p : ℕ, 0 < p ∧
        ∀ n : ℕ, m ≤ n → ∀ x y, InTable m x → InTable m y →
          jump op m (n + p) x y = jump op m n x y := by
  sorry

end OMA.S_mo_226489
