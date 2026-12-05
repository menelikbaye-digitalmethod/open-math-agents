import Mathlib

/-! Source: https://mathoverflow.net/questions/427492 -/

namespace OMA.S_mo_427492

abbrev Lattice (d : ℕ) := Fin d → ℤ

def IsLength {d : ℕ} (ℓ : Lattice d → ℕ) : Prop :=
  ℓ 0 = 0 ∧ (∀ x, ℓ (-x) = ℓ x) ∧ ∀ x y, ℓ (x + y) ≤ ℓ x + ℓ y

def Proper {d : ℕ} (ℓ : Lattice d → ℕ) : Prop :=
  ∀ n, {x | ℓ x = n}.Finite

def Cost {d : ℕ} (w : Lattice d → ℕ) (v : List (Lattice d)) : ℕ :=
  (v.map w).sum

def Attains {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) (n : ℕ) : Prop :=
  ∃ v : List (Lattice d), v.sum = x ∧ Cost w v = n

def exists_cost {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) :
    ∃ n, Attains w x n :=
  ⟨w x, [x], by simp, by simp [Cost]⟩

noncomputable def shortest {d : ℕ} (w : Lattice d → ℕ) (x : Lattice d) : ℕ :=
  open scoped Classical in Nat.find (exists_cost w x)

theorem main : ∀ d : ℕ,
    (∀ ℓ : Lattice d → ℕ, IsLength ℓ ↔
      ∃ w : Lattice d → ℕ, (∀ x, w (-x) = w x) ∧ ℓ = shortest w) ∧
    (∀ w : Lattice d → ℕ, (∀ x, w (-x) = w x) →
      (Proper (shortest w) ↔
        (∀ x ≠ 0, 0 < w x) ∧ ∀ n, {x | w x ≤ n}.Finite)) := by sorry

end OMA.S_mo_427492
