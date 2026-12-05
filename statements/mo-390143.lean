import Mathlib

namespace OMA.S_mo_390143

abbrev P := Equiv.Perm (Fin 3)
def a : P := Equiv.swap 0 1
def b : P := Equiv.swap 0 2

/-- The monodromy criterion for reduction to H, allowing relabeling of the fibre. -/
def IsSymmetry (H : Subgroup P) : Prop :=
  ∃ g : P, g * a * g⁻¹ ∈ H

def H₁ : Subgroup P where
  carrier := {x | x = 1 ∨ x = a}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp [a])
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp [a])

def H₂ : Subgroup P where
  carrier := {x | x = 1 ∨ x = b}
  one_mem' := Or.inl rfl
  mul_mem' := by
    intro x y hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp)
    · exact Or.inr (by simp)
    · exact Or.inl (by simp [b])
  inv_mem' := by
    intro x hx
    rcases hx with rfl | rfl
    · exact Or.inl (by simp)
    · exact Or.inr (by simp [b])

/-- Minimal symmetry of a fibre bundle.
Source: https://mathoverflow.net/questions/390143
For the three-sheeted mapping torus over the circle with transposition
monodromy, structure subgroups are those containing a conjugate of that
monodromy. These subgroups have no least member. -/
theorem main :
    ¬ ∃ K : Subgroup P, IsSymmetry K ∧
      ∀ H : Subgroup P, IsSymmetry H → K ≤ H := by
  sorry
end OMA.S_mo_390143
