import Mathlib

namespace OMA.S_mo_414995

def L : Set ℂ :=
  {z | ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * Complex.I}

def L' : Set ℂ :=
  {z | ∃ m n : ℤ, z = (m : ℂ) / 2 + (n : ℂ) * Complex.I}

def EndSet (L : Set ℂ) : Set ℂ :=
  {α | ∀ z, z ∈ L → α * z ∈ L}

theorem main :
    L ⊆ L' ∧
    (∀ α : ℂ, α ∈ EndSet L ↔ ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I) ∧
    (∀ α : ℂ, α ∈ EndSet L' ↔ ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I) ∧
    EndSet L ≠ EndSet L' := by
  sorry

end OMA.S_mo_414995
