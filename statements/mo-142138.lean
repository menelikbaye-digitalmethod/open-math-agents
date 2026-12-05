import Mathlib

/-! # Group actions on polytopes in indefinite integer lattices
Source: https://mathoverflow.net/questions/142138 -/

namespace OMA.S_mo_142138

/-- The split unimodular lattice of signature `(1,1)`. -/
def q (v : ℤ × ℤ) : ℤ := v.1 ^ 2 - v.2 ^ 2

def PreservesQ (g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)) : Prop := ∀ v, q (g v) = q v

/-- A classification of the ambient integral isometries, and the resulting
stabilizer test for any marked lattice vertex set (in particular the extreme
vertices of a lattice polygon). -/
theorem main :
    (∀ g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ), PreservesQ g ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        ∀ v, g v = (s * v.1, t * v.2)) ∧
    (∀ (V : Finset (ℤ × ℤ)) (g : (ℤ × ℤ) ≃ₗ[ℤ] (ℤ × ℤ)),
      (PreservesQ g ∧ ∀ v, v ∈ V ↔ g v ∈ V) ↔
      ∃ s t : ℤ, (s = 1 ∨ s = -1) ∧ (t = 1 ∨ t = -1) ∧
        (∀ v, g v = (s * v.1, t * v.2)) ∧
        (∀ v ∈ V, (s * v.1, t * v.2) ∈ V)) := by sorry

end OMA.S_mo_142138
