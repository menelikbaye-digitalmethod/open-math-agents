import Mathlib

/-! Source: https://mathoverflow.net/questions/300271 -/

namespace OMA.S_mo_300271

open Matrix
open scoped MatrixGroups

abbrev M := Matrix (Fin 2) (Fin 2) ℤ

def triangle (r s t : ℤ) : M := !![r, s; 0, t]

def primitive (A : M) : Prop := ∀ a : ℤ, (∀ i j, a ∣ A i j) → IsUnit a

def representatives (n d : ℤ) : Set M :=
  {A | ∃ r s t, A = triangle r s t ∧ 0 < r ∧ r * t = n ∧
    primitive A ∧ d ∣ s ∧ 0 ≤ s ∧ s < d * t}

theorem main : ∀ n d : ℤ, 0 < n → 0 < d →
    ∃ (H : Subgroup SL(2, ℤ)) (X : Set M),
      representatives n d ⊆ X ∧
      (∀ A ∈ X, A.det = n ∧ primitive A) ∧
      (∀ A ∈ X, ∀ g ∈ H, (g : M) * A ∈ X) ∧
      (∀ A ∈ X, ∃! R, R ∈ representatives n d ∧
        ∃ g ∈ H, (g : M) * A = R) := by sorry

end OMA.S_mo_300271
