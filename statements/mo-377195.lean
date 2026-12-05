import Mathlib

namespace OMA.S_mo_377195

open FirstOrder
open scoped BigOperators

noncomputable def signedEdge {F : Type} [Field F] {k : ℕ}
    (φ : Language.ring.Formula (Fin k)) (x : Fin k → F) : ℝ := by
  classical
  letI := Ring.compatibleRingOfRing F
  exact if φ.Realize x then 1 else -1

/-- Signed octahedral average. Each ordered pair consists of a base vertex
and its translate by a nonzero field element. -/
noncomputable def deviation {F : Type} [Field F] [Fintype F] {k : ℕ}
    (s : (Fin (k+1) → F) → ℝ) : ℝ := by
  classical
  exact 𝔼 x : Fin (k+1) → F, 𝔼 h : Fin k → Fˣ, 𝔼 t : Fˣ,
    ∏ b : Fin (k+1) → Bool, s (fun i => if b i then x i + ((Fin.cons (α := fun _ : Fin (k+1) => Fˣ) t h i : Fˣ) : F) else x i)

/-- One ring formula for each uniformity defines symmetric edges on
arbitrarily large finite fields with octahedral deviation tending to zero. -/
theorem main : ∀ k : ℕ, 1 ≤ k → ∃ φ : Language.ring.Formula (Fin (k+1)),
    ∀ (N : ℕ) (ε : ℝ), 0 < ε →
      ∃ (F : Type) (_ : Field F) (_ : Fintype F), N ≤ Fintype.card F ∧
        (∀ (x : Fin (k+1) → F) (π : Equiv.Perm (Fin (k+1))),
          signedEdge φ (x ∘ π) = signedEdge φ x) ∧
        |deviation (F := F) (signedEdge φ)| < ε := by
  sorry

end OMA.S_mo_377195
