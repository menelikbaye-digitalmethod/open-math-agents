import Mathlib

namespace OMA.S_wp_types

open FirstOrder
open scoped Cardinal FirstOrder

/-- A type over the empty set with finitely many free variables. -/
abbrev PartialType (L : Language) := Σ n : ℕ, Set (L.Formula (Fin n))

/-- Every tuple fails at least one formula in each of the specified types. -/
def HasOmittingModel (L : Language) (T : L.Theory) (Γ : Set (PartialType L))
    (κ : Cardinal) : Prop :=
  ∃ (M : Type) (s : L.Structure M),
    letI := s
    Cardinal.mk M = κ ∧ (M ⊨ T) ∧
      ∀ p ∈ Γ, ∀ v : Fin p.1 → M, ∃ φ ∈ p.2, ¬ φ.Realize v

theorem main :
    ∀ (L : Language) [Countable L.Symbols] (T : L.Theory) (Γ : Set (PartialType L)),
      Γ.Countable →
      HasOmittingModel L T Γ (Cardinal.aleph (Ordinal.omega 1)) →
      HasOmittingModel L T Γ Cardinal.continuum := by
  sorry

end OMA.S_wp_types
