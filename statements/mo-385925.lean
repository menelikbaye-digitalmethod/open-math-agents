import Mathlib

/-! Source: https://mathoverflow.net/questions/385925 -/

namespace OMA.S_mo_385925

def commutators (k L : Type) [Field k] [LieRing L] [LieAlgebra k L] : Submodule k L :=
  Submodule.span k (Set.range fun p : L × L => ⁅p.1, p.2⁆)

/-- A two-step nilpotent Lie algebra is isomorphic to its lower-central
associated graded Lie algebra. The latter has components L/D and D,
with D the commutator ideal, and its bracket is the bracket of lifts in D. -/
theorem main : ∀ (k L : Type) [Field k] [LieRing L] [LieAlgebra k L],
    (∀ x y z : L, ⁅x, ⁅y, z⁆⁆ = 0) →
    let D := commutators k L
    ∃ s : (L ⧸ D) →ₗ[k] L, ∃ e : L ≃ₗ[k] ((L ⧸ D) × D),
      (∀ q, D.mkQ (s q) = q) ∧
      (∀ x, (e x).1 = D.mkQ x) ∧
      ∀ x y, (e ⁅x, y⁆).1 = 0 ∧
        ((e ⁅x, y⁆).2 : L) = ⁅s (D.mkQ x), s (D.mkQ y)⁆ := by sorry

end OMA.S_mo_385925
