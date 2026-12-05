import Mathlib

/-!
# Compact resolvent and bounded commutators on a rigged core

Source: https://mathoverflow.net/questions/46870/
This answers the two analytic conditions in the question for a symmetric
operator on a Hilbert-space core. Dense range of the plus shift suffices for
its bounded inverse to extend and for testing compactness intrinsically.
In a self-adjoint completion that extension is the usual plus resolvent.
The commutator formula for each bounded algebra element persists on the
closed domain. The nuclear structure of the core is not needed for these tests.
-/
namespace OMA.S_mo_46870

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

def shift (T : H →ₗ.[ℂ] H) (u : T.domain) : H := T u + Complex.I • (u : H)

def CommutesUpTo (T : H →ₗ.[ℂ] H) (A C : H →L[ℂ] H) : Prop :=
  ∀ u : T.domain, ∃ v : T.domain, (v : H) = A u ∧ T v = A (T u) + C u

theorem main :
    ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
      (T : E →ₗ.[ℂ] E), T.IsClosable →
      (∀ u v : T.domain, ⟪T u, (v : E)⟫_ℂ = ⟪(u : E), T v⟫_ℂ) →
      DenseRange (shift T) →
      (∃ R : E →L[ℂ] E, (∀ u : T.domain, R (shift T u) = (u : E)) ∧
        (IsCompactOperator R ↔ TotallyBounded
          {x : E | ∃ u : T.domain, (u : E) = x ∧ ‖(u : E)‖ ^ 2 + ‖T u‖ ^ 2 < 1})) ∧
      (∀ A C : E →L[ℂ] E, CommutesUpTo T A C → CommutesUpTo T.closure A C) := by
  sorry

end OMA.S_mo_46870
