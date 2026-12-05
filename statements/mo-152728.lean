import Mathlib
/-! # Status of the invariant subspace problem on Krein space
https://mathoverflow.net/questions/152728

We consider ordinary closed complex subspaces and arbitrary bounded operators.
A fundamental Hilbert realization consists of Hilbert coordinates `e` (bicontinuous
for the Krein topology) in which the given form is represented by a fundamental
symmetry, i.e. a self-adjoint involution. The positive case is included.
-/
namespace OMA.S_mo_152728
universe u

def ISP (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] : Prop :=
  ∀ T : E →L[ℂ] E, ∃ M : Submodule ℂ E, M ≠ ⊥ ∧ M ≠ ⊤ ∧ IsClosed (M : Set E) ∧ ∀ x ∈ M, T x ∈ M

def KreinRealization (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E] (B : E → E → ℂ) : Prop :=
  ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
    (e : E ≃L[ℂ] H) (J : H →L[ℂ] H),
    (∀ x, J (J x) = x) ∧ (∀ x y, inner ℂ (J x) y = inner ℂ x (J y)) ∧
    ∀ x y, B x y = inner ℂ (J (e x)) (e y)

theorem main :
  (∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℂ E], ¬ FiniteDimensional ℂ E →
    ∀ (B : E → E → ℂ), KreinRealization E B → ISP E) ↔
  (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H],
    ¬ FiniteDimensional ℂ H → ISP H) := by sorry
end OMA.S_mo_152728
