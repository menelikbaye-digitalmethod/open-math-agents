import Mathlib

/-!
# Hamiltonians of compatible Poisson tensors

Source: https://mathoverflow.net/questions/72584
The Poisson tensors are represented by their skew biderivations on smooth real functions.
Compatibility is the Jacobi identity for their sum, equivalently vanishing of the mixed
Schouten bracket when each tensor is Poisson. Hamiltonian vector fields act by derivations.
With the convention that the Hamiltonian of f acts on g by the bracket of f and g,
the cross commutator has the two Lie derivative formulas below.
-/

namespace OMA.S_mo_72584

open scoped Manifold ContDiff

abbrev HamiltonianMap (A : Type*) [CommRing A] [Algebra ℝ A] :=
  A →ₗ[ℝ] Derivation ℝ A A

def IsPoisson {A : Type*} [CommRing A] [Algebra ℝ A] (P : HamiltonianMap A) : Prop :=
  (∀ f g, P f g = -P g f) ∧ (∀ f g, ⁅P f, P g⁆ = P (P f g))

def tensorLieDerivative {A : Type*} [CommRing A] [Algebra ℝ A]
    (X : Derivation ℝ A A) (P : HamiltonianMap A) (g h : A) : A :=
  X (P g h) - P (X g) h - P g (X h)

theorem main :
    ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      (G : Type*) [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
      [ChartedSpace E G] [LieGroup (𝓘(ℝ, E)) ∞ G]
      (P Q : HamiltonianMap C^∞⟮𝓘(ℝ, E), G; ℝ⟯),
      IsPoisson P → IsPoisson Q → IsPoisson (P + Q) → ∀ f g h,
        tensorLieDerivative (Q f) P g h = -tensorLieDerivative (P f) Q g h ∧
        ⁅Q f, P g⁆ h = P (Q f g) h + tensorLieDerivative (Q f) P g h ∧
        ⁅Q f, P g⁆ h = -Q (P g f) h - tensorLieDerivative (P g) Q f h := by
  sorry

end OMA.S_mo_72584
