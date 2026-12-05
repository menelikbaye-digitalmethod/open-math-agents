import Mathlib

/-!
# Normality of powers and hypersymmetric powers

Source: https://mathoverflow.net/questions/312642/the-normality-of-powers-versus-the-normality-hypersymmetric-powers
Credit: @romechenko

This asks for a space whose hypersymmetric power is normal while the
corresponding Cartesian power fails to be normal. Normality means the
separation of disjoint closed sets by disjoint open neighbourhoods.
-/

namespace OMA.S_mo_312642

/-- The nonempty finite subsets of cardinality at most n. -/
abbrev HypersymmetricPower (X : Type*) (n : ℕ) :=
  {A : Set X // A.Nonempty ∧ A.Finite ∧ A.ncard ≤ n}

/-- The subspace topology induced from the Vietoris topology on sets. -/
def hypersymmetricTopology (X : Type*) [TopologicalSpace X] (n : ℕ) :
    TopologicalSpace (HypersymmetricPower X n) :=
  TopologicalSpace.induced Subtype.val (TopologicalSpace.vietoris X)

theorem main :
    ∃ (X : Type*) (t : TopologicalSpace X) (n : ℕ),
      letI : TopologicalSpace X := t
      @NormalSpace (HypersymmetricPower X n) (hypersymmetricTopology X n) ∧
        ¬ NormalSpace (Fin n → X) := by
  sorry

end OMA.S_mo_312642
