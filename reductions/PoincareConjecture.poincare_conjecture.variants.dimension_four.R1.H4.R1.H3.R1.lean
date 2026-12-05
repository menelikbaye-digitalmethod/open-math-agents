import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1
import Mathlib

/-!
# Standard-end recognition in dimension four

Separate the homotopy type, four-dimensional compact engulfing, and the
dimension-independent recognition of a space from engulfings of its compact
subsets. Freedman's Corollary 1.2 and the discussion immediately following it
motivate the first two steps (J. Differential Geom. 17 (1982), 366).
The last step uses Brown's monotone union theorem and a compact exhaustion.

This applies to the open-manifold recognition step in @ryansolves' reduction
#9617. @VestigeClub's alternative parent reduction #27253 identified the role
of compact engulfing and Brown's theorem for a punctured closed manifold.
-/

open Set Topology CategoryTheory Limits AlgebraicTopology
namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1

/-- Recover ordinary contractibility from simple connectivity, vanishing second
    integral homology, and cofinal standard neighborhoods of infinity. -/
def H1 : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [SecondCountableTopology X]
    [SimplyConnectedSpace X],
    IsZero (((singularHomologyFunctor AddCommGrpCat 2).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of X)) →
    (∀ K : Set X, IsCompact K →
      ∃ g : ↥(({0} : Set (EuclideanSpace ℝ (Fin 4)))ᶜ) → X,
        IsOpenEmbedding g ∧ Disjoint K (range g) ∧ IsCompact (range g)ᶜ) →
    ContractibleSpace X

/-- Compact engulfing for a contractible four-manifold with a standard end. -/
def H2 : Prop := ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) X] [SecondCountableTopology X]
    [ContractibleSpace X],
    (∀ K : Set X, IsCompact K →
      ∃ g : ↥(({0} : Set (EuclideanSpace ℝ (Fin 4)))ᶜ) → X,
        IsOpenEmbedding g ∧ Disjoint K (range g) ∧ IsCompact (range g)ᶜ) →
    ∀ K : Set X, IsCompact K →
      ∃ f : EuclideanSpace ℝ (Fin 4) → X, IsOpenEmbedding f ∧ K ⊆ range f

/-- A space is Euclidean if each compact set lies in some open Euclidean cell
    of the same dimension. The cells can first be organized into a countable
    exhaustion and then identified using Brown's monotone union theorem. -/
def H3 : Prop := ∀ (n : ℕ) (X : Type) [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X],
    (∀ K : Set X, IsCompact K →
      ∃ f : EuclideanSpace ℝ (Fin n) → X, IsOpenEmbedding f ∧ K ⊆ range f) →
    Nonempty (X ≃ₜ EuclideanSpace ℝ (Fin n))

theorem main : H1 → H2 → H3 → OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1.H3 := by
  intro contract engulf recognize X _ _ _ _ _ homology ends
  letI : ContractibleSpace X := contract X homology ends
  letI : LocallyCompactSpace X := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 4)) X
  exact recognize 4 X (engulf X ends)

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_four_R1_H4_R1_H3_R1
