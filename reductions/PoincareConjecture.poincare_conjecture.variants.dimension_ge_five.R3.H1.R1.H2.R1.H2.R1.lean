import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1
import Mathlib

/-!
# Whitehead theorem for open subsets of compact manifolds: reduction to Milnor and Whitehead

The step (H2 of the parent reduction): an open subset U of a compact Hausdorff manifold that is
simply connected and has zero integral singular homology in every positive degree is contractible.

We split it along the classical proof into two textbook theorems, each stated in full generality:

* H1 (J. Milnor, On spaces having the homotopy type of a CW-complex, Trans. Amer. Math. Soc. 90
  (1959), Corollary 1): every open subset of a compact Hausdorff manifold is homotopy equivalent
  to a CW complex (here: a CW complex in Mathlib's sense, `Topology.CWComplex`, inside a Hausdorff
  space). Such a subset is a separable metrizable manifold, hence an absolute neighbourhood retract.
* H2 (Hurewicz and Whitehead, A. Hatcher, Algebraic Topology, Theorem 4.32 and Corollary 4.33
  with Theorem 4.5): a simply connected CW complex with zero integral homology in every positive
  degree is contractible.

`main` transports simple connectivity and the vanishing of homology from U to the CW complex
along the homotopy equivalence (homotopy invariance of singular homology and of the fundamental
group) and brings contractibility back.

H1 says nothing about homology or the fundamental group, and H2 says nothing about manifolds;
neither mentions the step. H2 is the textbook corollary for all CW complexes, not the step
restricted to a subclass of its spaces (an open subset of a manifold is not a CW complex in
general). Nothing here is a finite computation, so there are no tested ranges; checked on paper
against Euclidean space, punctured spheres (not acyclic) and the long line (not an open subset of
a compact manifold).
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

/-- Every open subset of a compact Hausdorff manifold has the homotopy type of a CW complex
(Milnor 1959, Corollary 1). -/
def H1 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (U : Set M), IsOpen U →
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (C : Set X) (_ : Topology.CWComplex C),
      Nonempty (ContinuousMap.HomotopyEquiv ↥U ↥C)

/-- A simply connected CW complex with zero integral homology in positive degrees is contractible
(Hatcher, Theorem 4.32, Corollary 4.33 and Theorem 4.5). -/
def H2 : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X] (C : Set X) [Topology.CWComplex C],
    SimplyConnectedSpace ↥C →
    (∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥C))) →
    ContractibleSpace ↥C

theorem main : H1 → H2 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 n M _ _ _ _ U hU hsc hH
  obtain ⟨X, _, _, C, _, ⟨e⟩⟩ := h1 n M U hU
  have hscC : SimplyConnectedSpace ↥C := e.symm.simplyConnectedSpace
  have hHC : ∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥C)) := by
    intro k hk
    rw [IsZero.iff_id_eq_zero]
    have hh := TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := CategoryStruct.comp (TopCat.ofHom e.invFun) (TopCat.ofHom e.toFun))
      (g := 𝟙 (TopCat.of ↥C)) e.right_inv.some (AddCommGrpCat.of ℤ) k
    rw [CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id, CategoryTheory.Functor.map_comp,
      HomologicalComplex.homologyMap_comp] at hh
    change 𝟙 (HomologicalComplex.homology _ k) = 0
    rw [← hh, (hH k hk).eq_of_src (HomologicalComplex.homologyMap _ k) 0]
    exact Limits.comp_zero
  have := h2 X C hscC hHC
  exact e.contractibleSpace

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H2_R1
