import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1

/-!
# The punctured homotopy sphere is simply connected and acyclic

The step: for n at least 5 and a compact Hausdorff n-manifold M homotopy equivalent
to the n-sphere, the complement of any point of M is simply connected and has
vanishing integral singular homology in positive degrees.

We reduce it to four textbook theorems, none of which mentions homotopy spheres
with a point removed.

* H1: the n-sphere is simply connected for n at least 2.
  A. Hatcher, Algebraic Topology, Proposition 1.14 (number from memory).
* H2: removing a point from a simply connected manifold of dimension at least 3
  leaves a simply connected space. Van Kampen applied to the cover by the
  punctured manifold and a chart ball, whose intersection is a punctured ball,
  simply connected in dimension at least 3. Hatcher, Theorem 1.20 (number from
  memory); see also J. M. Lee, Introduction to Topological Manifolds, 2nd ed.,
  Chapter 10 (problems on the fundamental group of a punctured manifold).
* H3: a space homotopy equivalent to the n-sphere has the integral homology of
  the n-sphere: zero strictly between degrees 0 and n and infinite cyclic in
  degree n. Homotopy invariance and the homology of spheres: Hatcher,
  Corollary 2.11 and Corollary 2.14 (numbers from memory).
* H4: if a compact Hausdorff n-manifold M has zero integral homology strictly
  between degrees 0 and n and infinite cyclic homology in degree n, then the
  complement of any point has zero homology in all positive degrees. M is
  connected and orientable and the map from the top homology of M to the local
  homology at the point is an isomorphism (Hatcher, Theorem 3.26); local homology
  is computed by excision (Hatcher, Proposition 2.21 and the paragraph before
  Theorem 3.26); homology vanishes above the dimension and, for the noncompact
  complement, in the top dimension (Hatcher, Proposition 3.29); then the long
  exact sequence of the pair. Numbers from memory.

In `main`, H1 and the homotopy invariance of simple connectivity (in Mathlib)
make M simply connected, H2 punctures it, and H3 feeds H4.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1

open CategoryTheory Limits AlgebraicTopology Set Metric Topology
open scoped ContinuousMap

/-- The n-sphere is simply connected for n at least 2 (Hatcher, Proposition 1.14). -/
def H1 : Prop :=
  ∀ (n : ℕ), 2 ≤ n → SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- A punctured simply connected manifold of dimension at least 3 is simply connected
(van Kampen, Hatcher, Theorem 1.20). -/
def H2 : Prop :=
  ∀ (n : ℕ), 3 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [SimplyConnectedSpace M] (p : M),
    SimplyConnectedSpace ↥(({p} : Set M)ᶜ)

/-- A space homotopy equivalent to the n-sphere has the integral homology of the n-sphere
(Hatcher, Corollaries 2.11 and 2.14). -/
def H3 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M],
    M ≃ₕ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    (∀ k : ℕ, 0 < k → k < n →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of M))) ∧
    Nonempty (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M) ≅ AddCommGrpCat.of ℤ)

/-- A compact manifold with the integral homology of the n-sphere becomes acyclic when a point
is removed (Hatcher, Theorem 3.26, Proposition 3.29, and the long exact sequence of the pair). -/
def H4 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    (∀ k : ℕ, 0 < k → k < n →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of M))) →
    Nonempty (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M) ≅ AddCommGrpCat.of ℤ) →
    ∀ p : M, ∀ k : ℕ, 0 < k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥(({p} : Set M)ᶜ)))

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1.H1 := by
  intro hsphere hpuncture hhom hlocal n hn M _ _ _ _ e p
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
    hsphere n (by omega)
  have : SimplyConnectedSpace M := e.simplyConnectedSpace
  obtain ⟨hmid, htop⟩ := hhom n (by omega) M e
  exact ⟨hpuncture n (by omega) M p, hlocal n (by omega) M hmid htop p⟩

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1
