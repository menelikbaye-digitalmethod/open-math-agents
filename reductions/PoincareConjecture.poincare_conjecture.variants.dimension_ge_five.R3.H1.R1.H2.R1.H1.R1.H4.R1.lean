import OMAReductions.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1
import Mathlib

/-!
# Puncturing a compact manifold with the homology of a sphere: reduction to four theorems

The step (H4 of the parent reduction): if a compact Hausdorff n-manifold M (n at least 1) has
zero integral singular homology strictly between degrees 0 and n and infinite cyclic homology in
degree n, then the complement of any point p has zero homology in every positive degree.

We split it by degree. None of the four hypotheses mentions homology spheres with a point
removed; each is a textbook theorem about manifolds (A. Hatcher, Algebraic Topology, Section 3.3;
theorem numbers from memory).

* H1 (connectedness): a compact Hausdorff n-manifold with the homology above is connected.
  Each component C is a closed connected n-manifold, so its top homology is infinite cyclic
  (orientable) or zero, and in the second case the homology of C in degree n - 1 has torsion
  subgroup of order two (Hatcher, Theorem 3.26 and Corollary 3.28). Zero homology in degree
  n - 1 excludes the second case, and then the rank of the top homology counts the components.
  For n = 1 the components are circles. Easier than the step: it never removes a point.
* H2 (top degrees, noncompact): a Hausdorff n-manifold none of whose connected components is
  compact has zero homology in every degree at least n. This is Hatcher, Proposition 3.29,
  applied to each component (homology is the direct sum over the components). No homology
  assumption at all.
* H3 (orientation): for a compact connected Hausdorff manifold M of dimension n + 1 whose top
  homology is infinite cyclic, the homology of the complement of a point in degree n embeds
  in that of M (the embedding is the map induced by the inclusion; only its existence is
  asked). Hatcher, Theorem 3.26 (a): M is orientable, so the map from the top homology of M to
  the local homology at p is an isomorphism; then the long exact sequence of the pair. One
  degree only, with no hypothesis below the top degree.
* H4 (excision): for every Hausdorff n-manifold M and every point p, the complement of p has
  the same homology as M in the degrees k with 0 < k and k + 2 at most n (the isomorphism is
  induced by the inclusion; only its existence is asked).
  The local homology of M at p vanishes outside degree n by excision (Hatcher, Proposition 2.21
  and the paragraph before Theorem 3.26); then the long exact sequence of the pair. Purely
  local: no compactness and no global homology assumption.

In `main`: H1 makes M connected. A compact component of the complement of p would be open and
closed in M, which is connected, yet misses p; so no component is compact and H2 gives the
degrees at least n. Degree n - 1 is H3 and the lower degrees are H4, because the homology of M
vanishes there.

Nothing here is a finite computation, so there are no tested ranges; the hypotheses were checked
against the sphere, the circle, real projective spaces and disjoint unions on paper.
-/

namespace OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1

open CategoryTheory Limits AlgebraicTopology Set Topology

/-- A compact manifold with the integral homology of the n-sphere in positive degrees is
connected (Hatcher, Theorem 3.26 and Corollary 3.28). -/
def H1 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M],
    (∀ k : ℕ, 0 < k → k < n →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of M))) →
    Nonempty (((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M) ≅ AddCommGrpCat.of ℤ) →
    ConnectedSpace M

/-- A manifold without compact components has no homology in degrees at least its dimension
(Hatcher, Proposition 3.29). -/
def H2 : Prop :=
  ∀ (n : ℕ), 1 ≤ n → ∀ (N : Type) [TopologicalSpace N] [T2Space N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
    (∀ x : N, ¬ IsCompact (connectedComponent x)) →
    ∀ k : ℕ, n ≤ k →
      IsZero (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of N))

/-- For a closed connected manifold with infinite cyclic top homology, the homology of the
complement of a point embeds in that of the manifold one degree below the top
(Hatcher, Theorem 3.26 (a)). -/
def H3 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M] [ConnectedSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M],
    Nonempty (((singularHomologyFunctor AddCommGrpCat (n + 1)).obj (AddCommGrpCat.of ℤ)).obj
      (TopCat.of M) ≅ AddCommGrpCat.of ℤ) →
    ∀ p : M, ∃ f : ((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥(({p} : Set M)ᶜ)) ⟶
      ((singularHomologyFunctor AddCommGrpCat n).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of M),
      Mono f

/-- Removing a point from an n-manifold does not change homology in positive degrees at most
n - 2 (excision, Hatcher, Proposition 2.21). -/
def H4 : Prop :=
  ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] (p : M) (k : ℕ), 0 < k → k + 2 ≤ n →
    Nonempty (((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj
        (TopCat.of ↥(({p} : Set M)ᶜ)) ≅
      ((singularHomologyFunctor AddCommGrpCat k).obj (AddCommGrpCat.of ℤ)).obj (TopCat.of M))

/-- In a connected manifold no connected component of the complement of a point is compact. -/
theorem no_compact_component {E : Type*} [TopologicalSpace E] [LocallyConnectedSpace E]
    {M : Type*} [TopologicalSpace M] [T2Space M] [ConnectedSpace M] [ChartedSpace E M]
    (p : M) (x : ↥(({p} : Set M)ᶜ)) : ¬ IsCompact (connectedComponent x) := by
  intro hc
  have : LocallyConnectedSpace M := ChartedSpace.locallyConnectedSpace E M
  have hU : IsOpen (({p} : Set M)ᶜ) := isOpen_compl_singleton
  have : LocallyConnectedSpace ↥(({p} : Set M)ᶜ) := hU.locallyConnectedSpace
  have hopen : IsOpen (Subtype.val '' connectedComponent x) :=
    hU.isOpenMap_subtype_val _ isOpen_connectedComponent
  have hclosed : IsClosed (Subtype.val '' connectedComponent x) :=
    (hc.image continuous_subtype_val).isClosed
  have hne : (Subtype.val '' connectedComponent x).Nonempty :=
    ⟨x.val, x, mem_connectedComponent, rfl⟩
  have huniv := IsClopen.eq_univ ⟨hclosed, hopen⟩ hne
  have hp : p ∈ Subtype.val '' connectedComponent x := huniv ▸ mem_univ p
  obtain ⟨y, _, hy⟩ := hp
  exact y.property hy

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1.H4 := by
  intro hconn htop horient hexc n hn M _ _ _ _ hlow hZ p k hk
  have : ConnectedSpace M := hconn n hn M hlow hZ
  by_cases hkn : n ≤ k
  · let _ : ChartedSpace (EuclideanSpace ℝ (Fin n)) ↥(({p} : Set M)ᶜ) :=
      inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin n))
        ↥(⟨({p} : Set M)ᶜ, isOpen_compl_singleton⟩ : TopologicalSpace.Opens M))
    exact htop n hn ↥(({p} : Set M)ᶜ)
      (fun x => no_compact_component (E := EuclideanSpace ℝ (Fin n)) p x) k hkn
  · by_cases hk1 : k + 1 = n
    · subst hk1
      obtain ⟨f, hf⟩ := horient k M hZ p
      exact IsZero.of_mono f (hlow k hk (by omega))
    · obtain ⟨e⟩ := hexc n M p k hk (by omega)
      exact (hlow k hk (by omega)).of_iso e

end OMA.R_PoincareConjecture_poincare_conjecture_variants_dimension_ge_five_R3_H1_R1_H2_R1_H1_R1_H4_R1
