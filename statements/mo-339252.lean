import Mathlib

/-!
# Closed normal subgroup of a rational free topological group

Source: https://mathoverflow.net/questions/339252 (Ilias A., 2019-08-27; CC BY-SA).
Credit: @Toolbloxindex

Let $X$ be a pointed connected CW-complex and $N$ a connected closed normal
subgroup of its reduced free topological group $F_{\ast}(X)$. Suppose there is
an embedding of topological groups from $F_{\ast}(X)$ to $N$, and the integral
homology of $X$ is a rational vector space in every positive degree.
Is it reasonable to hope that $H_{i}(N,\mathbf{Z})$ is a rational vector space for any $i>0 $ where $N$ is seen as an ordinary topological space ?

Conventions: The space is Hausdorff and has a Mathlib `CWComplex Set.univ`
structure. A point of the space supplies the basepoint. The reduced free
topological group is specified by a continuous generator map taking the basepoint
to the identity and the universal property for pointed continuous maps to
topological groups.
The spaces and groups in this property lie in a common universe. The reference
to $\Omega\Sigma X$ describes the free group and supplies no further hypothesis.
The subgroup has its subspace topology, and the embedding is a continuous
group homomorphism that is a topological embedding onto its image. Homology
is ordinary singular homology in degrees $i : \mathbb N$ with $0 < i$, computed
in Mathlib's category of abelian groups with a universe lift of $\mathbb Z$
as coefficients. In each degree, being a rational vector space means admitting
a $\mathbb Q$-module structure on the existing additive group.

Not stated here: nothing.
-/

namespace OMA.S_mo_339252

open AlgebraicTopology CategoryTheory Topology

universe u

/-- The pointed universal property of a reduced free topological group. -/
def IsReducedFreeTopologicalGroup {X : Type u} [TopologicalSpace X] (x₀ : X)
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (ι : C(X, G)) : Prop :=
  (ι x₀ = 1) ∧
    (∀ (H : Type u) [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
      (f : C(X, H)), (f x₀ = 1) →
        ∃! g : ContinuousMonoidHom G H, ∀ x : X, g (ι x) = f x)

/-- Each positive-degree integral singular homology group admits rational scalar multiplication. -/
def HasRationalIntegralHomology (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ i : ℕ, (0 < i) →
    Nonempty (Module ℚ
      (((singularHomologyFunctor AddCommGrpCat.{u} i).obj
        (AddCommGrpCat.of (ULift.{u} ℤ))).obj (TopCat.of X)))

theorem main :
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] [ConnectedSpace X],
      Nonempty (CWComplex (Set.univ : Set X)) →
      ∀ (x₀ : X) (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
        (ι : C(X, G)),
        IsReducedFreeTopologicalGroup x₀ ι →
        ∀ N : Subgroup G,
          IsConnected (N : Set G) →
          N.Normal →
          IsClosed (N : Set G) →
          (∃ h : ContinuousMonoidHom G N, IsEmbedding h) →
          HasRationalIntegralHomology X →
          HasRationalIntegralHomology N := by
  sorry

end OMA.S_mo_339252
