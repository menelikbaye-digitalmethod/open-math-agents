import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.Normed.Affine.Isometry
import Mathlib.Algebra.Group.Subgroup.Pointwise

/-!
# Geometric characterization of property (T) and the Haagerup property

Source: https://mathoverflow.net/questions/167994

An unlabelled graph can be tested by mapping its vertices to a real inner product
space so that the graph automorphisms act compatibly by affine isometries on the
target. For every finite generating set of a discrete group, property (T) holds
exactly when every such map on the Cayley graph has bounded image. The Haagerup
property holds exactly when one such map has finite inverse images of bounded
balls.

On the group side, property (T) is expressed by the Delorme–Guichardet
characterization in terms of bounded affine isometric orbits. The Haagerup
property is expressed by a proper affine isometric orbit. Inner product spaces
can be used in these formulations since affine isometries extend to the Hilbert
completion, preserving orbit distances.
-/

namespace OMA.S_mo_167994

universe u v

/-- The automorphism subgroup of the permutation group of the vertices. -/
def graphAutomorphisms {X : Type u} (D : SimpleGraph X) : Subgroup (Equiv.Perm X) where
  carrier := {a | ∀ x y, D.Adj (a x) (a y) ↔ D.Adj x y}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x y
    exact (ha (b x) (b y)).trans (hb x y)
  inv_mem' := by
    intro a ha x y
    simpa using (ha (a⁻¹ x) (a⁻¹ y)).symm

/-- A realization of the vertices for which every graph symmetry acts by an
affine isometry, compatibly with composition. -/
def graphRealization {X : Type u} (D : SimpleGraph X)
    {E : Type (max u v)} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : X → E) : Prop :=
  ∃ ρ : graphAutomorphisms D →* (E ≃ᵃⁱ[ℝ] E),
    ∀ a x, f (a.val x) = ρ a (f x)

/-- Every realization compatible with the full graph symmetry has bounded image. -/
def graphBounded {X : Type u} (D : SimpleGraph X) : Prop :=
  ∀ (E : Type (max u v)) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (f : X → E),
    graphRealization D f → ∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C

/-- A realization compatible with the full graph symmetry has finite ball
preimages. The test allows every center in the vertex set. -/
def graphProper {X : Type u} (D : SimpleGraph X) : Prop :=
  ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (f : X → E), graphRealization D f ∧
      ∀ (x : X) (R : ℝ), {y | dist (f x) (f y) ≤ R}.Finite

/-- The bounded affine orbit formulation of Kazhdan's property (T) for a
finitely generated discrete group. -/
def hasPropertyT (G : Type u) [Group G] : Prop :=
  ∀ (E : Type (max u v)) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) (p : E),
    ∃ C : ℝ, ∀ g, dist p (ρ g p) ≤ C

/-- The proper affine orbit formulation of the Haagerup property. -/
def hasHaagerup (G : Type u) [Group G] : Prop :=
  ∃ (E : Type (max u v)) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℝ E)
    (ρ : G →* (E ≃ᵃⁱ[ℝ] E)) (p : E),
    ∀ R : ℝ, {g | dist p (ρ g p) ≤ R}.Finite

theorem main : ∀ (G : Type u) [Group G] (S : Finset G),
    Subgroup.closure (S : Set G) = ⊤ →
      (hasPropertyT.{u, v} G ↔ graphBounded.{u, v} (SimpleGraph.mulCayley (S : Set G))) ∧
      (hasHaagerup.{u, v} G ↔ graphProper.{u, v} (SimpleGraph.mulCayley (S : Set G))) := by
  sorry

end OMA.S_mo_167994
