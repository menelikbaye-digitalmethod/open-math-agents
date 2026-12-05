import Mathlib

/-!
Source: https://mathoverflow.net/questions/389324
Credit: @joaonevess

Let P ⊆ ℝⁿ be a full dimensional polytope. Let us assume that P has a facet
description with the following inequalities: ⟨x,u_F⟩ ≥ −a_F
where u_F ∈ ℝⁿ and a_F ∈ ℝ for each facet F of the polytope.

For each Q face of P we define the cone σ_Q := Cone(u_F: F facet, F ⊇ Q).
What I want is to prove that
σ_Q = {u ∈ ℝⁿ : ⟨x,u⟩ ≤ ⟨y,u⟩ for all x ∈ Q, y ∈ P}.

The sole posted answer uses Farkas separation and a short feasible step
from a point where precisely the facets containing Q are active. The
proof uses that argument and also proves the equality for the empty face.

EuclideanSpace ℝ (Fin n) is the ambient space. A bounded intersection of
the given finite halfspaces with nonempty interior is a full-dimensional
polytope. The inequalities are indexed by Fin m, with nonzero normals.
Their equality sets in P enumerate all facets, which are the nonempty
faces of affine dimension n − 1. A face is empty or the intersection with
a supporting hyperplane, allowing the zero functional to include P itself.
Submodule.span ℝ≥0 is the cone of finite nonnegative linear combinations
and contains zero even when there are no active normals.
-/

namespace OMA.S_mo_389324

open scoped RealInnerProductSpace NNReal
open Set

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

def polytope {n m : ℕ} (u : Fin m → Space n) (a : Fin m → ℝ) : Set (Space n) :=
  {x | ∀ i, -a i ≤ ⟪x, u i⟫}

def facetSet {n m : ℕ} (u : Fin m → Space n) (a : Fin m → ℝ) (i : Fin m) :
    Set (Space n) :=
  {x ∈ polytope u a | ⟪x, u i⟫ = -a i}

def IsFace {n : ℕ} (P Q : Set (Space n)) : Prop :=
  Q = ∅ ∨ ∃ (v : Space n) (b : ℝ),
    (∀ x ∈ P, b ≤ ⟪x, v⟫) ∧ Q = {x ∈ P | ⟪x, v⟫ = b}

def IsFacet {n : ℕ} (P F : Set (Space n)) : Prop :=
  F.Nonempty ∧ IsFace P F ∧ Module.finrank ℝ (affineSpan ℝ F).direction + 1 = n

def activeNormals {n m : ℕ} (u : Fin m → Space n) (a : Fin m → ℝ) (Q : Set (Space n)) :
    Set (Space n) :=
  {v | ∃ i, Q ⊆ facetSet u a i ∧ v = u i}

theorem main :
    ∀ (n m : ℕ) (u : Fin m → Space n) (a : Fin m → ℝ),
      (interior (polytope u a)).Nonempty →
      Bornology.IsBounded (polytope u a) →
      (∀ i, u i ≠ 0) →
      (∀ F, IsFacet (polytope u a) F ↔ ∃ i, F = facetSet u a i) →
      ∀ Q, IsFace (polytope u a) Q →
        (Submodule.span ℝ≥0 (activeNormals u a Q) : Set (Space n)) =
          {v | ∀ x ∈ Q, ∀ y ∈ polytope u a, ⟪x, v⟫ ≤ ⟪y, v⟫} := by sorry

end OMA.S_mo_389324
