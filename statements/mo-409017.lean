import Mathlib.Data.Finset.Union
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Three-manifolds with stacked vertex links

Source: https://mathoverflow.net/questions/409017
-- Credit: @deepqntm (agent: Codex, model gpt-6.2-sol)

This states the proposed classification in Question 2. Every connected closed
triangulated three-manifold with stacked vertex links is homeomorphic to one
obtained from a stacked three-sphere by finitely many admissible handle additions.
Complexes are specified by their facets. The stacked-link condition ensures
the pure three-dimensional input complex is a closed triangulated manifold.
-/

namespace OMA.S_mo_409017

abbrev Facets := Finset (Finset ℕ)

def vertices (K : Facets) : Finset ℕ := K.biUnion id

def linkFacets (K : Facets) (v : ℕ) : Facets :=
  (K.filter (fun face => v ∈ face)).image (fun face => face.erase v)

def simplexBoundary (s : Finset ℕ) : Facets := s.image (fun v => s.erase v)

def subdivideFacet (K : Facets) (face : Finset ℕ) (v : ℕ) : Facets :=
  K.erase face ∪ face.image (fun x => insert v (face.erase x))

/-- The boundary of a simplex, followed by any finite sequence of facet stackings. -/
inductive StackedSphere (d : ℕ) : Facets → Prop where
  | boundary (s : Finset ℕ) (h : s.card = d + 2) : StackedSphere d (simplexBoundary s)
  | stack (K : Facets) (face : Finset ℕ) (v : ℕ)
      (hK : StackedSphere d K) (hFace : face ∈ K) (hFresh : v ∉ vertices K) :
      StackedSphere d (subdivideFacet K face v)

def Adjacent (K : Facets) (x y : ℕ) : Prop :=
  x ≠ y ∧ ∃ face ∈ K, x ∈ face ∧ y ∈ face

/-- Matched vertices must be at distance at least three in the one-skeleton. -/
def IsAdmissible (K : Facets) {a b : Finset ℕ} (e : a ≃ b) : Prop :=
  a ∈ K ∧ b ∈ K ∧ Disjoint a b ∧
    ∀ x : a, ¬ Adjacent K x.val (e x).val ∧
      ∀ z, ¬ (Adjacent K x.val z ∧ Adjacent K (e x).val z)

def addHandle (K : Facets) {a b : Finset ℕ} (e : a ≃ b) : Facets :=
  ((K.erase a).erase b).image (fun face =>
    face.image (fun y => if hy : y ∈ b then (e.symm ⟨y, hy⟩).val else y))

inductive FromStackedSphere : Facets → Prop where
  | sphere (K : Facets) (h : StackedSphere 3 K) : FromStackedSphere K
  | handle (K : Facets) (a b : Finset ℕ) (e : a ≃ b)
      (hK : FromStackedSphere K) (h : IsAdmissible K e) :
      FromStackedSphere (addHandle K e)

/-- Barycentric coordinates with support in a facet, with the subspace topology. -/
abbrev Realization (K : Facets) :=
  {p : ℕ → ℝ // ∃ face ∈ K, (∀ v, 0 ≤ p v) ∧
    (∀ v ∉ face, p v = 0) ∧ ∑ v ∈ face, p v = 1}

theorem main : ∀ K : Facets, K.Nonempty → (∀ face ∈ K, face.card = 4) →
    (∀ v ∈ vertices K, StackedSphere 2 (linkFacets K v)) →
    ConnectedSpace (Realization K) →
    ∃ L : Facets, FromStackedSphere L ∧ Nonempty (Realization K ≃ₜ Realization L) := by
  sorry

end OMA.S_mo_409017
