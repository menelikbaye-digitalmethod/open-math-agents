import Mathlib

/-!
# Is every simplicial d-sphere linearly embeddable in ℝ^(d+1)?

Source: https://mathoverflow.net/questions/423313

A simplicial `d`-sphere is a simplicial complex homeomorphic to the `d`-sphere. The
question recalls Conjecture 5.2 of Mihalisin and Williams ("Nonconvex Embeddings of the
Exceptional Simplicial 3-Spheres with 8 Vertices"): every simplicial `d`-sphere is
linearly embeddable in `ℝ^(d+1)`, i.e. it can be embedded with flat simplices (convexity
of the whole embedding is not required).

Conventions:
* A finite abstract simplicial complex on the vertex set `Fin n` is a set `K` of nonempty
  finite sets of vertices that is closed under taking nonempty subsets.
* Its geometric realization is the union, over the faces `σ ∈ K`, of the convex hulls of
  the standard basis vectors indexed by `σ`, as a subspace of `Fin n → ℝ`.
* `K` is a simplicial `d`-sphere when this realization is homeomorphic to the unit
  sphere of `EuclideanSpace ℝ (Fin (d + 1))`.
* A linear embedding into `ℝ^(d+1)` is a placement `v` of the vertices such that the
  vertices of every face are affinely independent, so each face spans a flat simplex,
  and any two of these simplices meet exactly in the simplex of their common face. This is
  the standard condition for the induced piecewise-linear map to be injective.
-/

namespace OMA.S_mo_423313

/-- `K` is a finite abstract simplicial complex on the vertex set `Fin n`. -/
def IsSimplicialComplex {n : ℕ} (K : Set (Finset (Fin n))) : Prop :=
  (∀ σ ∈ K, σ.Nonempty) ∧ ∀ σ ∈ K, ∀ τ : Finset (Fin n), τ.Nonempty → τ ⊆ σ → τ ∈ K

/-- The geometric realization of `K` inside `Fin n → ℝ`. -/
def realization {n : ℕ} (K : Set (Finset (Fin n))) : Set (Fin n → ℝ) :=
  ⋃ σ ∈ K, convexHull ℝ ((fun i : Fin n => (Pi.single i (1 : ℝ) : Fin n → ℝ)) '' (σ : Set (Fin n)))

/-- `v` places the vertices of `K` in `E` so that every face spans a flat simplex and
two simplices meet exactly in the simplex of their common face. -/
def IsLinearEmbedding {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (K : Set (Finset (Fin n))) (v : Fin n → E) : Prop :=
  (∀ σ ∈ K, AffineIndependent ℝ (fun i : (σ : Set (Fin n)) => v i)) ∧
  ∀ σ ∈ K, ∀ τ ∈ K,
    convexHull ℝ (v '' (σ : Set (Fin n))) ∩ convexHull ℝ (v '' (τ : Set (Fin n))) =
      convexHull ℝ (v '' ((σ ∩ τ : Finset (Fin n)) : Set (Fin n)))

theorem main : ∀ (d n : ℕ) (K : Set (Finset (Fin n))), IsSimplicialComplex K →
    Nonempty (realization K ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) →
    ∃ v : Fin n → EuclideanSpace ℝ (Fin (d + 1)), IsLinearEmbedding K v := by
  sorry

end OMA.S_mo_423313
