import Mathlib

/-!
# Is Euler-characteristic of a simplicial complex on n vertices and f facets at most
n^(O(log f))?

Source: https://mathoverflow.net/questions/161471
Credit: @hermes

The question (title and body): a facet is a maximal face, and the question asks whether the
Euler characteristic of a simplicial complex on `n` vertices with `f` facets is at most
`n^(O(log f))`.

Formalization notes:
* Following the title, `main` asserts the existence of an absolute constant `C` with
  `|χ K| ≤ n^(C log f)` for every abstract simplicial complex `K` on `n` vertices and `f ≥ 2`
  facets; the exponent `O(log f)` is read with a constant independent of `n` and `f`, and the
  natural logarithm is used, which only changes `C`.
* `eulerChar K` is the usual Euler characteristic `Σ (-1)^(dim σ)` over the nonempty faces `σ`
  of `K`; the faces of an `AbstractSimplicialComplex` are nonempty by definition, and
  `dim σ = #σ - 1`.
* `numFacets K` counts the facets of `K`, i.e. the faces that are maximal under inclusion.
-/

namespace OMA.S_mo_161471

/-- A facet of a simplicial complex: a face which is not contained in a larger face. -/
def IsFacet {V : Type*} (K : AbstractSimplicialComplex V) (s : Finset V) : Prop :=
  s ∈ K.faces ∧ ∀ t ∈ K.faces, s ⊆ t → t = s

/-- The Euler characteristic of a finite simplicial complex, `Σ (-1)^(dim σ)` over its faces. -/
noncomputable def eulerChar {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) : ℤ := by
  classical
  exact ∑ s ∈ Finset.univ.filter (fun s : Finset V => s ∈ K.faces), (-1 : ℤ) ^ (s.card - 1)

/-- The number of facets of a finite simplicial complex. -/
noncomputable def numFacets {V : Type*} [Fintype V] (K : AbstractSimplicialComplex V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun s : Finset V => IsFacet K s)).card

theorem main :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (n f : ℕ) (V : Type) [Fintype V] (K : AbstractSimplicialComplex V),
      Fintype.card V = n → 2 ≤ f → numFacets K = f →
        |(eulerChar K : ℝ)| ≤ (n : ℝ) ^ (C * Real.log f) := by
  sorry

end OMA.S_mo_161471
