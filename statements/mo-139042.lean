import Mathlib

/-!
# Lipschitz Approximation to a PW Smooth Map

Source: https://mathoverflow.net/questions/139042 (Danny Brown, 9 August 2013)
Credit: @sobrien032

Question (MathOverflow 139042, Danny Brown, 2013). Suppose there is a triangulated smooth
manifold, `τ : |K| → M` (so that `τ` restricted to `σ` is smooth for each simplex `σ` of `K`),
and a piecewise smooth map `f : M → ℝⁿ`. Suppose further that `f` is smooth, not just piecewise
smooth, on the polyhedron of a subcomplex `L ⊂ K`. Can one approximate `f` by a smooth map `g`
which is arbitrarily close to `f` in the Lipschitz norm and satisfies `g` restricted to
`τ(|L|)` equal to `f` restricted to `τ(|L|)`? The complex `K` sits in a Euclidean space, and
that distance is the one used for the Lipschitz norm. The asker adds: for starters `M` should
be compact.

`main` states the affirmative answer.

Conventions:
* The reference request, the remarks about Hirsch, and the tag discussion are dropped: they ask
  for a citation rather than a further mathematical claim. The sentence "please feel free to add
  hypotheses as needed" is likewise not given a separate quantifier. Compactness of `M` is
  included, because the asker added it in the edit. No further restriction is imposed. The
  counterexample recorded on the question (Ryan Budney's absolute-value kink, copied by Vidit
  Nanda and accepted by the asker) lies inside this class.
* `L ⊂ K` is read as the subcomplex relation `L ≤ K` in Mathlib (`L.faces ⊆ K.faces`), not as a
  demand that the inclusion be proper. A triangulation is a homeomorphism `τ` from the underlying
  polyhedron `K.space`, with the subspace topology of the ambient real normed space, onto `M`,
  smooth on each closed simplex. "Euclidean space" is read as a real normed space: only its
  metric is used. The target `ℝⁿ` is `EuclideanSpace ℝ (Fin n)`.
* Smoothness on a closed simplex means the map extends to a `C^∞` map of the ambient normed
  space along the convex hull (`ContMDiffOn`). That is the usual notion of a smooth map of a
  closed simplex, and it matches smoothness in the affine span. Piecewise smoothness of `f` is
  this condition for `f ∘ τ` on every face of `K`. Smoothness of `f` on `τ(|L|)` is
  `ContMDiffOn` on that subset of `M`.
* Manifolds may have boundary (`ModelWithCorners`). The interval in the posted counterexample
  is a manifold with boundary, and the asker accepted that counterexample.
* The Lipschitz norm of a map on `|K|` uses the ambient distance. `g` is within `ε` of `f` when
  both the supremum norm and the Lipschitz constant of `(g - f) ∘ τ` are at most `ε`
  (`LipschitzWith`). For a positive tolerance, being able to make this bound arbitrarily small
  is the same as making `‖·‖_∞ + Lip` arbitrarily small. `Real.toNNReal` is applied only to the
  positive tolerance `ε`.
* The parenthetical offer to assume that `|L|` is a submanifold is not added as a hypothesis.
  The witness polyhedron is a compact interval.
* The carrier types are in `Type` (universe 0), the universe of Euclidean spaces and of the
  manifolds in the question.
-/

open scoped Manifold ContDiff

namespace OMA.S_mo_139042

/-- A map from the polyhedron is smooth along a subset of the ambient space when it agrees there
with a `C^∞` map of the ambient normed space. -/
def SmoothAlong
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {H : Type*} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ EM H)
    {K : Geometry.SimplicialComplex ℝ E}
    (φ : ↥K.space → M) (s : Set E) : Prop :=
  ∃ ψ : E → M, ContMDiffOn 𝓘(ℝ, E) I ∞ ψ s ∧
    ∀ x, ∀ (_hx : x ∈ s), ∀ hxK : x ∈ K.space, ψ x = φ ⟨x, hxK⟩

/-- Simplexwise smoothness: smooth along the convex hull of every face. -/
def SimplexwiseSmooth
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {H : Type*} [TopologicalSpace H]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
    (I : ModelWithCorners ℝ EM H)
    (K : Geometry.SimplicialComplex ℝ E)
    (φ : ↥K.space → M) : Prop :=
  ∀ s : Finset E, s ∈ K.faces → SmoothAlong I φ (convexHull ℝ (s : Set E))

/-- Closeness in the Lipschitz norm on the polyhedron: both the Lipschitz constant and the
supremum norm of the difference are at most `ε`, measured with the ambient distance. -/
def LipschitzNormClose
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Type*} [NormedAddCommGroup F]
    {K : Geometry.SimplicialComplex ℝ E}
    (φ ψ : ↥K.space → F) (ε : ℝ) : Prop :=
  LipschitzWith (Real.toNNReal ε) (fun x => φ x - ψ x) ∧ ∀ x, ‖φ x - ψ x‖ ≤ ε

/-- A piecewise smooth real map on a compact triangulated smooth manifold, already smooth on the
polyhedron of a subcomplex, can be approximated arbitrarily closely in the Lipschitz norm by a
smooth map that agrees with it on that polyhedron. -/
theorem main :
    ∀ (n : ℕ)
      (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
      (K L : Geometry.SimplicialComplex ℝ E)
      (hLK : L ≤ K) (hKfin : K.faces.Finite)
      (EM : Type) [NormedAddCommGroup EM] [NormedSpace ℝ EM]
      (H : Type) [TopologicalSpace H]
      (I : ModelWithCorners ℝ EM H)
      (M : Type) [TopologicalSpace M] [ChartedSpace H M]
      [IsManifold I ∞ M] [CompactSpace M]
      (τ : ↥K.space ≃ₜ M)
      (hτ : SimplexwiseSmooth I K τ)
      (f : M → EuclideanSpace ℝ (Fin n))
      (hfPiece : SimplexwiseSmooth (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) K (fun x => f (τ x)))
      (hfSub : ContMDiffOn I (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ f
        (τ '' {x : ↥K.space | (x : E) ∈ L.space}))
      (ε : ℝ) (hε : 0 < ε),
      ∃ g : M → EuclideanSpace ℝ (Fin n),
        ContMDiff I (𝓘(ℝ, EuclideanSpace ℝ (Fin n))) ∞ g ∧
          Set.EqOn g f (τ '' {x : ↥K.space | (x : E) ∈ L.space}) ∧
            LipschitzNormClose (fun x => g (τ x)) (fun x => f (τ x)) ε := by
  sorry

end OMA.S_mo_139042
