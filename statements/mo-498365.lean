import Mathlib

/-!
# Almost complex submanifolds of a complex structure on S^6

Source: https://mathoverflow.net/questions/498365
-- Credit: @max-otc

Question (Mashior): suppose that `S^6` admits a complex structure. Is there necessarily an
almost complex submanifold of `S^6` of dimension `2` or `4`? Here an almost complex submanifold
is a submanifold whose tangent space at every point is preserved by the complex structure
`J` of the ambient manifold.

Claim formalised as `main`: for every (integrable) complex structure on `S^6`, there is an
almost complex submanifold of real dimension `2` or `4`.

Conventions:
* `S^6` is the unit sphere in `EuclideanSpace ℝ (Fin 7)`, with its standard smooth structure.
* A complex structure is a holomorphic atlas, given by a family of local parametrisations
  `ψ a : U a → S^6`, where `U a ⊆ ℂ^3` is open and `ψ a` is a smooth injective immersion.
  The images cover `S^6` and the transition maps are holomorphic. Hence the atlas is compatible
  with the standard smooth structure, and its complex structure `J` is integrable.
* An almost complex submanifold of dimension `d` is a nonempty smooth embedded submanifold `N`
  of `S^6` of real dimension `d`. In every chart it is locally the regular zero set of a smooth
  map `G` to `ℝ^(6-d)`, and the tangent space `ker (dG)` is invariant under multiplication
  by `i`, which is `J` in the chart.
* Submanifolds are taken to be closed (equivalently compact) subsets. Without this,
  small local complex discs would make the question trivial.
-/

open scoped ContDiff

namespace OMA.S_mo_498365

/-- The ambient Euclidean space `ℝ^7`. -/
abbrev E7 : Type := EuclideanSpace ℝ (Fin 7)

/-- `ℂ^3`, the model space of the complex structure. -/
abbrev C3 : Type := EuclideanSpace ℂ (Fin 3)

/-- The round sphere `S^6 ⊆ ℝ^7`. -/
def sphere6 : Set E7 := {x | ‖x‖ = 1}

/-- A holomorphic atlas (complex structure) on `S^6` compatible with the standard smooth
structure, given by local parametrisations `ψ a : U a → S^6`. -/
structure IsComplexAtlas (ι : Type) (U : ι → Set C3) (ψ : ι → C3 → E7) : Prop where
  open_dom : ∀ a, IsOpen (U a)
  maps_to : ∀ a, ∀ z ∈ U a, ψ a z ∈ sphere6
  smooth : ∀ a, ContDiffOn ℝ ∞ (ψ a) (U a)
  inj : ∀ a, Set.InjOn (ψ a) (U a)
  immersion : ∀ a, ∀ z ∈ U a, Function.Injective (fderiv ℝ (ψ a) z)
  cover : ∀ x ∈ sphere6, ∃ a, ∃ z ∈ U a, ψ a z = x
  holomorphic_transition : ∀ a b,
    DifferentiableOn ℂ (fun z => Function.invFunOn (ψ b) (U b) (ψ a z))
      {z | z ∈ U a ∧ ψ a z ∈ ψ b '' U b}

/-- `N` is a nonempty closed embedded submanifold of `S^6` of real dimension `d` whose tangent
spaces are preserved by the complex structure. -/
def IsAlmostComplexSubmanifold {ι : Type} (U : ι → Set C3) (ψ : ι → C3 → E7)
    (N : Set E7) (d : ℕ) : Prop :=
  N.Nonempty ∧ N ⊆ sphere6 ∧ IsClosed N ∧
  ∀ a, ∀ z ∈ U a, ψ a z ∈ N →
    ∃ V ∈ nhds z, ∃ G : C3 → EuclideanSpace ℝ (Fin (6 - d)),
      V ⊆ U a ∧ ContDiff ℝ ∞ G ∧
      (∀ w ∈ V, ψ a w ∈ N ↔ G w = 0) ∧
      ∀ w ∈ V, ψ a w ∈ N →
        Function.Surjective (fderiv ℝ G w) ∧
        ∀ v : C3, fderiv ℝ G w v = 0 → fderiv ℝ G w (Complex.I • v) = 0

theorem main :
    ∀ (ι : Type) (U : ι → Set C3) (ψ : ι → C3 → E7),
      IsComplexAtlas ι U ψ →
      ∃ (N : Set E7) (d : ℕ), (d = 2 ∨ d = 4) ∧ IsAlmostComplexSubmanifold U ψ N d := by
  sorry

end OMA.S_mo_498365
