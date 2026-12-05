import Mathlib

/-!
# Is the presheaf of smooth functions on a manifold ind-representable?

Source: https://mathoverflow.net/questions/220406 (user81223, 2015-10-08; CC BY-SA).
Credit: @Toolbloxindex

For an arbitrary object $M$ of the stated category of smooth manifolds and smooth maps, the
question is “Is the presheaf $S \mapsto C^\infty(S \times M,\mathbb{R})$ on $\mathrm{Man}$ isomorphic to a filtered direct limit of representable functors?”

Conventions: Each object has a dimension in `ℕ` and a `ChartedSpace` modelled on
`EuclideanSpace ℝ (Fin dim)`. The model with corners is the boundaryless `𝓡 dim`, and the real
line uses `𝓘(ℝ, ℝ)`. The regularity `∞` means smooth in `IsManifold` and `ContMDiffMap`.
`T2Space` and `SecondCountableTopology` impose the stated separation and countability conditions.
Compactness, connectedness and nonemptiness are unrestricted. Carriers and presheaf values live
in `Type`. Second countability and Hausdorffness allow representatives on subsets of a space of
binary sequences. The presheaf uses the product charted space and pulls back by
$f \times \mathrm{id}_M$ on arrows. Mathlib's `IsIndObject` asks for a small filtered diagram of
manifolds whose Yoneda image has the given presheaf as a colimit.

Not stated here: The separate answer suggested in dimension zero, the proposed strategy involving
an infinite-dimensional manifold, or the observations in the comments.
-/

open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff

noncomputable section

namespace OMA.S_mo_220406

/-- A finite-dimensional second countable Hausdorff smooth real manifold without boundary. -/
structure Man where
  dim : ℕ
  carrier : Type
  [topology : TopologicalSpace carrier]
  [hausdorff : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [charts : ChartedSpace (EuclideanSpace ℝ (Fin dim)) carrier]
  [smooth : IsManifold (𝓡 dim) ∞ carrier]

/-- The topology stored in a manifold object. -/
instance (M : Man) : TopologicalSpace M.carrier := M.topology

/-- The real Euclidean charts stored in a manifold object. -/
instance (M : Man) : ChartedSpace (EuclideanSpace ℝ (Fin M.dim)) M.carrier := M.charts

/-- Morphisms of manifolds are smooth maps. -/
instance : Category.{0} Man where
  Hom X Y := ContMDiffMap (𝓡 X.dim) (𝓡 Y.dim) X.carrier Y.carrier ∞
  id _ := ContMDiffMap.id
  comp f g := g.comp f
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

/-- The smooth real-valued functions on the product of two manifolds. -/
def SmoothFamily (S M : Man) : Type :=
  ContMDiffMap ((𝓡 S.dim).prod (𝓡 M.dim)) 𝓘(ℝ, ℝ) (S.carrier × M.carrier) ℝ ∞

/-- Pull a family back along a smooth map in the first factor. -/
def pullback {S T : Man} (M : Man) (f : S ⟶ T) (q : SmoothFamily T M) : SmoothFamily S M :=
  ⟨q.val ∘ Prod.map f.val id,
    q.property.comp (f.property.prodMap contMDiff_id)⟩

/-- The presheaf of smooth families of real-valued functions on a fixed manifold. -/
def smoothPresheaf (M : Man) : Manᵒᵖ ⥤ Type where
  obj S := SmoothFamily S.unop M
  map f := TypeCat.ofHom (pullback M f.unop)
  map_id _ := rfl
  map_comp _ _ := rfl

theorem main : ∀ M : Man, IsIndObject (smoothPresheaf M) := by
  sorry

end OMA.S_mo_220406
