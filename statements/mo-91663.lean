import Mathlib

/-!
# good covers and simplicial maps

Source: https://mathoverflow.net/questions/91663 (Ulrich Pennig, 19 March 2012)
Credit: @sobrien032

“I keep reading that any continuous map
$$
f \colon |U_{\bullet}| \to |Z_{\bullet}|
$$
is homotopic to a simplicial one (e.g. in the sketched proof of theorem 4.5 here
(http://arxiv.org/abs/math/0306027)).”

`main` states that every such map is homotopic to the realization of a map of simplicial spaces
from the same cover's Čech nerve.

* An indexed good cover is a covering family of contractible open sets. For every nonempty finite
  set of indices the intersection is empty or contractible. Repeated indices leave intersections
  unchanged. There is no finiteness hypothesis on the covering family.
* We use paracompact Hausdorff spaces, the usual paracompactness convention in this setting.
* The simplicial space induced by the cover is its Čech nerve. Its degree-`n` space is the
  topological disjoint union of the intersections for all ordered tuples of `n + 1` indices,
  with repetitions allowed. A simplex operator acts by precomposition on the tuple.
* A simplicial space is a functor from the opposite of the simplex category into topological
  spaces. Its ordinary geometric realization has the quotient topology on the disjoint union
  of the products of each level with its real standard simplex, identifying the two actions of
  every simplex operator. A simplicial map is a natural transformation, and its realization
  uses the same simplex coordinates.
* The quantifiers range over spaces, cover indices and simplicial spaces in one arbitrary
  ambient universe. Homotopy is ordinary continuous homotopy.
* The requests for a reference and a proof are bibliographic and methodological questions.
  The replacement-cover assertion mentioned in the discussion is a different claim.
-/

namespace OMA.S_mo_91663

open CategoryTheory Simplicial

universe u

/-- Intersect the members with indices in a nonempty finite set of labels. -/
def FiniteIntersection {X ι : Type u} (U : ι → Set X) (s : Finset ι) : Set X :=
  {x | ∀ i ∈ s, x ∈ U i}

/-- The covering and contractibility conditions on the indexed family. -/
structure IsGoodCover {X ι : Type u} [TopologicalSpace X] (U : ι → Set X) : Prop where
  isOpen : ∀ i, IsOpen (U i)
  covers : ∀ x, ∃ i, x ∈ U i
  contractible : ∀ i, ContractibleSpace (U i)
  finiteIntersection : ∀ s : Finset ι, s.Nonempty →
    FiniteIntersection U s = ∅ ∨ ContractibleSpace (FiniteIntersection U s)

/-- The disjoint union of the intersections indexed by tuples in a fixed degree. -/
abbrev CechLevel {X ι : Type u} (U : ι → Set X) (n : SimplexCategory) :=
  Σ i : Fin (n.len + 1) → ι, {x : X // ∀ j, x ∈ U (i j)}

/-- The Čech simplicial space of a family of subsets, with the subspace topologies. -/
def Cech {X ι : Type u} [TopologicalSpace X] (U : ι → Set X) :
    SimplicialObject TopCat.{u} where
  obj n := TopCat.of (CechLevel U n.unop)
  map f := TopCat.ofHom
    ⟨Sigma.map (fun i ↦ i ∘ f.unop)
      (fun i (x : {x : X // ∀ j, x ∈ U (i j)}) ↦
        (⟨x.1, fun j ↦ x.2 (f.unop j)⟩ : {x : X // ∀ j, x ∈ U (i (f.unop j))})),
      continuous_sigma_map.mpr (fun _ ↦ continuous_subtype_val.subtype_mk _)⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The disjoint union of the simplex products before imposing realization identifications. -/
abbrev Cells (Z : SimplicialObject TopCat.{u}) :=
  Σ n : SimplexCategory, (Z.obj (Opposite.op n) : Type u) × stdSimplex ℝ (Fin (n.len + 1))

/-- The relation identifying the two actions of a simplex operator. -/
inductive RealizationRel (Z : SimplicialObject TopCat.{u}) : Cells Z → Cells Z → Prop where
  | operatorRelation : ∀ {m n : SimplexCategory} (f : m ⟶ n) (z : Z.obj (Opposite.op n))
      (t : stdSimplex ℝ (Fin (m.len + 1))),
      RealizationRel Z ⟨m, Z.map f.op z, t⟩ ⟨n, z, stdSimplex.map f t⟩

/-- Ordinary geometric realization with the quotient topology. -/
abbrev Realization (Z : SimplicialObject TopCat.{u}) :=
  Quot (RealizationRel Z)

/-- The continuous map on realizations induced by a simplicial map. -/
noncomputable def realizeMap {Y Z : SimplicialObject TopCat.{u}} (g : Y ⟶ Z) :
    C(Realization Y, Realization Z) := by
  let mapCell : Cells Y → Realization Z :=
    fun p ↦ Quot.mk _ ⟨p.1, g.app (Opposite.op p.1) p.2.1, p.2.2⟩
  have hr : ∀ a b, RealizationRel Y a b → mapCell a = mapCell b := by
    intro _ _ h
    cases h with
    | operatorRelation f z t =>
      have e := congrArg (fun k : Y.obj _ ⟶ Z.obj _ ↦ k z) (g.naturality f.op)
      change g.app _ (Y.map f.op z) = Z.map f.op (g.app _ z) at e
      change Quot.mk (RealizationRel Z) ⟨_, g.app _ (Y.map f.op z), t⟩ =
        Quot.mk (RealizationRel Z) ⟨_, g.app _ z, stdSimplex.map f t⟩
      rw [e]
      exact Quot.sound (RealizationRel.operatorRelation f (g.app _ z) t)
  exact ⟨Quot.lift mapCell hr, continuous_quot_lift hr
    (continuous_quot_mk.comp (continuous_sigma_iff.mpr fun n ↦ continuous_sigmaMk.comp
      (((g.app (Opposite.op n)).hom.continuous.comp continuous_fst).prodMk continuous_snd)))⟩

theorem main : ∀ (X ι : Type u) [TopologicalSpace X] [ParacompactSpace X] [T2Space X]
    (U : ι → Set X), IsGoodCover U →
    ∀ (Z : SimplicialObject TopCat.{u}) (f : C(Realization (Cech U), Realization Z)),
      ∃ g : Cech U ⟶ Z, f.Homotopic (realizeMap g) := by
  sorry

end OMA.S_mo_91663
