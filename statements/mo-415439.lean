import Mathlib

/-!
# Limits, exponentials and size in the classical homotopy theory of all spaces

Source: https://mathoverflow.net/questions/415439 (revised Questions 2–4).
Credit: @nixhound

We use ordinary continuous maps and ordinary homotopies on all spaces. The
full subcategory of CW homotopy types models the source of the embedding in
Question 2. Closure under homotopy pullbacks and the terminal object gives
finite limits, including the finite products asked for in the source.
See Milnor, *On spaces having the homotopy type of a CW-complex*, Proposition 3,
and Mather, *Pull-backs in homotopy theory*, Lemma 36.

Question 3 asks for homotopy-coherent exponentials. Its evaluation map must
induce a weak equivalence on each mapping simplicial set (Low, arXiv:2610.20428,
Theorem 2.2).
-/

open CategoryTheory CategoryTheory.Limits

namespace OMA.S_mo_415439

universe u

/-- A space has CW homotopy type if it is ordinarily homotopy equivalent to
a Hausdorff space equipped with a CW structure. The original space may have
arbitrary topology. -/
def HasCWType (X : Type u) [TopologicalSpace X] : Prop :=
  ∃ K : TopCat.{u}, T2Space K ∧ Nonempty (Topology.CWComplex (Set.univ : Set K)) ∧
    Nonempty (ContinuousMap.HomotopyEquiv X K)

/-- The mapping-path model of the homotopy pullback uses the ordinary
compact-open topology on paths and the ordinary product and subspace topologies. -/
def HomotopyPullback {A B C : TopCat.{u}} (f : A ⟶ C) (g : B ⟶ C) :=
  {z : (A × B) × ContinuousMap unitInterval C //
    z.2 0 = f z.1.1 ∧ z.2 1 = g z.1.2}

instance {A B C : TopCat.{u}} (f : A ⟶ C) (g : B ⟶ C) :
    TopologicalSpace (HomotopyPullback f g) :=
  inferInstanceAs (TopologicalSpace (Subtype _))

/-- The embedding of homotopy types preserves finite limits precisely when
its essential image contains the terminal space and is closed under homotopy
pullbacks. Binary products arise by taking C to be the one-point space. -/
def PreservesFiniteLimits : Prop :=
  HasCWType (ULift.{u} Unit) ∧
    ∀ (A B C : TopCat.{u}) (f : A ⟶ C) (g : B ⟶ C),
      HasCWType A → HasCWType B → HasCWType C → HasCWType (HomotopyPullback f g)

/-- In degree n the mapping simplicial set is the continuous maps
from the product of the standard topological n-simplex with X to Y. -/
noncomputable def mapping (X Y : TopCat.{u}) : SSet.{u} where
  obj n := C((SimplexCategory.toTop₀.obj n.unop) × X, Y)
  map f := TypeCat.ofHom (fun g => g.comp
    ((SimplexCategory.toTop₀.map f.unop).hom.prodMap (ContinuousMap.id X)))
  map_id n := by
    ext g p
    change g ((SimplexCategory.toTop₀.map (𝟙 n.unop)) p.1, p.2) = g p
    rw [SimplexCategory.toTop₀.map_id]
    rfl
  map_comp f g := by
    ext h p
    change h ((SimplexCategory.toTop₀.map (g.unop ≫ f.unop)) p.1, p.2) =
      h ((SimplexCategory.toTop₀.map f.unop) ((SimplexCategory.toTop₀.map g.unop) p.1), p.2)
    rw [SimplexCategory.toTop₀.map_comp]
    rfl

/-- Homotopy invertibility of a specific continuous map. -/
def homotopyInvertible {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X,Y)) : Prop :=
  ∃ e : ContinuousMap.HomotopyEquiv X Y, e.toFun = f

/-- This tests weak equivalence of a simplicial map: geometric realizations
are CW complexes, so Whitehead's theorem allows ordinary homotopy equivalence. -/
def realizesEquivalence {A B : SSet.{u}} (f : A ⟶ B) : Prop :=
  homotopyInvertible (SSet.toTop.map f).hom

/-- Evaluation, including the independent T coordinate, in every degree. -/
noncomputable def exponentialComparison {T Y E : TopCat.{u}} (ev : C(E × T, Y)) (X : TopCat.{u}) :
    mapping X E ⟶ mapping (TopCat.of (X × T)) Y where
  app n := TypeCat.ofHom (fun (g : C((SimplexCategory.toTop₀.obj n.unop) × X, E)) =>
    (⟨fun p => ev (g (p.1, p.2.1), p.2.2), by fun_prop⟩ :
      C((SimplexCategory.toTop₀.obj n.unop) × (X × T), Y)))
  naturality _ _ _ := by ext; rfl

/-- The weak exponential has its specified evaluation map and it represents
the desired mapping simplicial set for every test space X. -/
def exponentialProperty : Prop :=
  ∀ T Y : TopCat.{u}, ∃ (E : TopCat.{u}) (ev : C(E × T, Y)),
    ∀ X : TopCat.{u}, realizesEquivalence (exponentialComparison ev X)

/-- Postcomposition makes the enriched mapping space functorial in its target. -/
noncomputable def mappingFunctor (X : TopCat.{u}) : TopCat.{u} ⥤ SSet.{u} where
  obj Y := mapping X Y
  map f := { app := fun _ => TypeCat.ofHom (fun g => f.hom.comp g) }

/-- A small dense family detects equivalences. Conversely, in the presence of
the rank clause below, a small conservative family generates a small dense
subcategory. Choose a common regular κ for its members and close under
κ-small colimits. For each Y the category of these objects over Y is κ-filtered.
By κ-compactness and the presheaf co-Yoneda formula the evaluation from its
colimit to Y induces equivalences on all the original probes. Conservativity
makes evaluation an equivalence. This also exhibits accessibility, hence
presentability since the category has small colimits. -/
def NoSmallConservativeFamily : Prop :=
  ∀ (ι : Type u) (G : ι → TopCat.{u}), ∃ (X Y : TopCat.{u}) (f : X ⟶ Y),
    ¬ homotopyInvertible f.hom ∧ ∀ i, realizesEquivalence ((mappingFunctor (G i)).map f)

namespace DirectedBar

variable {P : Type u} [PartialOrder P] (D : P ⥤ TopCat.{u})

/-- In the nondegenerate bar a cell is indexed by a finite strict chain.
Its factors carry the ordinary product topology, and the total space carries
the disjoint union topology over all chains and dimensions. -/
abbrev Pieces :=
  Σ n : ℕ, Σ c : Fin (n + 1) ↪o P, D.obj (c 0) × stdSimplex ℝ (Fin (n + 1))

/-- Gluing a face omits vertices and transports the initial label if needed. -/
inductive Face : Pieces D → Pieces D → Prop where
  | glue {n m : ℕ} (c : Fin (n + 1) ↪o P) (f : Fin (m + 1) ↪o Fin (n + 1))
      (x : D.obj (c 0)) (t : stdSimplex ℝ (Fin (m + 1))) :
      Face ⟨n, c, x, stdSimplex.map f t⟩
        ⟨m, f.trans c, D.map (homOfLE (c.monotone (Fin.zero_le (f 0)))) x, t⟩

/-- Ordinary quotient topology on the bar construction. -/
abbrev Bar := Quot (Face D)

/-- The lower-subposet bar embedded in the full bar. Inclusions of such
subrealizations are closed embeddings by the relative skeletal construction. -/
def lowerBar (p : P) : Set (Bar D) :=
  {y | ∃ (n : ℕ) (c : Fin (n + 1) ↪o P) (x : D.obj (c 0))
    (t : stdSimplex ℝ (Fin (n + 1))),
    (∀ i, c i ≤ p) ∧ Quot.mk (Face D) ⟨n, c, x, t⟩ = y}

noncomputable def lowerDiagram : P ⥤ TopCat.{u} where
  obj p := TopCat.of (lowerBar D p)
  map f := TopCat.ofHom ⟨Set.inclusion (by
    rintro _ ⟨n, c, x, t, hc, hpt⟩
    exact ⟨n, c, x, t, fun i => (hc i).trans (leOfHom f), hpt⟩), by fun_prop⟩

/-- The compatible inclusions of lower bars into the full bar. -/
noncomputable def inclusionCone : Cocone (lowerDiagram D) where
  pt := TopCat.of (Bar D)
  ι := { app := fun _ => TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩ }

/-- The augmented lower bar over p is homotopy equivalent to D(p) because
p is terminal in that subposet. The lower bars give a strict diagram whose
inclusions into the full bar represent the homotopy-colimit cocone. -/
noncomputable def comparison (X : TopCat.{u}) :
    colimit (lowerDiagram D ⋙ mappingFunctor X) ⟶
      mapping X (TopCat.of (Bar D)) :=
  colimit.desc _ ((mappingFunctor X).mapCocone (inclusionCone D))

end DirectedBar

/-- Each fixed space admits a rank if its mapping-space functor preserves all
κ-filtered colimits for some regular κ. To test these colimits one may pass
to a cofinal κ-directed poset (HTT 5.3.1.18) and rectify the diagram
(Lenz, *Homotopy (pre)derivators of cofibration categories and quasicategories*,
Theorem 3.33). The lower bar comparison represents the canonical map. -/
def HasRank (X : TopCat.{u}) : Prop :=
  ∃ (κ : Cardinal.{u}) (hκ : κ.IsRegular),
    letI : Fact κ.IsRegular := ⟨hκ⟩
    ∀ (P : Type u) [PartialOrder P] [IsCardinalFiltered P κ] (D : P ⥤ TopCat.{u}),
      realizesEquivalence (DirectedBar.comparison D X)

/-- The revised source asks which limits the embedding preserves (specifically
finite products), whether homotopy exponentials exist, and why small dense
generation and local presentability fail, including whether any object lacks
a rank. These are the finite-limit, exponential, small-generator and rank
answers in the classical homotopy theory of all spaces. -/
theorem main : PreservesFiniteLimits.{u} ∧ exponentialProperty.{u} ∧
    NoSmallConservativeFamily.{u} ∧ ∀ X : TopCat.{u}, HasRank X := by
  sorry

end OMA.S_mo_415439
