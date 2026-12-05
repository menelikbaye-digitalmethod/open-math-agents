import Mathlib

/-!
# Ext group in representation theory

Homa81 asked this question at https://mathoverflow.net/questions/277378.

For a representation of a finite acyclic quiver over a commutative Noetherian ring,
suppose its Ext groups into the regular representation vanish in every positive
degree. The question asks whether they still vanish after zeroing a source vertex
and its outgoing maps.

The first sentence is read with `Q` as the name of the quiver, as in its
source-vertex clause. Finiteness means finitely many vertices and arrows,
acyclicity means each closed directed path has length zero, and a source has no
incoming arrows. The second sentence uses representations of `Q` over `R`.
These are covariant functors from the path category to the category of
`R`-modules, with arbitrary vertex modules.

In the third sentence, a zero vertex module is expressed by `IsZero`. Away
from the source the vertex objects are equal, and equality of arrow maps uses
the identifications from those vertex equalities. The source condition ensures
that every arrow starting away from the source also ends away from it.

In the last sentence, the target `RQ` is the regular left path-algebra module
viewed as a representation. At each vertex its basis consists of all paths
ending there, including the trivial path, and an arrow acts by appending that
arrow. The code takes the coproduct of the free modules on paths from each
starting vertex. Ext is taken in the same representation category, and
vanishing means the Ext group is a subsingleton in each strictly positive
degree.

Not stated here: the semisimple case discussed in the comments and answer is
already a special case of the implication in the question.

Numerical controls compared the path-basis sizes with direct counts on a single
vertex, one arrow, two parallel arrows, a three-vertex chain, and a fork. For
these quivers the Ext-one Hom differential into the regular representation
was tested for surjectivity before and after zeroing a source. Of 1329
representations over the two-element field with vertex dimensions at most two,
all 157 with a surjective original differential still had one after zeroing.
Over the integers modulo four the same held for all 24 qualifying
representations out of 86 with free vertex modules of rank at most one.
Surjectivity over the latter ring was tested by reduction modulo two.
-/

namespace OMA.S_mo_277378

open CategoryTheory CategoryTheory.Limits

universe u v r m

abbrev QuiverRepresentation (R : Type r) [Ring R] (V : Type u) [Quiver.{v} V] :=
  Paths V ⥤ ModuleCat.{max u v r m} R

/-- The free module functor with separate universes for coefficients and generators. -/
noncomputable def freeModule (R : Type r) [Ring R] :
    Type m ⥤ ModuleCat.{max r m} R where
  obj A := ModuleCat.of R (A →₀ R)
  map {_ _} f := ModuleCat.ofHom (Finsupp.lmapDomain R R (f : _ → _))

/-- The representation of the regular left module over the path algebra. -/
noncomputable def regularRepresentation (R : Type r) [Ring R] (V : Type u) [Quiver.{v} V] :
    QuiverRepresentation.{u, v, r, m} R V :=
  ∐ fun s : Paths V => (uliftCoyoneda.{m}.obj (Opposite.op s)) ⋙ freeModule.{r, max m u v} R

def PositiveExtVanishes {R : Type r} [Ring R] {V : Type u} [Quiver.{v} V]
    (X Y : QuiverRepresentation.{u, v, r, m} R V) : Prop :=
  letI := HasExt.standard (QuiverRepresentation.{u, v, r, m} R V)
  ∀ n : ℕ, 0 < n → Subsingleton (Abelian.Ext X Y n)

def IsSource {V : Type u} [Quiver.{v} V] (s : V) : Prop :=
  ∀ w : V, IsEmpty (w ⟶ s)

/-- Vertex and arrow equalities for the part of the quiver away from the source. -/
def AgreesOffSource {R : Type r} [Ring R] {V : Type u} [Quiver.{v} V] {s : V}
    (hs : IsSource s) (X X' : QuiverRepresentation.{u, v, r, m} R V) : Prop :=
  ∃ h : ∀ w : V, w ≠ s → X'.obj ((Paths.of V).obj w) = X.obj ((Paths.of V).obj w),
    ∀ (i j : V) (a : i ⟶ j) (hi : i ≠ s),
      X'.map ((Paths.of V).map a) ≫ eqToHom (h j (fun hj => (hs i).false (hj ▸ a))) =
        eqToHom (h i hi) ≫ X.map ((Paths.of V).map a)

theorem main :
    ∀ (V : Type u) [Quiver.{v} V] [Finite V] [∀ i j : V, Finite (i ⟶ j)],
      (∀ (w : V) (p : Quiver.Path w w), p.length = 0) →
      ∀ (s : V) (hs : IsSource s) (R : Type r) [CommRing R] [IsNoetherianRing R]
        (X X' : QuiverRepresentation.{u, v, r, m} R V),
        IsZero (X'.obj ((Paths.of V).obj s)) →
        AgreesOffSource.{u, v, r, m} hs X X' →
        PositiveExtVanishes.{u, v, r, m} X (regularRepresentation.{u, v, r, m} R V) →
          PositiveExtVanishes.{u, v, r, m} X' (regularRepresentation.{u, v, r, m} R V) := by
  sorry

end OMA.S_mo_277378

