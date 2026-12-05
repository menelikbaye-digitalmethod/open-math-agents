import Mathlib

/-!
# Is a concretely reflective full concrete subcategory necessarily finally dense?

Source: https://mathoverflow.net/questions/194609
Credit: @xor2k

The question (MathOverflow 194609) reads (formulas transcribed to plain text):
  On p.371 of 'The Joy of Cats [http://katmat.math.uni-bremen.de/acc/]', by J.Adamek H.Herrlich
  and G.E.Strecker:
  Proposition 21.32
  If a topological category (A,U) is a finally dense full concrete subcategory of (B,V), then
  (A,U) is concretely reflective in (B,V).
  Is a concretely reflective full concrete subcategory necessarily finally dense?
  Added: By request I recall the definitions involved. A concrete category (A,U) (over the
  category X) is a category A together with a faithful functor U : A -> X. A concrete category
  (A,U) is a concrete subcategory of (B,V) if A is a subcategory of B and U = V o E where
  E : A -> B is the inclusion. A concrete category (A,U) is topological if every U-structured
  source (X -> U A_i)_{i in I} has a unique U-initial lift (A -> A_i)_{i in I} (equivalently,
  every U-structured sink has a unique U-final lift). A concrete subcategory (A,U) of (B,V) is
  concretely reflective in (B,V) if for each B-object there is an identity-carried A-reflection
  arrow. A full concrete subcategory (A,U) is finally dense in (B,V) iff for each object B in B
  there is a V-final sink (f_i : A_i -> B)_{i in I} in B with all A_i in A (in particular, every
  U-initial source is V-initial). I guess this should cover about everything.

What is stated: `main` is the assertion that the answer is yes, for every concrete category
`(B, V)` over every base category `X` and every full concrete subcategory: if the subcategory is
concretely reflective in `(B, V)`, then it is finally dense in `(B, V)`. The assertion is false
(the expected answer to the question is no), so the proof file is a disproof.

How the notions of the question are written (definitions of the book, as recalled in the post):
* A concrete category over `X` is a category `B` with a faithful functor `V : B ⥤ X`. Both `B`
  and `X` are categories of one universe `u` with a large class of objects and small hom-sets
  (`Type (u + 1)` and `Category.{u}`), as in the book, where the objects form a class and the
  morphisms between two objects form a set. `main` is stated for every universe `u`.
* A full concrete subcategory `(A, U)` of `(B, V)` is given by its class of objects, a predicate
  `P : ObjectProperty B`; its morphisms are all `B`-morphisms between its objects and `U` is the
  restriction of `V`, so neither needs to be mentioned. `P` is not assumed closed under
  isomorphism (the book does not assume it either).
* `IsReflectionArrow P r`: `r : b ⟶ a` is an `A`-reflection arrow for `b` (the usual notion, as
  in the book): `a` is in `A`, and every morphism `f : b ⟶ a'` into an object of `A` factors as
  `r ≫ f' = f` for exactly one `f' : a ⟶ a'`.
* `IdentityCarried V r`: `V` sends `r` to an identity morphism of `X`, literally: the objects
  `V.obj b` and `V.obj a` are equal and `V.map r` is the identity under this equality
  (`eqToHom`). The weaker requirement that `V.map r` be an isomorphism is NOT used; it would
  make the hypothesis of `main` weaker and `main` stronger, so the literal form is the reading
  that is hardest to refute.
* `ConcretelyReflective V P`: every object of `B` has an identity-carried `A`-reflection arrow
  (as recalled in the post).
* `IsFinalSink V f`: the sink `(f i : a i ⟶ b)` is `V`-final (the notion of the book): an
  `X`-morphism `g : V.obj b ⟶ V.obj c` is a `B`-morphism whenever all composites
  `V.map (f i) ≫ g` are `B`-morphisms. Here, as in the book, an `X`-morphism
  `g : V.obj b ⟶ V.obj c` is a `B`-morphism when `g = V.map h` for some `h : b ⟶ c` (such an `h`
  is unique because `V` is faithful).
* `FinallyDense V P`: every object of `B` is the codomain of a `V`-final sink whose domains all
  lie in `A` (as recalled in the post). The sink is indexed by an arbitrary class, here a
  type `ι : Type (u + 1)`, which is as large as the class of objects and may be empty.

Reading choices:
* The sentence asked does not repeat the hypothesis of Proposition 21.32 that `(A, U)` is a
  topological category, and `main` does not assume it. (The subcategory that refutes `main`,
  the indiscrete spaces inside the topological spaces over the category of sets, is itself a
  topological category, since every set carries exactly one indiscrete topology; so the answer is
  no also for the exact converse of Proposition 21.32. That stronger fact is not part of the
  formal statement.)
* The parenthetical remarks of the post about topological categories and about initial sources
  are not part of the claim and are not stated.

The data dump used (April 2024) shows no answer on the page; later answers and edits were not
seen.
-/

namespace OMA.S_mo_194609

open CategoryTheory

universe u

variable {B : Type (u + 1)} [Category.{u} B] {X : Type (u + 1)} [Category.{u} X]

/-- `r : b ⟶ a` is a reflection arrow for `b` into the full subcategory of `B` on the objects
with property `P`: `a` has property `P`, and every morphism from `b` into an object with
property `P` factors uniquely through `r`. -/
def IsReflectionArrow (P : ObjectProperty B) {b a : B} (r : b ⟶ a) : Prop :=
  P a ∧ ∀ a' : B, P a' → ∀ f : b ⟶ a', ∃! f' : a ⟶ a', r ≫ f' = f

/-- The morphism `r` is identity-carried: `V` sends it to an identity morphism. -/
def IdentityCarried (V : B ⥤ X) {b a : B} (r : b ⟶ a) : Prop :=
  ∃ h : V.obj b = V.obj a, V.map r = eqToHom h

/-- The full subcategory of `B` on the objects with property `P` is concretely reflective in
the concrete category `(B, V)`: every object of `B` has an identity-carried reflection arrow. -/
def ConcretelyReflective (V : B ⥤ X) (P : ObjectProperty B) : Prop :=
  ∀ b : B, ∃ (a : B) (r : b ⟶ a), IsReflectionArrow P r ∧ IdentityCarried V r

/-- The sink `(f i : a i ⟶ b)` is `V`-final: a morphism `g : V.obj b ⟶ V.obj c` of the base
category is (the image under `V` of) a morphism `b ⟶ c` as soon as every composite
`V.map (f i) ≫ g` is (the image of) a morphism `a i ⟶ c`. -/
def IsFinalSink (V : B ⥤ X) {ι : Type (u + 1)} {b : B} {a : ι → B} (f : ∀ i, a i ⟶ b) :
    Prop :=
  ∀ (c : B) (g : V.obj b ⟶ V.obj c),
    (∀ i, ∃ h : a i ⟶ c, V.map h = V.map (f i) ≫ g) → ∃ h : b ⟶ c, V.map h = g

/-- The full subcategory of `B` on the objects with property `P` is finally dense in the
concrete category `(B, V)`: every object of `B` is the codomain of a `V`-final sink all of
whose domains have property `P`. -/
def FinallyDense (V : B ⥤ X) (P : ObjectProperty B) : Prop :=
  ∀ b : B, ∃ (ι : Type (u + 1)) (a : ι → B) (f : ∀ i, a i ⟶ b),
    (∀ i, P (a i)) ∧ IsFinalSink V f

/-- The assertion that the answer is yes: in every concrete category `(B, V)` over every base
category `X`, every concretely reflective full concrete subcategory is finally dense. (This is
false; see the proof file.) -/
theorem main : ∀ (B : Type (u + 1)) [Category.{u} B] (X : Type (u + 1)) [Category.{u} X]
    (V : B ⥤ X) [V.Faithful] (P : ObjectProperty B),
    ConcretelyReflective V P → FinallyDense V P := by
  sorry

end OMA.S_mo_194609
