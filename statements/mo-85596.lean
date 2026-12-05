import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.RingQuot
import Mathlib.ModelTheory.Definability
import Mathlib.Topology.Compactness.Compact

/-!
# On Grothendieck ring and semiring

Source: https://mathoverflow.net/questions/85596

For a first-order structure with a topology, the Grothendieck semiring has generators
for the definable subsets of its finite Cartesian powers. We allow an arbitrary set of
parameters, including the empty set. The relations identify definably bijective sets,
give the scissor relation for a definable subset, and encode Cartesian products.
The empty set represents zero and the nullary Cartesian power represents one.
The compact presentation imposes each relation when all its generators are compact.
The bijections in both presentations are required to have definable graphs.

The statement gives the canonical homomorphism from the compact presentation to the
full one and answers the nonvanishing question. The source leaves the meaning of
completion unspecified. The last clause tests the increasing-supremum property for the
algebraic preorder: a class is below another if adding some class gives the latter.
It asserts that even when every definable set has a countable increasing compact exhaustion,
the class of an exhausted set need not be the least upper bound of the classes of its pieces.
The source explicitly allows arbitrary structures and definable bijections for this question.
-/

namespace OMA.S_mo_85596

universe u v w

open FirstOrder

variable {M : Type w} (L : Language.{u,v}) [L.Structure M] (A : Set M)

/-- A definable subset of a finite Cartesian power, with its ambient arity. -/
structure DefinableSubset where
  arity : ℕ
  carrier : Set (Fin arity → M)
  definable : A.Definable L carrier

variable {L A}

def ofSet {n : ℕ} (s : Set (Fin n → M)) (hs : A.Definable L s) :
    DefinableSubset L A :=
  ⟨n, s, hs⟩

def unitSet : DefinableSubset L A :=
  ofSet (Set.univ : Set (Fin 0 → M)) Set.definable_univ

def product (X Y : DefinableSubset L A) : DefinableSubset L A :=
  ofSet
    {v : Fin (X.arity + Y.arity) → M |
      v ∘ Fin.castAdd Y.arity ∈ X.carrier ∧ v ∘ Fin.natAdd X.arity ∈ Y.carrier}
    ((X.definable.preimage_comp (Fin.castAdd Y.arity)).inter
      (Y.definable.preimage_comp (Fin.natAdd X.arity)))

def DefinablyBijective (X Y : DefinableSubset L A) : Prop :=
  ∃ e : X.carrier ≃ Y.carrier,
    A.Definable L {z : Fin X.arity ⊕ Fin Y.arity → M |
      ∃ x : X.carrier, z = Sum.elim (↑x) (↑(e x))}

/-- The defining relations on the polynomial semiring on the allowed generators. -/
inductive Relation (P : DefinableSubset L A → Prop) :
    MvPolynomial (Subtype P) ℕ → MvPolynomial (Subtype P) ℕ → Prop
  | empty (X : Subtype P) (h : X.val.carrier = ∅) :
      Relation P (MvPolynomial.X X) 0
  | unit (h : P unitSet) :
      Relation P (MvPolynomial.X ⟨unitSet, h⟩) 1
  | bijection (X Y : Subtype P) (h : DefinablyBijective X.val Y.val) :
      Relation P (MvPolynomial.X X) (MvPolynomial.X Y)
  | scissor (X : Subtype P) (Y : Set (Fin X.val.arity → M))
      (hd : A.Definable L Y) (hs : Y ⊆ X.val.carrier) (hy : P (ofSet Y hd))
      (hz : P (ofSet (X.val.carrier \ Y) (X.val.definable.sdiff hd))) :
      Relation P (MvPolynomial.X X)
        (MvPolynomial.X ⟨ofSet (X.val.carrier \ Y) (X.val.definable.sdiff hd), hz⟩ +
          MvPolynomial.X ⟨ofSet Y hd, hy⟩)
  | mul (X Y : Subtype P) (h : P (product X.val Y.val)) :
      Relation P (MvPolynomial.X ⟨product X.val Y.val, h⟩)
        (MvPolynomial.X X * MvPolynomial.X Y)

abbrev Grothendieck (P : DefinableSubset L A → Prop) := RingQuot (Relation P)

noncomputable def classOf {P : DefinableSubset L A → Prop} (X : Subtype P) :
    Grothendieck P :=
  RingQuot.mkRingHom (Relation P) (MvPolynomial.X X)

def unrestricted : DefinableSubset L A → Prop := fun _ => True

def compact [TopologicalSpace M] (X : DefinableSubset L A) : Prop :=
  IsCompact X.carrier

abbrev Full (L : Language.{u,v}) {M : Type w} [L.Structure M] (A : Set M) :=
  Grothendieck (unrestricted (L := L) (A := A))

abbrev CompactPart (L : Language.{u,v}) {M : Type w} [L.Structure M]
    [TopologicalSpace M] (A : Set M) :=
  Grothendieck (compact (L := L) (A := A))

noncomputable def fullClass (X : DefinableSubset L A) : Full L A :=
  classOf ⟨X, trivial⟩

abbrev CompactPiece (L : Language.{u,v}) {M : Type w} [L.Structure M]
    [TopologicalSpace M] (A : Set M) (n : ℕ) :=
  {s : Set (Fin n → M) // A.Definable L s ∧ IsCompact s}

def Exhausts [TopologicalSpace M] (X : DefinableSubset L A)
    (K : ℕ → CompactPiece L A X.arity) : Prop :=
  Monotone (fun k => (K k).val) ∧ (⋃ k, (K k).val) = X.carrier

/-- The comparison induced by addition in any semiring. -/
def AddLE {R : Type*} [Add R] (a b : R) : Prop := ∃ c, a + c = b

def ExhaustionSupremum [TopologicalSpace M] (X : DefinableSubset L A)
    (K : ℕ → CompactPiece L A X.arity) : Prop :=
  (∀ k, AddLE (fullClass (ofSet (K k).val (K k).property.1)) (fullClass X)) ∧
    ∀ b : Full L A,
      (∀ k, AddLE (fullClass (ofSet (K k).val (K k).property.1)) b) →
        AddLE (fullClass X) b

theorem main :
    (∀ (L : Language.{u,v}) (M : Type w) [L.Structure M] [TopologicalSpace M] (A : Set M),
      (∃! f : CompactPart L A →+* Full L A,
        ∀ X : Subtype (compact (L := L) (A := A)), f (classOf X) = fullClass X.val) ∧
      (Nontrivial (CompactPart L A) → Nontrivial (Full L A))) ∧
    (∃ (L : Language.{0,0}) (M : Type) (S : L.Structure M) (T : TopologicalSpace M),
      letI := S
      letI := T
      ∃ A : Set M,
        (∀ X : DefinableSubset L A, ∃ K, Exhausts X K) ∧
        ∃ (X : DefinableSubset L A) (K : ℕ → CompactPiece L A X.arity),
          Exhausts X K ∧ ¬ ExhaustionSupremum X K) := by sorry

end OMA.S_mo_85596
