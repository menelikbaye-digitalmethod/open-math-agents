import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Locales satisfying DC?

Source: https://mathoverflow.net/questions/220981

Let `L` be the frame of opens of an arbitrary locale. Set-valued sheaves are
presented by restriction and unique gluing on this frame. Epimorphisms are
expressed by local surjectivity, and sections of a sequential inverse limit
are compatible families of sections on the same open. The theorem also
identifies this inverse-limit property with dependent choice in its internal
form, using total relations expressed as local predicates on sections.

The internal assertions use the local semantics of sheaves. Totality of a
relation means that every starting section has a successor locally. A path
exists internally when such paths exist on a cover of the starting open.
On an open `V`, a sequence of sections represents an internal map out of
the natural numbers because the natural-numbers object over `V` is a
coproduct of copies of `V`. Families indexed by that object likewise give
one sheaf over `V` for each natural number.

These formulations also apply in any open context: a sheaf on an open `U`
extends to the whole locale by taking its sections on `V ⊓ U` at each open
`V`. The same extension applies to relations and families of sheaves.

The dependent-choice criterion uses a tree of open covers. The children of
each node cover its open. Each root open must be covered by subopens on
which the successive levels have disjoint open refinements compatible with
the parent maps, starting with the given root. Countable choice has the
corresponding criterion for a sequence of independent open covers of one
open. Both criteria use only joins, order and disjointness of opens.

For a sober space, apply the theorem to its frame of opens. Joins are
unions, so these are ordinary open-cover criteria. The statement also
applies to nonspatial locales.
-/

namespace OMA.S_mo_220981

open Order

universe u v

variable {L : Type u} [Frame L]

/-- The subopens of `U` satisfying `P` cover `U`. -/
def Locally (U : L) (P : ∀ V : L, V ≤ U → Prop) : Prop :=
  ∀ W : L, (∀ (V : L) (h : V ≤ U), P V h → V ≤ W) → U ≤ W

/-- The restriction and gluing presentation of a sheaf of sets on a frame. -/
structure FrameSheaf (L : Type u) [Frame L] where
  sectionOn : L → Type (max u v)
  res : ∀ {V U : L}, V ≤ U → sectionOn U → sectionOn V
  res_id : ∀ {U} (s : sectionOn U), res le_rfl s = s
  res_comp : ∀ {W V U} (h : W ≤ V) (k : V ≤ U) (s : sectionOn U),
    res h (res k s) = res (h.trans k) s
  glue : ∀ {I : Type (max u v)} (a : I → L) (s : ∀ i, sectionOn (a i)),
    (∀ i j, res (inf_le_left : a i ⊓ a j ≤ a i) (s i) =
      res (inf_le_right : a i ⊓ a j ≤ a j) (s j)) →
    ∃! t : sectionOn (⨆ i, a i), ∀ i, res (le_iSup a i) t = s i

/-- A map of sheaves commutes with restriction. -/
structure SheafMap (F G : FrameSheaf.{u,v} L) where
  app : ∀ U, F.sectionOn U → G.sectionOn U
  naturality : ∀ {V U} (h : V ≤ U) (s : F.sectionOn U),
    G.res h (app U s) = app V (F.res h s)

/-- The local lifting property of an epimorphism of sheaves of sets. -/
def LocallySurjective {F G : FrameSheaf.{u,v} L} (f : SheafMap F G) : Prop :=
  ∀ (U : L) (s : G.sectionOn U),
    Locally U (fun V h => ∃ t : F.sectionOn V, f.app V t = G.res h s)

/-- A subobject of the product of a sheaf with itself, given by a
restriction-stable predicate on pairs of sections that is local on opens. -/
structure LocalRelation (F : FrameSheaf.{u,v} L) where
  holds : ∀ U, F.sectionOn U → F.sectionOn U → Prop
  restricts : ∀ {V U} (h : V ≤ U) {s t}, holds U s t → holds V (F.res h s) (F.res h t)
  isLocal : ∀ {U s t}, Locally U (fun V h => holds V (F.res h s) (F.res h t)) → holds U s t

/-- The sheaf semantics of dependent choice for total internal relations. -/
def InternalDependentChoice (L : Type u) [Frame L] : Prop :=
  ∀ (F : FrameSheaf.{u,v} L) (R : LocalRelation F),
    (∀ (U : L) (s : F.sectionOn U),
      Locally U (fun V h => ∃ t : F.sectionOn V, R.holds V (F.res h s) t)) →
    ∀ (U : L) (s : F.sectionOn U),
      Locally U (fun V h => ∃ t : ℕ → F.sectionOn V,
        t 0 = F.res h s ∧ ∀ n, R.holds V (t n) (t (n + 1)))

/-- The epimorphism criterion for internal dependent choice. -/
def DependentChoice (L : Type u) [Frame L] : Prop :=
  ∀ (F : ℕ → FrameSheaf.{u,v} L) (f : ∀ n, SheafMap (F (n + 1)) (F n)),
    (∀ n, LocallySurjective (f n)) →
    ∀ (U : L) (s : (F 0).sectionOn U),
      Locally U (fun V h => ∃ t : ∀ n, (F n).sectionOn V,
        t 0 = (F 0).res h s ∧ ∀ n, (f n).app V (t (n + 1)) = t n)

/-- Internal countable choice, evaluated on all opens and all locally
inhabited sequences of sheaves over those opens. -/
def CountableChoice (L : Type u) [Frame L] : Prop :=
  ∀ (F : ℕ → FrameSheaf.{u,v} L) (U : L),
    (∀ n, Locally U (fun V _ => Nonempty ((F n).sectionOn V))) →
      Locally U (fun V _ => Nonempty (∀ n, (F n).sectionOn V))

/-- A disjoint family covering `U` with its pieces indexed by, and subordinate
to, the given family of opens. Pieces may be empty. -/
structure Partition {I : Type*} (a : I → L) (U : L) where
  piece : I → L
  subordinate : ∀ i, piece i ≤ a i
  cover : (⨆ i, piece i) = U
  disjoint : Pairwise (fun i j => Disjoint (piece i) (piece j))

/-- A forest of open covers of depth at most countably infinite. At every
level the children of a node cover its open. -/
structure CoverTree (L : Type u) [Frame L] where
  Index : ℕ → Type (max u v)
  opens : ∀ n, Index n → L
  parent : ∀ n, Index (n + 1) → Index n
  children_cover : ∀ n i, (⨆ j : {j // parent n j = i}, opens (n + 1) j.val) = opens n i

/-- Local disjoint refinements compatible with every stage of a tree of covers. -/
def TreeRefinement (L : Type u) [Frame L] : Prop :=
  ∀ (T : CoverTree.{u,v} L) (r : T.Index 0),
    Locally (T.opens 0 r) (fun V _ =>
      ∃ p : ∀ n, Partition (T.opens n) V,
        (p 0).piece r = V ∧
        ∀ n i, (p (n + 1)).piece i ≤ (p n).piece (T.parent n i))

/-- Local disjoint refinements for countably many covers of the same open. -/
def CountableRefinement (L : Type u) [Frame L] : Prop :=
  ∀ (U : L) (I : ℕ → Type (max u v)) (a : ∀ n, I n → L),
    (∀ n, (⨆ i, a n i) = U) →
      Locally U (fun V _ => Nonempty (∀ n, Partition (a n) V))

/-- Cover criteria for dependent choice and countable choice on all locales. -/
theorem main :
    ∀ (L : Type u) [Frame L],
      (InternalDependentChoice.{u,v} L ↔ DependentChoice.{u,v} L) ∧
      (DependentChoice.{u,v} L ↔ TreeRefinement.{u,v} L) ∧
      (CountableChoice.{u,v} L ↔ CountableRefinement.{u,v} L) := by
  sorry

end OMA.S_mo_220981
