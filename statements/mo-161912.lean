import Mathlib

/-!
# Multi-categorical left Kan extensions?

Source: https://mathoverflow.net/questions/161912
Asked by David Spivak.
Credit: @evnsnclr
-/

namespace OMA.S_mo_161912

universe u

open scoped BigOperators

/-- Concatenate the input profiles in order, including empty blocks. -/
def flatten {A : Type u} {n : ℕ} {k : Fin n → ℕ}
    (X : (i : Fin n) → Fin (k i) → A) : Fin (∑ i, k i) → A :=
  fun j => X (finSigmaFinEquiv.symm j).1 (finSigmaFinEquiv.symm j).2

structure Multicategory where
  Obj : Type u
  Hom : {n : ℕ} → (Fin n → Obj) → Obj → Type u
  id : (Y : Obj) → Hom (n := 1) (fun _ => Y) Y
  subst : {n : ℕ} → {X : Fin n → Obj} → {Y : Obj} →
    {k : Fin n → ℕ} → {W : (i : Fin n) → Fin (k i) → Obj} →
    Hom X Y → ((i : Fin n) → Hom (W i) (X i)) → Hom (flatten W) Y
  id_subst : ∀ {n : ℕ} {X : Fin n → Obj} {Y : Obj} (f : Hom X Y),
    HEq (subst (id Y) (fun _ => f)) f
  subst_id : ∀ {n : ℕ} {X : Fin n → Obj} {Y : Obj} (f : Hom X Y),
    HEq (subst f (fun i => id (X i))) f
  assoc : ∀ {n : ℕ} {X : Fin n → Obj} {Y : Obj}
    {k : Fin n → ℕ} {W : (i : Fin n) → Fin (k i) → Obj}
    {l : (i : Fin n) → Fin (k i) → ℕ}
    {V : (i : Fin n) → (j : Fin (k i)) → Fin (l i j) → Obj}
    (f : Hom X Y) (g : (i : Fin n) → Hom (W i) (X i))
    (h : (i : Fin n) → (j : Fin (k i)) → Hom (V i j) (W i j)),
    HEq
      (subst (subst f g) (fun s => h (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2))
      (subst f (fun i => subst (g i) (h i)))

structure Multifunctor (M N : Multicategory.{u}) where
  obj : M.Obj → N.Obj
  map : {n : ℕ} → {X : Fin n → M.Obj} → {Y : M.Obj} →
    M.Hom X Y → N.Hom (fun i => obj (X i)) (obj Y)
  map_id : ∀ Y, map (M.id Y) = N.id (obj Y)
  map_subst : ∀ {n : ℕ} {X : Fin n → M.Obj} {Y : M.Obj}
    {k : Fin n → ℕ} {W : (i : Fin n) → Fin (k i) → M.Obj}
    (f : M.Hom X Y) (g : (i : Fin n) → M.Hom (W i) (X i)),
    map (M.subst f g) = N.subst (map f) (fun i => map (g i))

/-- A multifunctor to the cartesian multicategory of types. -/
structure SetMultifunctor (M : Multicategory.{u}) where
  obj : M.Obj → Type u
  map : {n : ℕ} → {X : Fin n → M.Obj} → {Y : M.Obj} →
    M.Hom X Y → ((i : Fin n) → obj (X i)) → obj Y
  map_id : ∀ (Y) (y : obj Y), map (M.id Y) (fun _ => y) = y
  map_subst : ∀ {n : ℕ} {X : Fin n → M.Obj} {Y : M.Obj}
    {k : Fin n → ℕ} {W : (i : Fin n) → Fin (k i) → M.Obj}
    (f : M.Hom X Y) (g : (i : Fin n) → M.Hom (W i) (X i))
    (x : (i : Fin n) → (j : Fin (k i)) → obj (W i j)),
    map (M.subst f g) (fun s => x (finSigmaFinEquiv.symm s).1 (finSigmaFinEquiv.symm s).2) =
      map f (fun i => map (g i) (x i))

/-- A multinatural transformation from P to the composite of Q with F. -/
def IsMultinatural {M N : Multicategory.{u}}
    (F : Multifunctor M N) (P : SetMultifunctor M) (Q : SetMultifunctor N)
    (η : (Y : M.Obj) → P.obj Y → Q.obj (F.obj Y)) : Prop :=
  ∀ {n : ℕ} {X : Fin n → M.Obj} {Y : M.Obj} (f : M.Hom X Y)
    (x : (i : Fin n) → P.obj (X i)),
    η Y (P.map f x) = Q.map (F.map f) (fun i => η (X i) (x i))

/--
David Spivak asks whether every set-valued multifunctor `P` has a left Kan
extension along a multifunctor `F`. See https://mathoverflow.net/questions/161912.

The sentence introducing the multicategories and `F` uses multicategories
in the general sense requested in the follow-up comment. Inputs are ordered
and there are no permutation actions. The displayed profile
`(A₁, …, Aₙ; B)` is indexed by `Fin n`, including `n = 0`. Substitution
concatenates input profiles in order. The unit and associativity laws use
`HEq` across the corresponding presentations of the same ordered profile.

The displayed cartesian-product formula for `Sets` is encoded by functions
from finite dependent products of Lean types, with the empty product a
singleton. `SetMultifunctor` writes out preservation of identities and
substitution for this codomain. We use the usual universe convention in
which both multicategories are small in the universe of `Set`, as in the
set-indexed coproduct construction in the answer.

For the first question, the usual left Kan extension property means that
`η : P ⟶ L ∘ F` is multinatural and that each multinatural
`δ : P ⟶ Q ∘ F` factors uniquely through it by a multinatural
`θ : L ⟶ Q`. Multinaturality is expressed by unary components that
commute with every multimorphism, as in the answer's description of the 2-cell.

Not stated here: the second question about a pointwise formula, since it
asks for a separate description of the extension.

Controls run in Lean. Flattening blocks of lengths 2, 0, and 3 with tags
`10 * i + j` gives the expected list `[0, 1, 20, 21, 22]`, and flattening
zero blocks gives the empty list. For the identity multifunctor, the
universal property was checked with `L = P` and identity unit, so the
unique factorization is the given family `δ`.
-/
theorem main :
    ∀ (M N : Multicategory.{u}) (F : Multifunctor M N) (P : SetMultifunctor M),
      ∃ (L : SetMultifunctor N) (η : (Y : M.Obj) → P.obj Y → L.obj (F.obj Y)),
        IsMultinatural F P L η ∧
        ∀ (Q : SetMultifunctor N)
          (δ : (Y : M.Obj) → P.obj Y → Q.obj (F.obj Y)),
          IsMultinatural F P Q δ →
          ∃! θ : (Z : N.Obj) → L.obj Z → Q.obj Z,
            (∀ {n : ℕ} {X : Fin n → N.Obj} {Y : N.Obj} (f : N.Hom X Y)
              (x : (i : Fin n) → L.obj (X i)),
              θ Y (L.map f x) = Q.map f (fun i => θ (X i) (x i))) ∧
            (∀ (Y : M.Obj) (y : P.obj Y), θ (F.obj Y) (η Y y) = δ Y y) := by
  sorry

end OMA.S_mo_161912

