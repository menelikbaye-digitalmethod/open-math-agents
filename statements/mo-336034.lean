import Mathlib

/-!
# Variously pointed closed sets

Source: https://mathoverflow.net/questions/336034 (Noah Schweber, 2019-07-13; CC BY-SA).
Credit: @Toolbloxindex

Is there a closed set in Cantor space which is pre-pointable but not pointable?

Conventions: Cantor space is `ℕ → Bool` with the product of the discrete topologies.
A tree is a prefix-closed `Set (List Bool)` and may have dead ends or be empty.
Its branches are the paths whose initial segments of every natural length, including zero,
belong to the tree. Closedness is Mathlib's `IsClosed`. For Mathlib's `TuringReducible`,
a path is a total natural-valued oracle returning its bit at the given index, starting at zero.
A tree is a total oracle returning its membership bit on Mathlib's natural-number codes
for lists of Booleans and zero on invalid codes. Both oracles use zero for false and one
for true and are represented as total `Part ℕ` functions. Reducibility has the tree
as its first argument and the path as its second.

Not stated here: The Baire-space example, the finite-set observation for Cantor space,
and the measure-theoretic approach from the answer.
-/

namespace OMA.S_mo_336034

/-- The first `n` bits of a binary path, starting at index zero. -/
def initialSegment (p : ℕ → Bool) (n : ℕ) : List Bool :=
  List.ofFn (fun i : Fin n => p i.val)

/-- A collection of finite binary strings is a tree when it is closed under prefixes. -/
def IsTree (A : Set (List Bool)) : Prop :=
  ∀ s t : List Bool, (s ∈ A → (List.IsPrefix t s → t ∈ A))

/-- The infinite paths through a collection of finite binary strings. -/
def branches (A : Set (List Bool)) : Set (ℕ → Bool) :=
  {p | ∀ n : ℕ, initialSegment p n ∈ A}

/-- A binary path as a total oracle with natural-number inputs and outputs. -/
def pathOracle (p : ℕ → Bool) (n : ℕ) : Part ℕ :=
  Part.some ((p n).toNat)

open scoped Classical in
/-- The characteristic oracle of a tree, with invalid list codes assigned zero. -/
noncomputable def treeOracle (A : Set (List Bool)) (n : ℕ) : Part ℕ :=
  Part.some (match Encodable.decode (α := List Bool) n with
    | none => 0
    | some s => if s ∈ A then 1 else 0)

/-- A tree is pointed when each of its branches computes its membership oracle. -/
def IsPointed (A : Set (List Bool)) : Prop :=
  IsTree A ∧ ∀ p : ℕ → Bool, (p ∈ branches A → TuringReducible (treeOracle A) (pathOracle p))

/-- A set of paths is pointable when it is the branch set of a pointed tree. -/
def Pointable (S : Set (ℕ → Bool)) : Prop :=
  ∃ A : Set (List Bool), IsPointed A ∧ S = branches A

/-- A set of paths is pre-pointable when each member computes some tree representing the set. -/
def PrePointable (S : Set (ℕ → Bool)) : Prop :=
  ∀ p : ℕ → Bool, (p ∈ S →
    ∃ A : Set (List Bool),
      IsTree A ∧ TuringReducible (treeOracle A) (pathOracle p) ∧ branches A = S)

theorem main : ∃ S : Set (ℕ → Bool), IsClosed S ∧ PrePointable S ∧ ¬ Pointable S := by sorry

end OMA.S_mo_336034
