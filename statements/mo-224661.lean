import Mathlib

/-!
# Is this theory decidable?

Source: https://mathoverflow.net/questions/224661
Credit: @ssepic

The question (as asked): the objects are the finite-dimensional affine subspaces of an
infinite-dimensional real Hilbert space ("let's say `L²`"); there is a binary predicate `x ⊆ y`
with its usual meaning, and a ternary predicate `I(x, y; z)`: there is an isometry of the ambient
space which fixes `z` and maps `x` bijectively onto `y`. Is this (first-order) theory decidable?

`main` states the affirmative answer: the complete first-order theory of this structure is
decidable, i.e. some total computable Boolean function recognizes exactly the true sentences.

Conventions:
* Ambient space: `ℓ²(ℕ, ℝ)` (`lp (fun _ : ℕ => ℝ) 2`), the separable infinite-dimensional real
  Hilbert space; it is isometrically isomorphic to `L²`, so the structure is the same.
* Objects: nonempty affine subspaces with finite-dimensional direction. The empty set is not an
  object (the source defines a point as an object with no other object inside it, which needs the
  empty set excluded).
* `I(x, y; z)`: some isometric bijection `f` of the ambient space fixes every point of `z` and
  satisfies `f '' x = y` (the reading used in the answer on the page, whose argument fixes `z`
  pointwise).
* Decidability is stated as in `statements/wp-decidable.lean`: sentences are coded by Mathlib's
  list encoding followed by the standard Gödel numbering of lists.
-/

namespace OMA.S_mo_224661

open FirstOrder

/-- The ambient real Hilbert space `ℓ²`. -/
abbrev H := lp (fun _ : ℕ => ℝ) 2

/-- The objects: nonempty finite-dimensional affine subspaces of `H`. -/
def Obj : Type :=
  {A : AffineSubspace ℝ H // (A : Set H).Nonempty ∧ FiniteDimensional ℝ A.direction}

/-- The relation symbols: `⊆` (binary) and `I` (ternary). -/
inductive Rel : ℕ → Type
  | sub : Rel 2
  | iso : Rel 3

/-- The language: no function symbols, the two relation symbols. -/
def L : Language := ⟨fun _ => Empty, Rel⟩

instance : L.Structure Obj where
  funMap := fun {_} f => Empty.elim f
  RelMap := fun {_} r xs =>
    match r with
    | .sub => ((xs 0).1 : Set H) ⊆ (xs 1).1
    | .iso => ∃ f : H ≃ᵢ H, (∀ p ∈ ((xs 2).1 : Set H), f p = p) ∧
        f '' ((xs 0).1 : Set H) = (xs 1).1

private def relCode : (Σ n, L.Relations n) → ℕ
  | ⟨_, .sub⟩ => 0
  | ⟨_, .iso⟩ => 1

private def relOfCode : ℕ → Option (Σ n, L.Relations n)
  | 0 => some ⟨2, .sub⟩
  | 1 => some ⟨3, .iso⟩
  | _ => none

local instance : Encodable (Σ n, L.Relations n) :=
  Encodable.ofLeftInjection relCode relOfCode (by
    rintro ⟨n, r⟩
    cases r <;> rfl)

local instance : Encodable (Σ n, L.Functions n) :=
  ⟨fun f => Empty.elim f.2, fun _ => none, fun f => Empty.elim f.2⟩

/-- Mathlib's list encoding of sentences, followed by its Gödel numbering of lists. -/
def sentenceCode (φ : L.Sentence) : ℕ := Encodable.encode φ.listEncode

theorem main :
    ∃ f : ℕ → Bool, Computable f ∧
      ∀ φ : L.Sentence, f (sentenceCode φ) = true ↔ φ ∈ L.completeTheory Obj := by
  sorry

end OMA.S_mo_224661
