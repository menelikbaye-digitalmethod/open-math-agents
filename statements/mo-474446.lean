import Mathlib

/-!
# Defining fields of characteristic zero in existential second-order logic

Source: https://mathoverflow.net/questions/474446
Credit: @koolkao

## The problem (as the source states it)

Is it possible to define in existential second-order logic (ESO) the class of fields of
characteristic zero? An easy compactness argument shows that the class of fields of positive
characteristic is not definable in ESO, but as far as I can tell the compactness argument can not
be used to establish that the class of fields of characteristic zero is not definable in ESO.

## Formalization notes

* An ESO sentence over the ring language is a block of existential second-order quantifiers over
  new relation symbols followed by a first-order sentence in the expanded language. `main` gives
  such a sentence with a single unary relation symbol `R` (so the class is even definable in
  existential monadic second-order logic, a special case of ESO): the expanded language is
  Mathlib's `FirstOrder.Language.ring` summed with `unaryLang`, a language with no function
  symbols and one unary relation symbol.
* Interpreting `R` as a subset `S` of the carrier is the structure `setStructure S`; the
  expansion of a ring-language structure on `M` by `S` is Mathlib's `sumStructure`. So the
  left-hand side `∃ S : Set M, M ⊨ φ` (with `R` read as `S`) is the ESO sentence `∃ R φ`
  holding in `M`.
* The class is taken among all structures for the ring language (with carrier in `Type`), not
  only among fields, so the sentence must also force the field axioms. Fields of characteristic
  zero are the models of Mathlib's `Theory.fieldOfChar 0` (the field axioms plus `p ≠ 0` for every
  prime `p`).
* The question asks yes or no; the answer is yes, and `main` states it.
-/

namespace OMA.S_mo_474446

open FirstOrder Language

/-- The relation symbols of `unaryLang`: one symbol, of arity one. -/
inductive UnaryRel : ℕ → Type
  | r : UnaryRel 1

/-- The language with no function symbols and a single unary relation symbol. -/
def unaryLang : Language := ⟨fun _ => Empty, UnaryRel⟩

/-- Interpret the unary relation symbol as the subset `S`. -/
def setStructure {M : Type} (S : Set M) : unaryLang.Structure M where
  funMap := fun f => Empty.elim f
  RelMap := fun sym xs => match sym with
    | .r => xs 0 ∈ S

/-- The class of fields of characteristic zero is ESO-definable among ring-language structures,
with one unary second-order variable. -/
theorem main : ∃ φ : (Language.ring.sum unaryLang).Sentence,
    ∀ (M : Type) [Language.ring.Structure M],
      (∃ S : Set M, letI : unaryLang.Structure M := setStructure S; M ⊨ φ) ↔
        M ⊨ Theory.fieldOfChar 0 := by
  sorry

end OMA.S_mo_474446
