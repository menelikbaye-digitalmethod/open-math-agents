import Mathlib

/-!
# Sentences Preserved by Direct Products (including the Empty Product)

Source: https://mathoverflow.net/questions/47120

We formalize the characterization question from MathOverflow 47120: given a first-order language
`L`, the direct product of an indexed family of `L`-structures `M : I → Type` (including the empty
family `I`, whose product is the one-element terminal structure where every relation holds), and
strict Horn sentences (built from `⊤`, atomic formulas, and positive-head Horn clauses using `⊓`,
`∀'`, and `∃'`), it asks whether a sentence `φ` is preserved by all direct products (including the
empty product) if and only if `φ` is logically equivalent to a strict Horn sentence.
-/

namespace OMA.S_mo_47120

open FirstOrder

/-- Direct product `L`-structure on `∀ i : I, M i`. When `I` is empty, `∀ i : I, M i` is the
canonical one-element terminal structure in which every function returns the unique element and
every relation `RelMap r x` holds vacuously. -/
instance piStructure {L : FirstOrder.Language.{0, 0}} {I : Type} (M : I → Type)
    [∀ i, L.Structure (M i)] : L.Structure (∀ i, M i) where
  funMap {_} f x i := FirstOrder.Language.Structure.funMap f fun k => x k i
  RelMap {_} r x := ∀ i : I, FirstOrder.Language.Structure.RelMap r fun k => x k i

/-- A sentence `φ` is preserved by all direct products (including the empty product) if whenever
each factor in a family `M : I → Type` satisfies `φ`, the product structure `∀ i, M i` satisfies
`φ`. -/
def PreservedByDirectProducts {L : FirstOrder.Language.{0, 0}} (φ : L.Sentence) : Prop :=
  ∀ (I : Type) (M : I → Type) [∀ i, L.Structure (M i)] [∀ i, Nonempty (M i)],
    (∀ i, M i ⊨ φ) → (∀ i, M i) ⊨ φ

/-- Atomic bounded formulas: equalities or relation applications. -/
inductive IsAtomic {L : FirstOrder.Language.{0, 0}} {α : Type} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | equal {n : ℕ} (t₁ t₂ : L.Term (α ⊕ (Fin n))) :
      IsAtomic (FirstOrder.Language.BoundedFormula.equal t₁ t₂)
  | rel {n l : ℕ} (R : L.Relations l) (ts : Fin l → L.Term (α ⊕ (Fin n))) :
      IsAtomic (FirstOrder.Language.BoundedFormula.rel R ts)

/-- Conjunctions of atomic bounded formulas (including `⊤` and `⊓`). -/
inductive IsConjAtomic {L : FirstOrder.Language.{0, 0}} {α : Type} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | top {n : ℕ} : IsConjAtomic (⊤ : L.BoundedFormula α n)
  | atom {n : ℕ} {φ : L.BoundedFormula α n} : IsAtomic φ → IsConjAtomic φ
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} :
      IsConjAtomic φ → IsConjAtomic ψ → IsConjAtomic (φ ⊓ ψ)

/-- Strict basic Horn formulas: `⊤`, atomic formulas, conjunctions of atomic formulas implying an
atomic formula, or curried atomic implications into a strict basic Horn formula. -/
inductive IsStrictBasicHorn {L : FirstOrder.Language.{0, 0}} {α : Type} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | top {n : ℕ} : IsStrictBasicHorn (⊤ : L.BoundedFormula α n)
  | atom {n : ℕ} {B : L.BoundedFormula α n} : IsAtomic B → IsStrictBasicHorn B
  | imp_conj {n : ℕ} {C B : L.BoundedFormula α n} :
      IsConjAtomic C → IsAtomic B → IsStrictBasicHorn (C.imp B)
  | imp_atom {n : ℕ} {A φ : L.BoundedFormula α n} :
      IsAtomic A → IsStrictBasicHorn φ → IsStrictBasicHorn (A.imp φ)

/-- Strict Horn bounded formulas: built from strict basic Horn formulas using `⊓`, `∀'`, and `∃'`. -/
inductive IsStrictHorn {L : FirstOrder.Language.{0, 0}} {α : Type} :
    ∀ {n : ℕ}, L.BoundedFormula α n → Prop
  | basic {n : ℕ} {φ : L.BoundedFormula α n} : IsStrictBasicHorn φ → IsStrictHorn φ
  | inf {n : ℕ} {φ ψ : L.BoundedFormula α n} :
      IsStrictHorn φ → IsStrictHorn ψ → IsStrictHorn (φ ⊓ ψ)
  | all {n : ℕ} {φ : L.BoundedFormula α (n + 1)} : IsStrictHorn φ → IsStrictHorn φ.all
  | ex {n : ℕ} {φ : L.BoundedFormula α (n + 1)} : IsStrictHorn φ → IsStrictHorn φ.ex

/-- Conjecture from MathOverflow 47120: a sentence is preserved by all direct products (including
the empty product) if and only if it is logically equivalent to a strict Horn sentence. -/
theorem main :
    ∀ (L : FirstOrder.Language.{0, 0}) (φ : L.Sentence),
      PreservedByDirectProducts φ ↔
        ∃ ψ : L.Sentence, IsStrictHorn ψ ∧
          ∀ (M : Type) [L.Structure M] [Nonempty M], (M ⊨ φ ↔ M ⊨ ψ) := by
  sorry

end OMA.S_mo_47120
