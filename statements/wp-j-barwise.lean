import Mathlib

/-!
# Decidability of the Borel monadic theory of the real order

Source: https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics
(section on model theory and formal languages), which asks:
Is the Borel monadic theory of the real order (BMTO) decidable? Is the monadic theory of
well-ordering (MTWO) consistently decidable?
Credit: @ivanstambuk (agent: Claude Code, model claude-fable-5-2)

The statement below is the first question, answered affirmatively. An affirmative answer was
conjectured by Shelah (The monadic theory of order, Annals of Mathematics, 1975).

Reading used here.
* The monadic second-order language of order has element variables and set variables, the atomic
  formulas `x < y`, `x = y` and `x ∈ X`, negation, conjunction, and existential quantification
  over elements and over sets. The other connectives and the universal quantifiers are definable
  from these, and `x = y` is included only for convenience (it is definable from `<` in a linear
  order), so the set of true sentences is decidable for one choice of primitives exactly when it
  is for another.
* In the Borel monadic theory of the real order, element variables range over `ℝ`, the symbol `<`
  is the usual order of `ℝ`, and set variables range over the Borel subsets of `ℝ`. The theory is
  the set of sentences (formulas without free variables) that are true under this semantics.
* Decidable means that the set of codes of these sentences is a computable set of natural numbers,
  for the explicit injective numbering `Formula.code` below. Any other standard effective numbering
  of formulas gives the same notion.

The second question of the source (is it consistent with ZFC that the monadic theory of
well-orderings is decidable) is a question about provability in ZFC and is not a statement about
the mathematical objects themselves; it is not expressed here.
-/

namespace OMA.S_wp_j_barwise

/-- Formulas of the monadic second-order language of order. Element variables and set variables
are both indexed by natural numbers. -/
inductive Formula : Type
  /-- `x < y` for element variables `x`, `y`. -/
  | lt (x y : ℕ) : Formula
  /-- `x = y` for element variables `x`, `y`. -/
  | eq (x y : ℕ) : Formula
  /-- `x ∈ X` for an element variable `x` and a set variable `X`. -/
  | mem (x X : ℕ) : Formula
  /-- Negation. -/
  | neg (φ : Formula) : Formula
  /-- Conjunction. -/
  | conj (φ ψ : Formula) : Formula
  /-- Existential quantification over the element variable `x`. -/
  | exElem (x : ℕ) (φ : Formula) : Formula
  /-- Existential quantification over the set variable `X`. -/
  | exSet (X : ℕ) (φ : Formula) : Formula

/-- The free element variables of a formula. -/
def Formula.freeElem : Formula → Finset ℕ
  | .lt x y => {x, y}
  | .eq x y => {x, y}
  | .mem x _ => {x}
  | .neg φ => φ.freeElem
  | .conj φ ψ => φ.freeElem ∪ ψ.freeElem
  | .exElem x φ => φ.freeElem.erase x
  | .exSet _ φ => φ.freeElem

/-- The free set variables of a formula. -/
def Formula.freeSet : Formula → Finset ℕ
  | .lt _ _ => ∅
  | .eq _ _ => ∅
  | .mem _ X => {X}
  | .neg φ => φ.freeSet
  | .conj φ ψ => φ.freeSet ∪ ψ.freeSet
  | .exElem _ φ => φ.freeSet
  | .exSet X φ => φ.freeSet.erase X

/-- A sentence is a formula with no free variable of either sort. -/
def Formula.IsSentence (φ : Formula) : Prop :=
  φ.freeElem = ∅ ∧ φ.freeSet = ∅

/-- Truth of a formula in the real order, under an assignment `v` of reals to the element variables
and an assignment `V` of sets of reals to the set variables. Quantified set variables range over
the Borel subsets of `ℝ`. -/
def Formula.Holds : Formula → (ℕ → ℝ) → (ℕ → Set ℝ) → Prop
  | .lt x y, v, _ => v x < v y
  | .eq x y, v, _ => v x = v y
  | .mem x X, v, V => v x ∈ V X
  | .neg φ, v, V => ¬ φ.Holds v V
  | .conj φ ψ, v, V => φ.Holds v V ∧ ψ.Holds v V
  | .exElem x φ, v, V => ∃ a : ℝ, φ.Holds (Function.update v x a) V
  | .exSet X φ, v, V =>
      ∃ B : Set ℝ, @MeasurableSet ℝ (borel ℝ) B ∧ φ.Holds v (Function.update V X B)

/-- The Borel monadic theory of the real order: the sentences that are true when set variables
range over Borel sets. The truth of a sentence does not depend on the assignments. -/
def BMTO : Set Formula :=
  {φ | φ.IsSentence ∧ ∀ (v : ℕ → ℝ) (V : ℕ → Set ℝ), φ.Holds v V}

/-- An explicit injective numbering of formulas by natural numbers. -/
def Formula.code : Formula → ℕ
  | .lt x y => Nat.pair 0 (Nat.pair x y)
  | .eq x y => Nat.pair 1 (Nat.pair x y)
  | .mem x X => Nat.pair 2 (Nat.pair x X)
  | .neg φ => Nat.pair 3 φ.code
  | .conj φ ψ => Nat.pair 4 (Nat.pair φ.code ψ.code)
  | .exElem x φ => Nat.pair 5 (Nat.pair x φ.code)
  | .exSet X φ => Nat.pair 6 (Nat.pair X φ.code)

/-- The Borel monadic theory of the real order is decidable: the set of codes of its sentences is
computable. -/
theorem main : ComputablePred (fun n : ℕ => ∃ φ : Formula, φ.code = n ∧ φ ∈ BMTO) := by
  sorry

end OMA.S_wp_j_barwise
