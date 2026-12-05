import Mathlib

/-!
# Existential and first-order decidability of algebraic extensions of the rationals

Source: https://mathoverflow.net/questions/386452 (Keshav Srinivasan, 2021-03-14; CC BY-SA).
Credit: @Toolbloxindex

The question asks, “are there any known examples of algebraic extensions of $\mathbb{Q}$ which are $1$-decidable but not decidable?” The proposition asserts that some algebraic extension of the rationals has a recursive set of true existential sentences and a nonrecursive set of true first-order sentences.

Conventions: The extension is a field in `Type` with a `ℚ`-algebra structure and `Algebra.IsAlgebraic ℚ K`, with no restriction on its degree. Truth means `Sentence.Realize` in Mathlib's standard ring structure on the field. The sentences are closed and parameter-free in the ring language with equality, zero, one, negation, addition, and multiplication. `BoundedFormula.IsExistential` selects an existential prefix of any finite length, including zero, over a quantifier-free matrix. The same prefix encoding into lists of natural numbers is used for both truth sets, with bound-variable indices from Mathlib's `Fin n` at binder depth `n`. Ill-formed codes belong to neither set. Recursiveness is `ComputablePred` on `List ℕ` using its `Primcodable` instance.

Not stated here: The examples involving a linear order and the rational function field $\mathbb{R}(t)$.
-/

namespace OMA.S_mo_386452

open FirstOrder

/-- Prefix code for a ring term whose variables are among the enclosing binders. -/
def termCode {n : ℕ} : Language.ring.Term (Empty ⊕ Fin n) → List ℕ
  | .var (.inl noVariable) => noVariable.elim
  | .var (.inr index) => [0, index.val]
  | .func .zero _ => [1]
  | .func .one _ => [2]
  | .func .neg args => 3 :: termCode (args 0)
  | .func .add args => 4 :: (termCode (args 0) ++ termCode (args 1))
  | .func .mul args => 5 :: (termCode (args 0) ++ termCode (args 1))

/-- Prefix code for a ring formula at a given binder depth, using the underlying logical constructors. -/
def formulaCode : {n : ℕ} → Language.ring.BoundedFormula Empty n → List ℕ
  | _, .falsum => [6]
  | _, .equal left right => 7 :: (termCode left ++ termCode right)
  | _, .rel symbol _ => nomatch symbol
  | _, .imp left right => 8 :: (formulaCode left ++ formulaCode right)
  | _, .all body => 9 :: formulaCode body

/-- The codes of sentences in a specified fragment that hold in the field. -/
def trueSentenceCodes (K : Type) [Field K] (fragment : Language.ring.Sentence → Prop)
    (code : List ℕ) : Prop :=
  letI : Language.ring.Structure K := (FirstOrder.Ring.compatibleRingOfRing K).toStructure
  ∃ sentence : Language.ring.Sentence,
    formulaCode sentence = code ∧ fragment sentence ∧ sentence.Realize K

theorem main :
    ∃ (K : Type) (field : Field K),
      letI := field
      ∃ (algebra : Algebra ℚ K),
        letI := algebra
        Algebra.IsAlgebraic ℚ K ∧
          ComputablePred (trueSentenceCodes K (fun sentence => sentence.IsExistential)) ∧
          ¬ ComputablePred (trueSentenceCodes K (fun _ => True)) := by
  sorry

end OMA.S_mo_386452
