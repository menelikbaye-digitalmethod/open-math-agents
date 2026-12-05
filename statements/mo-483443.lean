import Mathlib

/-!
# A decidable expansion of addition with an unbounded quantifier hierarchy

Source: https://mathoverflow.net/questions/483443 (Noah Schweber, 2024-11-30; CC BY-SA).
Credit: @Toolbloxindex

Is there an (ideally reasonably-natural!) expansion of the structure $(\mathbb{N};+)$ in a finite language whose first-order theory is computable but such that, for each $n$, there is a quantifier-rank-$n$ formula in a single free variable not defining the same set as any $<n$-quantifier-rank formula?

Conventions: The domain is the standard naturals `ℕ`, including zero. The one-sorted Mathlib
first-order language has equality and finitely many function and relation symbols in total,
with symbol types in `Type`.
A distinguished binary function symbol is interpreted as natural-number addition. Mathlib's
`completeTheory` is the set of sentences true in the structure. Its decidability uses
`ComputablePred` on prefix codes given by lists of natural numbers. Function and relation
symbols have injective identifiers within each arity, and the codes record the arity.
The decision predicate rejects malformed codes as well as codes of false sentences.
The rank ranges over all natural numbers, counting maximal blocks of like quantifiers
in a prenex representative, with rank zero for a quantifier-free representative. The witness
uses the variable at index zero of `Fin 1`, with parameters available only through the symbols
of the language. Comparisons use the same free-variable context
and range over all lower-rank prenex formulas, including those that omit the free variable.
Set equality means the formulas agree at every natural-number assignment to that variable.
The phrase “ideally reasonably-natural!” expresses a preference.

Not stated here: The hierarchy collapse for the expansion by base-two exponentiation, the
discussion of decidability via quantifier elimination, and the comments' discussions of
Presburger formulas and a two-sorted ordinal expansion.
-/

namespace OMA.S_mo_483443

/-- Prefix code for a term with numbered variables and numbered function symbols. -/
def termCode {L : FirstOrder.Language} {α : Type}
    (functionId : (k : ℕ) → L.Functions k → ℕ) (variableId : α → ℕ) :
    L.Term α → List ℕ
  | .var x => [0, variableId x]
  | .func (l := k) f args =>
      [1, k, functionId k f] ++
        (List.ofFn fun i => termCode functionId variableId (args i)).flatten

/-- Prefix code for first-order sentence syntax, including its subformulas under binders. -/
def sentenceCode {L : FirstOrder.Language}
    (functionId : (k : ℕ) → L.Functions k → ℕ)
    (relationId : (k : ℕ) → L.Relations k → ℕ) :
    {n : ℕ} → L.BoundedFormula Empty n → List ℕ
  | _, .falsum => [0]
  | _, .equal lhs rhs =>
      [1] ++ termCode functionId (Sum.elim Empty.elim Fin.val) lhs ++
        termCode functionId (Sum.elim Empty.elim Fin.val) rhs
  | _, .rel (l := k) r args =>
      [2, k, relationId k r] ++
        (List.ofFn fun i => termCode functionId (Sum.elim Empty.elim Fin.val) (args i)).flatten
  | _, .imp φ ψ => [3] ++ sentenceCode functionId relationId φ ++ sentenceCode functionId relationId ψ
  | _, .all φ => 4 :: sentenceCode functionId relationId φ

/-- The true sentence codes form a computable predicate for an injective numbering of the symbols. -/
def hasComputableCompleteTheory {L : FirstOrder.Language} (M : L.Structure ℕ) : Prop :=
  ∃ (functionId : (k : ℕ) → L.Functions k → ℕ)
    (relationId : (k : ℕ) → L.Relations k → ℕ),
    (∀ k, Function.Injective (functionId k)) ∧
    (∀ k, Function.Injective (relationId k)) ∧
    ComputablePred (fun code : List ℕ =>
      ∃ φ ∈ @FirstOrder.Language.completeTheory L ℕ M, sentenceCode functionId relationId φ = code)

/-- The two kinds of quantifier in a prenex prefix. -/
inductive Quantifier
  | universal
  | existential
  deriving DecidableEq

/-- Count new prenex blocks given a preceding quantifier, if any. Mathlib represents
existential quantification as a negated universal with a negated body. -/
def quantifierBlocks {L : FirstOrder.Language} {α : Type} :
    Option Quantifier → {k : ℕ} → L.BoundedFormula α k → ℕ
  | previous, _, .all φ =>
      (if previous = some .universal then 0 else 1) + quantifierBlocks (some .universal) φ
  | previous, _, .imp (.all (.imp φ .falsum)) .falsum =>
      (if previous = some .existential then 0 else 1) + quantifierBlocks (some .existential) φ
  | _, _, _ => 0

theorem main :
    ∃ (L : FirstOrder.Language.{0, 0}) (add : L.Functions 2) (M : L.Structure ℕ),
      letI : L.Structure ℕ := M
      Finite (Σ k, L.Functions k) ∧
      Finite (Σ k, L.Relations k) ∧
      (∀ a : Fin 2 → ℕ, M.funMap add a = a 0 + a 1) ∧
      hasComputableCompleteTheory M ∧
      ∀ n : ℕ, ∃ φ : L.Formula (Fin 1),
        (0 : Fin 1) ∈ φ.freeVarFinset ∧ φ.IsPrenex ∧ quantifierBlocks none φ = n ∧
        ∀ ψ : L.Formula (Fin 1),
          ((ψ.IsPrenex ∧ quantifierBlocks none ψ < n) →
            ¬ (∀ x : ℕ, (φ.Realize (fun _ => x) ↔ ψ.Realize (fun _ => x)))) := by sorry

end OMA.S_mo_483443
