import Mathlib.Computability.RegularExpressions
import Mathlib.Data.List.OfFn

/-!
# Counting fixed-length words via monotone DNF

https://mathoverflow.net/a/374798

Each clause is a Boolean mask of the variables required to be true.
The construction is parsimonious: the accepted words are precisely the
satisfying assignments written as words, each of length n.
-/

namespace OMA.S_mo_162186

open RegularExpression

def symbolRegex (required : Bool) : RegularExpression Bool :=
  if required then char true else char false + char true

def clauseRegex : {n : ℕ} → (Fin n → Bool) → RegularExpression Bool
  | 0, _ => 1
  | n + 1, clause => symbolRegex (clause 0) * clauseRegex (fun i : Fin n => clause i.succ)

def dnfRegex {n : ℕ} : List (Fin n → Bool) → RegularExpression Bool
  | [] => 0
  | clause :: clauses => clauseRegex clause + dnfRegex clauses

def regexNodes : RegularExpression Bool → ℕ
  | .zero | .epsilon | .char _ => 1
  | .plus left right | .comp left right => regexNodes left + regexNodes right + 1
  | .star body => regexNodes body + 1

theorem main :
    ∀ (n : ℕ) (clauses : List (Fin n → Bool)),
      regexNodes (dnfRegex clauses) ≤ clauses.length * (4 * n + 2) + 1 ∧
      ∀ word : List Bool, word ∈ (dnfRegex clauses).matches' ↔
        ∃! assignment : Fin n → Bool, word = List.ofFn assignment ∧
          ∃ clause ∈ clauses, ∀ i, clause i = true → assignment i = true := by
  sorry

end OMA.S_mo_162186
