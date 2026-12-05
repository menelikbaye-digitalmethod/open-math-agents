import Mathlib

/-!
# A fixed point in Gödel–Löb logic with co-necessitation

Source: https://mathoverflow.net/questions/223525
Credit: @harryxo

Let Γ be a modal formula with GL ⊢ Γ ↔ ¬□Γ. Extend GL with the rule
that a theorem □A licenses the theorem A. The question asks whether both
Γ and ¬Γ are underivable in this extension. A disproof would exhibit
such a fixed point with a derivation of it or its negation.

Formalization notes:
* Atoms are indexed by natural numbers. Negation is implication to falsity,
  and equivalence is the conjunction of both implications.
* A propositional tautology is true under every assignment to atoms and
  boxed subformulas. The derivability predicate also includes distribution,
  Löb's principle, modus ponens, and necessitation.
* The Boolean parameter enables co-necessitation. Every rule acts on
  theorem derivations without open hypotheses.
-/

namespace OMA.S_mo_223525

inductive Formula where
  | atom : ℕ → Formula
  | falsum : Formula
  | imp : Formula → Formula → Formula
  | conj : Formula → Formula → Formula
  | box : Formula → Formula

def Formula.neg (p : Formula) : Formula := .imp p .falsum

def Formula.equiv (p q : Formula) : Formula := .conj (.imp p q) (.imp q p)

def propositionalValue (v : Formula → Prop) : Formula → Prop
  | .atom n => v (.atom n)
  | .falsum => False
  | .imp p q => propositionalValue v p → propositionalValue v q
  | .conj p q => propositionalValue v p ∧ propositionalValue v q
  | .box p => v (.box p)

inductive Derivable (withCoNec : Bool) : Formula → Prop where
  | tautology (p : Formula) :
      (∀ v, propositionalValue v p) → Derivable withCoNec p
  | distribution (p q : Formula) :
      Derivable withCoNec (.imp (.box (.imp p q)) (.imp (.box p) (.box q)))
  | loeb (p : Formula) :
      Derivable withCoNec (.imp (.box (.imp (.box p) p)) (.box p))
  | modusPonens {p q : Formula} :
      Derivable withCoNec (.imp p q) → Derivable withCoNec p → Derivable withCoNec q
  | necessitation {p : Formula} : Derivable withCoNec p → Derivable withCoNec (.box p)
  | coNecessitation {p : Formula} :
      withCoNec = true → Derivable withCoNec (.box p) → Derivable withCoNec p

theorem main : ∀ Γ : Formula, Derivable false (Γ.equiv Γ.box.neg) →
    ¬ Derivable true Γ ∧ ¬ Derivable true Γ.neg := by
  sorry

end OMA.S_mo_223525
