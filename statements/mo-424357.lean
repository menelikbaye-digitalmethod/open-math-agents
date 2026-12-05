import Mathlib

/-!
# When does weak normalization imply strong normalization?

Source: https://mathoverflow.net/questions/424357
Credit: @xor2k

The question (MathOverflow 424357) reads:
  Is there a possibility to get strong normalization for some kind of λ-calculus out of weak
  normalization with some other assumptions?
  For example: The term (λ_y z)((λ_x xx)(λ_x xx)) is weakly normalizable and even confluent but
  not strongly normalizable. However, the subterm (λ_x xx)(λ_x xx) is not even weakly
  normalizable. Hence, I was wondering if confluence and weak normalization for all subterms is
  sufficient for strong normalization.

What is stated: the last sentence for the untyped λ-calculus with β-reduction, the calculus of
the example of the question: every term all of whose subterms are weakly normalizing is strongly
normalizing. Confluence is a property of the reduction relation of the untyped λ-calculus
(the Church-Rosser theorem) and holds for every term, so it is not repeated as a hypothesis. The
open request for further sufficient conditions is not stated.

Conventions (reading choices):
* Terms in de Bruijn notation: `var n`, application `app s t`, abstraction `lam t`; free
  variables such as z are indices that point past all binders.
* `rename` and `subst` are the usual capture-avoiding renaming and simultaneous substitution;
  `inst t s` substitutes `s` for the variable bound by `lam t` and lowers the other indices.
* `Step` is one step of β-reduction anywhere in a term (the compatible closure of the rule
  `app (lam t) s ⟶ inst t s`).
* `subterms t` lists t and, recursively, the subterms of its immediate parts (the body of an
  abstraction is a subterm, with its bound variable free).
* Weakly normalizing: some reduction sequence ends in a normal form (a term without a step).
  Strongly normalizing: no infinite reduction sequence, that is, the term is accessible for the
  converse of `Step`.
-/

namespace OMA.S_mo_424357

/-- Untyped λ-terms in de Bruijn notation. -/
inductive Term where
  | var (n : ℕ) : Term
  | app (s t : Term) : Term
  | lam (t : Term) : Term

/-- Renaming of the free variables by `ρ`. -/
def rename (ρ : ℕ → ℕ) : Term → Term
  | .var n => .var (ρ n)
  | .app s t => .app (rename ρ s) (rename ρ t)
  | .lam t => .lam (rename (fun n => Nat.casesOn n 0 fun m => ρ m + 1) t)

/-- Simultaneous capture-avoiding substitution of `σ n` for the free variable `n`. -/
def subst (σ : ℕ → Term) : Term → Term
  | .var n => σ n
  | .app s t => .app (subst σ s) (subst σ t)
  | .lam t => .lam (subst (fun n => Nat.casesOn n (.var 0) fun m => rename Nat.succ (σ m)) t)

/-- `inst t s`: the body `t` of `lam t` with `s` put in for the bound variable. -/
def inst (t s : Term) : Term := subst (fun n => Nat.casesOn n s fun m => .var m) t

/-- One step of β-reduction. -/
inductive Step : Term → Term → Prop where
  | beta (t s : Term) : Step (.app (.lam t) s) (inst t s)
  | appL {s s' : Term} (t : Term) : Step s s' → Step (.app s t) (.app s' t)
  | appR (s : Term) {t t' : Term} : Step t t' → Step (.app s t) (.app s t')
  | lam {t t' : Term} : Step t t' → Step (.lam t) (.lam t')

/-- The subterms of a term, the term itself included. -/
def subterms : Term → List Term
  | .var n => [.var n]
  | .app s t => .app s t :: (subterms s ++ subterms t)
  | .lam t => .lam t :: subterms t

/-- A normal form: no β-step is possible. -/
def IsNormal (t : Term) : Prop := ∀ u, ¬ Step t u

/-- Weak normalization: some reduction sequence reaches a normal form. -/
def WeaklyNormalizing (t : Term) : Prop :=
  ∃ u, Relation.ReflTransGen Step t u ∧ IsNormal u

/-- Strong normalization: every reduction sequence is finite. -/
def StronglyNormalizing (t : Term) : Prop := Acc (fun u v => Step v u) t

/-- Weak normalization of all subterms implies strong normalization. -/
theorem main : ∀ t : Term, (∀ s ∈ subterms t, WeaklyNormalizing s) → StronglyNormalizing t := by
  sorry

end OMA.S_mo_424357
