import Mathlib

/-!
# MathOverflow 480132: A quasi-equation strictly between adjacent equations

https://mathoverflow.net/questions/480132 asks whether equations in a
single-binary-operation signature can be adjacent under implication while
having a quasi-equation strictly between them.
-/

namespace OMA.S_mo_480132

inductive Term
  | var (index : ℕ)
  | op (left right : Term)

def Term.eval {α : Type} (op : α → α → α) (assign : ℕ → α) : Term → α
  | .var i => assign i
  | .op t u => op (t.eval op assign) (u.eval op assign)

abbrev Equation := Term × Term

def Equation.holds {α : Type} (op : α → α → α) (assign : ℕ → α)
    (e : Equation) : Prop :=
  e.1.eval op assign = e.2.eval op assign

structure QuasiEquation where
  premises : List Equation
  conclusion : Equation

def QuasiEquation.valid (q : QuasiEquation) (α : Type) (op : α → α → α) : Prop :=
  ∀ assign : ℕ → α, (∀ e ∈ q.premises, e.holds op assign) →
    q.conclusion.holds op assign

def asQuasi (e : Equation) : QuasiEquation := ⟨[], e⟩

def implies (p q : QuasiEquation) : Prop :=
  ∀ (α : Type) (op : α → α → α), p.valid α op → q.valid α op

def strictlyBelow (p q : QuasiEquation) : Prop :=
  implies q p ∧ ¬ implies p q

theorem main :
    ∃ e e' : Equation,
      strictlyBelow (asQuasi e) (asQuasi e') ∧
      (¬ ∃ mid : Equation,
        strictlyBelow (asQuasi e) (asQuasi mid) ∧
        strictlyBelow (asQuasi mid) (asQuasi e')) ∧
      ∃ q : QuasiEquation,
        strictlyBelow (asQuasi e) q ∧ strictlyBelow q (asQuasi e') := by
  sorry

end OMA.S_mo_480132
