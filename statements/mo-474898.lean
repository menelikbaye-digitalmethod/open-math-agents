import Mathlib

/-!
# A property of less-than in primitive recursive arithmetic

Source: https://mathoverflow.net/questions/474898
Credit: @harryxo

The question defines the arithmetic term K(x,y) as sg((x+1)−y) by primitive
recursive equations. It asks whether PRA proves that K(x,y+1) = 0 implies
K(x,y) = 0 or x = y, and asks about the implications (x+1)−y = 1 ⇒ x = y
and pred(a) = 1 ⇒ a = 2.

Formalization notes
* The domain is an arbitrary model of the first-order PRA fragment with zero,
  successor, predecessor, sign, truncated subtraction, and addition. Addition
  has its primitive recursive defining equations.
* The induction scheme is restricted to quantifier-free formulas from this
  signature. The variable `none` is the induction variable, and `some a`
  supplies a parameter with value `a`. Any formula uses only finitely many such
  parameters.
* `main` expresses validity in every model of this fragment, so first-order
  completeness yields derivability in the fragment and hence in PRA. It keeps
  the exact term for K as given in the question. A disproof would give a model
  of the fragment in which at least one of the implications fails.
-/

namespace OMA.S_mo_474898

universe u

/-- The arithmetic operations used in the question and the auxiliary addition. -/
structure Operations (M : Type u) where
  zero : M
  succ : M → M
  pred : M → M
  sign : M → M
  add : M → M → M
  sub : M → M → M

/-- Arithmetic terms in the signature of `Operations`. -/
inductive Term (V : Type u)
  | var : V → Term V
  | zero : Term V
  | succ : Term V → Term V
  | pred : Term V → Term V
  | sign : Term V → Term V
  | add : Term V → Term V → Term V
  | sub : Term V → Term V → Term V

def Term.eval {V M : Type u} (ops : Operations M) (v : V → M) : Term V → M
  | .var x => v x
  | .zero => ops.zero
  | .succ t => ops.succ (t.eval ops v)
  | .pred t => ops.pred (t.eval ops v)
  | .sign t => ops.sign (t.eval ops v)
  | .add t s => ops.add (t.eval ops v) (s.eval ops v)
  | .sub t s => ops.sub (t.eval ops v) (s.eval ops v)

/-- Quantifier-free formulas, with falsity and implication also expressing negation. -/
inductive Formula (V : Type u)
  | equal : Term V → Term V → Formula V
  | falsum : Formula V
  | implies : Formula V → Formula V → Formula V
  | disj : Formula V → Formula V → Formula V

def Formula.holds {V M : Type u} (ops : Operations M) (v : V → M) : Formula V → Prop
  | .equal a b => a.eval ops v = b.eval ops v
  | .falsum => False
  | .implies p q => p.holds ops v → q.holds ops v
  | .disj p q => p.holds ops v ∨ q.holds ops v

structure PRAModel (M : Type u) extends Operations M where
  succ_ne_zero : ∀ a, succ a ≠ zero
  succ_inj : Function.Injective succ
  pred_zero : pred zero = zero
  pred_succ : ∀ a, pred (succ a) = a
  sign_zero : sign zero = zero
  sign_succ : ∀ a, sign (succ a) = succ zero
  add_zero : ∀ a, add a zero = a
  add_succ : ∀ a b, add a (succ b) = succ (add a b)
  sub_zero : ∀ a, sub a zero = a
  sub_succ : ∀ a b, sub a (succ b) = pred (sub a b)
  induction_qf : ∀ p : Formula (Option M),
    (p.holds toOperations (fun v => v.getD zero)) →
    (∀ a, p.holds toOperations (fun v => v.getD a) →
      p.holds toOperations (fun v => v.getD (succ a))) →
    ∀ a, p.holds toOperations (fun v => v.getD a)

def PRAModel.lessTerm {M : Type u} (A : PRAModel M) (x y : M) : M :=
  A.sign (A.sub (A.succ x) y)

theorem main : ∀ {M : Type u} (A : PRAModel M),
    (∀ x y, A.lessTerm x (A.succ y) = A.zero → A.lessTerm x y = A.zero ∨ x = y) ∧
    (∀ x y, A.sub (A.succ x) y = A.succ A.zero → x = y) ∧
    (∀ a, A.pred a = A.succ A.zero → a = A.succ (A.succ A.zero)) := by
  sorry

end OMA.S_mo_474898
