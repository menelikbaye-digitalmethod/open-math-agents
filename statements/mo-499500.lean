import Mathlib

namespace OMA.S_mo_499500

/-- In the language of unital rings, an equality between terms involving
only x is equivalent to a polynomial equation with integer coefficients.
Every quantifier binds the same variable x, shadowing any outer binder. -/
inductive Formula where
  | falsum
  | vanishes (p : Polynomial ℤ)
  | implies (left right : Formula)
  | forallX (body : Formula)

def Formula.IsClosed : Formula → Prop
  | .falsum => True
  | .vanishes p => ∀ n : ℕ, 0 < n → p.coeff n = 0
  | .implies left right => left.IsClosed ∧ right.IsClosed
  | .forallX _ => True

def Formula.Holds {R : Type} [Ring R] : Formula → R → Prop
  | .falsum, _ => False
  | .vanishes p, x => p.eval₂ (Int.castRingHom R) x = 0
  | .implies left right, x => left.Holds x → right.Holds x
  | .forallX body, _ => ∀ x : R, body.Holds x

abbrev Sentence := {p : Formula // p.IsClosed}

def ForcesCommutativity (p : Sentence) : Prop :=
  ∀ (R : Type) [Ring R], p.val.Holds (0 : R) → ∀ x y : R, x * y = y * x

def ImpliesInRings (p q : Sentence) : Prop :=
  ∀ (R : Type) [Ring R], p.val.Holds (0 : R) → q.val.Holds (0 : R)

/-- MathOverflow 499500, the question about the set A. Is there a greatest
one-variable sentence among those implying commutativity, ordered by implication
over the theory of unital rings? -/
theorem main :
    ∃ p : Sentence,
      ForcesCommutativity p ∧
        ∀ q : Sentence, ForcesCommutativity q → ImpliesInRings q p := by
  sorry

end OMA.S_mo_499500
