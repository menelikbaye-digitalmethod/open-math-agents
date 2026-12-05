import Mathlib

/-!
# An independent basis for identities of positive rational division

Source: https://mathoverflow.net/questions/214515

The question asks for a maximal independent set of identities in the language
with division as its only operation. A basis consists of equality of diagonal
quotients, cancellation by a diagonal quotient on the right, and the medial
law. These laws hold in positive rational division, imply every identity
valid there, and each can fail in a model of the other two.
-/

namespace OMA.S_mo_214515

inductive Expr (n : ℕ)
  | var : Fin n → Expr n
  | quot : Expr n → Expr n → Expr n

def Expr.eval {n : ℕ} {D : Type} (d : D → D → D) (v : Fin n → D) : Expr n → D
  | .var i => v i
  | .quot s t => d (s.eval d v) (t.eval d v)

def diag {D : Type} (d : D → D → D) : Prop :=
  ∀ a b, d a a = d b b

def unit {D : Type} (d : D → D → D) : Prop :=
  ∀ a b, d a (d b b) = a

def medial {D : Type} (d : D → D → D) : Prop :=
  ∀ a b c e, d (d a b) (d c e) = d (d a c) (d b e)

def PositiveRat := {q : ℚ // 0 < q}

def positiveDiv (a b : PositiveRat) : PositiveRat :=
  ⟨a.val / b.val, div_pos a.property b.property⟩

theorem main :
    (diag positiveDiv ∧ unit positiveDiv ∧ medial positiveDiv) ∧
    (∀ (n : ℕ) (s t : Expr n),
      (∀ v : Fin n → PositiveRat, s.eval positiveDiv v = t.eval positiveDiv v) ↔
      ∀ (D : Type) (d : D → D → D), diag d → unit d → medial d →
        ∀ v : Fin n → D, s.eval d v = t.eval d v) ∧
    (∃ (D : Type) (d : D → D → D), ¬ diag d ∧ unit d ∧ medial d) ∧
    (∃ (D : Type) (d : D → D → D), diag d ∧ ¬ unit d ∧ medial d) ∧
    (∃ (D : Type) (d : D → D → D), diag d ∧ unit d ∧ ¬ medial d) := by
  sorry

end OMA.S_mo_214515
