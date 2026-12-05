import Mathlib.Computability.Primrec.List

/-!
# Evaluation of terms built from finitely many primitive recursive functions

Source: https://mathoverflow.net/questions/337475

Suppose $f_1, f_2, \dots, f_n$ is a finite list of primitive recursive functions, and consider the
set of terms $T$ that can be constructed from $f_1, \dots, f_n$ and the constant $0$. Must the
evaluation function $e$ that takes the Gödel number of a term in $T$ to the natural number to
which it evaluates also be primitive recursive?
-/

namespace OMA.S_mo_337475

/-- Terms built from a finite list of function symbols `f_0, ..., f_{n-1}` (of arities `arity i`)
and the constant `0`. -/
inductive Term {n : ℕ} (arity : Fin n → ℕ) : Type
  | zero : Term arity
  | app (i : Fin n) (args : Fin (arity i) → Term arity) : Term arity

/-- Standard Cantor-pairing Gödel numbering of terms in `Term arity`. -/
def godel {n : ℕ} {arity : Fin n → ℕ} : Term arity → ℕ
  | .zero => 0
  | .app i args => Nat.pair i.1 (Encodable.encode (List.ofFn fun j => godel (args j))) + 1

/-- Evaluation of a term in `Term arity` under an interpretation `f` of the function symbols. -/
def eval {n : ℕ} {arity : Fin n → ℕ} (f : (i : Fin n) → (Fin (arity i) → ℕ) → ℕ) :
    Term arity → ℕ
  | .zero => 0
  | .app i args => f i (fun j => eval f (args j))

/-- Given any finite list of primitive recursive functions `f_0, ..., f_{n-1}` (of arbitrary finite
arities), the evaluation function `e : ℕ → ℕ` taking the Gödel number of any term built from
`f_0, ..., f_{n-1}` and `0` to its value (and `0` on non-term codes) is primitive recursive. -/
theorem main :
    ∀ (n : ℕ) (arity : Fin n → ℕ) (f : (i : Fin n) → (Fin (arity i) → ℕ) → ℕ),
      (∀ i, Primrec (f i)) →
      ∃ e : ℕ → ℕ, Nat.Primrec e ∧
        (∀ t : Term arity, e (godel t) = eval f t) ∧
        (∀ m : ℕ, (∀ t : Term arity, godel t ≠ m) → e m = 0) := by
  sorry

end OMA.S_mo_337475
