import Mathlib

/-!
# A proper elementary end extension of standard arithmetic

Roman Kossak, *63 Years of the MacDowell-Specker Theorem*, Section 2,
the standard-model existence result following Theorem 2.
https://arxiv.org/abs/2208.03156

The structure of natural numbers with zero, one, addition, multiplication, and
strict order has a proper elementary extension. Every element outside the image
of the elementary embedding is above every standard natural number.
-/

namespace OMA.S_arxiv_2208_03156

open FirstOrder FirstOrder.Language

inductive ArithmeticFunction : ℕ → Type
  | zero : ArithmeticFunction 0
  | one : ArithmeticFunction 0
  | add : ArithmeticFunction 2
  | mul : ArithmeticFunction 2

inductive ArithmeticRelation : ℕ → Type
  | lt : ArithmeticRelation 2

def arithmetic : Language := ⟨ArithmeticFunction, ArithmeticRelation⟩

instance : arithmetic.Structure ℕ where
  funMap
    | ArithmeticFunction.zero, _ => 0
    | ArithmeticFunction.one, _ => 1
    | ArithmeticFunction.add, v => v 0 + v 1
    | ArithmeticFunction.mul, v => v 0 * v 1
  RelMap
    | ArithmeticRelation.lt, v => v 0 < v 1

theorem main :
    ∃ (N : Type) (_ : arithmetic.Structure N) (e : ℕ ↪ₑ[arithmetic] N),
      ¬ Function.Surjective e ∧
      ∀ z ∉ Set.range e, ∀ n : ℕ, Structure.RelMap (L := arithmetic) ArithmeticRelation.lt ![e n, z] := by
  sorry

end OMA.S_arxiv_2208_03156
