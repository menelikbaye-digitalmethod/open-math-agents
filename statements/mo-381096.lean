import Mathlib
/-! # Complexity of polynomial inequalities
Source: https://mathoverflow.net/questions/381096

A linear-output local reduction from 3-SAT. Polynomial input is represented by
integer arithmetic expressions, each interpreted as a nonnegative constraint.
-/
namespace OMA.S_mo_381096
abbrev Lit (n : ℕ) := Bool × Fin n
abbrev Clause (n : ℕ) := Lit n × Lit n × Lit n
def holds {n} (a : Fin n → Bool) (l : Lit n) : Prop := a l.2 = l.1
instance {n} (a : Fin n → Bool) (l : Lit n) : Decidable (holds a l) := inferInstanceAs (Decidable (a l.2 = l.1))
def sat {n} (a : Fin n → Bool) (c : Clause n) : Prop := holds a c.1 ∨ holds a c.2.1 ∨ holds a c.2.2
inductive Expr (n : ℕ) where
 | var : Fin n → Expr n
 | num : ℤ → Expr n
 | add : Expr n → Expr n → Expr n
 | sub : Expr n → Expr n → Expr n
 | mul : Expr n → Expr n → Expr n
namespace Expr
def val {n} (x : Fin n → ℝ) : Expr n → ℝ
 | var i => x i
 | num k => k
 | add s t => val x s + val x t
 | sub s t => val x s - val x t
 | mul s t => val x s * val x t
end Expr
open Expr
def bit {n} (i : Fin n) : Expr n := mul (var i) (sub (num 1) (var i))
def term {n} (l : Lit n) : Expr n := if l.1 then var l.2 else sub (num 1) (var l.2)
def row {n} (c : Clause n) : Expr n := sub (add (term c.1) (add (term c.2.1) (term c.2.2))) (num 1)
def reduce {n} (F : List (Clause n)) : List (Expr n) := (List.finRange n).map bit ++ (List.finRange n).map (fun i => sub (num 0) (bit i)) ++ F.map row

theorem main : ∀ (n : ℕ) (F : List (Clause n)), (reduce F).length = 2*n + F.length ∧ ((∃ a, ∀ c ∈ F, sat a c) ↔ ∃ x, ∀ p ∈ reduce F, 0 ≤ val x p) := by sorry
end OMA.S_mo_381096
