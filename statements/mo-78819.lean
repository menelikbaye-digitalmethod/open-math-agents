import Mathlib
/-! # Does Godel's incompleteness theorem admit a converse?
https://mathoverflow.net/questions/78819

A counterexample in a recursive first-order signature with equality and nullary predicates.
The domain-size axiom says exactly two elements. Predicate zero is a switch. The remaining
axioms are propositional clauses, effectively listed by a Boolean test at each stage:
when the switch has value b, predicate n+1 is forbidden the value v.
-/
namespace OMA.S_mo_78819
abbrev Rules := ℕ → ℕ → ℕ → ℕ → Bool
def Model (r : Rules) (D : Type) (p : ℕ → ℕ) : Prop :=
  Nonempty (D ≃ Fin 2) ∧ (∀ i, p i ≤ 1) ∧
  ∀ s n v, r s (p 0) n v = true → p (n+1) ≠ v
/-- The carrier of a finite-dimensional first-order interpretation, allowing even
arbitrary (not necessarily definable) domains and equivalence relations. -/
def InterpSucc (D : Type) : Prop := ∃ (k : ℕ) (U : Set (Fin k → D)) (e : Setoid U)
  (f : Quotient e → Quotient e), Function.Injective f ∧ ¬ Function.Surjective f
theorem main : ∃ r : Rules, Computable (fun x : ℕ × ℕ × ℕ × ℕ => r x.1 x.2.1 x.2.2.1 x.2.2.2) ∧
  (∃ p q, Model r (Fin 2) p ∧ Model r (Fin 2) q ∧ p 0 ≠ q 0) ∧
  (∃ p, Computable p ∧ Model r (Fin 2) p ∧ ∀ (D : Type) q, Model r D q → Computable q → Nonempty (D ≃ Fin 2) ∧ q = p) ∧
  (∀ (D : Type) p, Model r D p → ¬ InterpSucc D) := by sorry
end OMA.S_mo_78819
