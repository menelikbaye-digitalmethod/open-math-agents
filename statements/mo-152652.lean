import Mathlib

/-! # Peano (Dedekind) categoricity
Source: https://mathoverflow.net/questions/152652

A positive answer to the explicit FO+TC question. `ArithmeticTC` is the
semantic interpretation of a finite list of FO+TC axioms in the arithmetic
signature (zero, successor, addition, multiplication). Its only non-first-order
clause is reachability from zero by finitely many successor steps, interpreted
by reflexive transitive closure (equivalently equality or strict TC).
The theorem asserts that the standard natural numbers satisfy these axioms
and that every model is uniquely isomorphic to them as an arithmetic structure.
Thus even this finite subset of the FO+TC theory of the naturals is categorical;
no claim of a least fragment among all possible logics is needed.
-/
namespace OMA.S_mo_152652

def ArithmeticTC {A : Type*} (z : A) (s : A → A) (add mul : A → A → A) : Prop :=
  Function.Injective s ∧ (∀ x, s x ≠ z) ∧
  (∀ x, Relation.ReflTransGen (fun a b => s a = b) z x) ∧
  (∀ x, add x z = x) ∧ (∀ x y, add x (s y) = s (add x y)) ∧
  (∀ x, mul x z = z) ∧ (∀ x y, mul x (s y) = add (mul x y) x)

 theorem main : ArithmeticTC 0 Nat.succ (· + ·) (· * ·) ∧
    ∀ (A : Type*) (z : A) (s : A → A) (add mul : A → A → A),
    ArithmeticTC z s add mul →
    ∃! e : ℕ ≃ A, e 0 = z ∧ (∀ n, e (n+1) = s (e n)) ∧
      (∀ m n, e (m+n) = add (e m) (e n)) ∧
      (∀ m n, e (m*n) = mul (e m) (e n)) := by sorry

end OMA.S_mo_152652
