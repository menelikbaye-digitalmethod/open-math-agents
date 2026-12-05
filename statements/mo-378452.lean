import Mathlib

/-!
# Can Robinson arithmetic prove any interesting theorems?

Source: https://mathoverflow.net/questions/378452

The two-squares obstruction survives in every model of Q, even for unrestricted
(model-valued) putative roots. For each standard integer failing the classical
prime-factor test, this gives a universal Diophantine nonrepresentation theorem
of Q. More precisely, all representations of standard targets descend to ℕ.
-/
namespace OMA.S_mo_378452

structure QModel where
  M : Type
  zero : M
  succ : M → M
  add : M → M → M
  mul : M → M → M
  inj : Function.Injective succ
  nz : ∀ x, succ x ≠ zero
  pred : ∀ x, x = zero ∨ ∃ y, x = succ y
  az : ∀ x, add x zero = x
  asu : ∀ x y, add x (succ y) = succ (add x y)
  mz : ∀ x, mul x zero = zero
  msu : ∀ x y, mul x (succ y) = add (mul x y) x

def num (Q : QModel) : ℕ → Q.M
  | 0 => Q.zero
  | n+1 => Q.succ (num Q n)

def represents (Q : QModel) (n : ℕ) (x y : Q.M) : Prop :=
  Q.add (Q.mul x x) (Q.mul y y) = num Q n

theorem main : ∀ (Q : QModel) (n : ℕ),
    (∀ x y, represents Q n x y → ∃ a b : ℕ, x = num Q a ∧ y = num Q b ∧ a^2 + b^2 = n) ∧
    ((∃ x y, represents Q n x y) ↔ ∀ p ∈ n.primeFactors, p % 4 = 3 → Even (padicValNat p n)) := by sorry

end OMA.S_mo_378452
