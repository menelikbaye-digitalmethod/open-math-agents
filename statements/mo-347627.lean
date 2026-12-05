import Mathlib

/-! # Imaginary roots in Ẽ₈
Source: https://mathoverflow.net/questions/347627

We use the standard combinatorial description of Kac–Moody imaginary roots:
if K consists of the nonzero nonnegative lattice vectors with connected support
and nonpositive simple-coroot pairings, the positive imaginary roots are W K,
and the negative imaginary roots are their negatives. The indices 0 through 7
label α₁ through α₈, and index 8 labels β.
-/

namespace OMA.S_mo_347627

abbrev Lattice := Fin 9 → ℤ

def adj (i j : Fin 9) : Prop :=
  (i.val + 1 = j.val ∧ j.val < 8) ∨
  (j.val + 1 = i.val ∧ i.val < 8) ∨
  (i = 2 ∧ j = 8) ∨ (i = 8 ∧ j = 2)

def cartan (x : Lattice) : Lattice :=
  ![2*x 0-x 1, 2*x 1-x 0-x 2, 2*x 2-x 1-x 3-x 8,
    2*x 3-x 2-x 4, 2*x 4-x 3-x 5, 2*x 5-x 4-x 6,
    2*x 6-x 5-x 7, 2*x 7-x 6, 2*x 8-x 2]

def connectedSupport (x : Lattice) : Prop :=
  ∀ i j, x i ≠ 0 → x j ≠ 0 →
    Relation.ReflTransGen (fun a b => adj a b ∧ x a ≠ 0 ∧ x b ≠ 0) i j

def fundamental (x : Lattice) : Prop :=
  x ≠ 0 ∧ (∀ i, 0 ≤ x i) ∧ connectedSupport x ∧ (∀ i, cartan x i ≤ 0)

def reflect (i : Fin 9) (x : Lattice) : Lattice :=
  fun j => x j - if j = i then cartan x i else 0

inductive PositiveImaginary : Lattice → Prop
  | base {x} : fundamental x → PositiveImaginary x
  | step {x} (i) : PositiveImaginary x → PositiveImaginary (reflect i x)

def Imaginary (x : Lattice) : Prop := PositiveImaginary x ∨ PositiveImaginary (-x)

def gamma : Lattice := ![2,4,6,5,4,3,2,1,3]

def mult (k : ℤ) : Lattice := fun i => k * gamma i

def degree (x : Lattice) : ℤ := x 8

theorem main :
    (∀ x : Lattice, Imaginary x ↔ ∃ k : ℤ, k ≠ 0 ∧ x = mult k) ∧
    (∀ k : ℤ, degree (mult k) = 3 * k) := by sorry

end OMA.S_mo_347627
