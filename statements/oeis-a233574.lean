import Mathlib

/-!
# Lei Zhou's balanced-ternary representation conjecture for A233574

A233010 and A233572 allow a balanced-ternary word to be padded on the left
to match its trailing zeros. The first set consists of words unchanged upon
reversal and the second of words changed into their digitwise negatives.
Words below are read units digit first. The choice of direction preserves
both symmetry conditions. A zero digit represents zero in both sets.

The defining sentence asks for the least a in the union such that |n−a| is
also in the union and |n−a| < a. It conjectures existence for all n ≥ 0.
The published Mathematica code uses 2a ≥ n and requires the other term to
belong to the opposite symmetry class. We keep the strict printed assertion
in the main declaration and also give the program's predicate explicitly.

Sources: https://oeis.org/A233574, https://oeis.org/A233010,
https://oeis.org/A233572. Credit: Lei Zhou (sequences and conjecture),
Robert Leshner (@rleshner, formalization).
-/

namespace OMA.S_oeis_a233574

def value : List ℤ → ℤ
  | [] => 0
  | d::w => d+3*value w

def digits (w : List ℤ) : Prop := ∀ d∈w, -1 ≤ d ∧ d ≤ 1

def negate (w : List ℤ) := w.map (fun d => -d)

def palindrome (x : ℕ) : Prop :=
  ∃ w, digits w ∧ w.reverse=w ∧ value w=(x:ℤ)

def antipalindrome (x : ℕ) : Prop :=
  ∃ w, digits w ∧ w.reverse=negate w ∧ value w=(x:ℤ)

def printed (n a : ℕ) : Prop :=
  Nat.dist n a < a ∧ (palindrome a ∨ antipalindrome a) ∧
    (palindrome (Nat.dist n a) ∨ antipalindrome (Nat.dist n a))

def cross (n a : ℕ) : Prop :=
  (palindrome a ∧ antipalindrome (Nat.dist n a)) ∨
  (antipalindrome a ∧ palindrome (Nat.dist n a))

def program (n a : ℕ) : Prop := n ≤ 2*a ∧ cross n a

theorem main : ∀ n : ℕ, ∃ a : ℕ, IsLeast {a : ℕ | printed n a} a := by sorry

end OMA.S_oeis_a233574
