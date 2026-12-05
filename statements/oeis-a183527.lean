import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Int.Basic
import Mathlib.Order.Monotone.Basic

/-!
# Four-term Ulam numbers and their ordinary generating function
Jonathan Vos Post and Alois P. Heinz, OEIS A183527, https://oeis.org/A183527.
The coefficients of the numerator are listed in ascending degree, with
denominator (1-X)(1-X^73). The initial zero is the coefficient of degree zero.
-/
namespace OMA.S_oeis_a183527

def numerator : List ℤ := [0, 1, 1, 1, 1, 6, 6, 1, 1, 1, 3, 42, 1, 1, 2, 1, 59, 4, 56, 2, 1, 3, 58, 1, 2, 58, 1, 4, 56, 2, 1, 59, 5, 55, 1, 2, 1, 2, 58, 1, 2, 58, 1, 4, 56, 2, 1, 2, 58, 1, 59, 6, 54, 1, 1, 2, 1, 1, 59, 2, 58, 1, 4, 56, 2, 1, 2, 58, 1, 59, 6, 54, 1, 1, 1, 0, 0, 58, -4, 52, 0, 58, 66, 51, -41, 0, 1, -1, 0, 0, -2, 2, -1, 3, 53, -56, 0, 0, 0, 0, 55, -50, 52, 0, -58, -3, -54, 0, 57, 1, 56, -57, 58, 65, -2, 1, -3, -53, 56, 0, 0, 0, 0, 0, 61]

def uniqueSum (S : Set ℕ) (m : ℕ) : Prop :=
  ∃! t : Finset ℕ, t.card = 4 ∧ (∀ x ∈ t, x ∈ S) ∧ ∑ x ∈ t, x = m

def back (a : ℕ → ℕ) (n d : ℕ) : ℤ := if d ≤ n then (a (n-d) : ℤ) else 0

theorem main : ∃ a : ℕ → ℕ, a 0 = 0 ∧ StrictMono a ∧
    (∀ j ≤ 4, a j = j) ∧
    (∀ m > 4, m ∈ Set.range (fun j => a (j+1)) ↔
      uniqueSum (Set.range (fun j => a (j+1))) m) ∧
    ∀ n, (a n : ℤ) - back a n 1 - back a n 73 + back a n 74 =
      (numerator[n]?).getD 0 := by
  sorry

end OMA.S_oeis_a183527
