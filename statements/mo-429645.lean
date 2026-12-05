import Mathlib

/-!
# The highest degree of a polynomial on a finite group

Source: https://mathoverflow.net/questions/429645
Credit: @zarnab222-dev

The question defines a polynomial on a group X as a map f(x) = a_0 x a_1 x ... x a_n with n >= 1,
its degree as the least such n, and asks (Problem 2): Is deg(f) <= |X| for any polynomial
f : X -> X on a finite group X? This states the special case X = S_3, realized as
DihedralGroup 3 (the symmetric group of the triangle, of order 6): every polynomial on it has a
representation with between 1 and |X| = 6 occurrences of x, i.e. its degree is at most |X|.
Convention: `polyEval a0 [a_n, ..., a_1] x = a0 * x * a_1 * x * ... * x * a_n`, so the list of
coefficients after a_0 is written last-to-first and its length is the number of occurrences of x.
-/

namespace OMA.S_mo_429645

/-- `polyEval a0 [a_n, ..., a_1] x = a0 * x * a_1 * x * ... * x * a_n`. -/
def polyEval {X : Type*} [Mul X] (a0 : X) : List X → X → X
  | [], _ => a0
  | a :: as, x => polyEval a0 as x * x * a

theorem main : ∀ (a0 : DihedralGroup 3) (as : List (DihedralGroup 3)), as ≠ [] →
    ∃ (b0 : DihedralGroup 3) (bs : List (DihedralGroup 3)),
      1 ≤ bs.length ∧ bs.length ≤ Fintype.card (DihedralGroup 3) ∧
        ∀ x, polyEval a0 as x = polyEval b0 bs x := by
  sorry

end OMA.S_mo_429645
