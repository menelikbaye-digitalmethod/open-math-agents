import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Defs

/-!
# Mathar's recurrence for the binomial Motzkin sum
The terminating hypergeometric sum of Peter Luschny, https://oeis.org/A344502.
Expanding the two rising half-integer factors gives a factorial sum indexed
by the original outer index k and the inner hypergeometric index j.
-/
namespace OMA.S_oeis_a344502

def a (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n+1), (n.choose k : ℚ) *
    ∑ j ∈ Finset.range ((n-k)/2+1),
      ((k+1 : ℕ) : ℚ) * n.factorial /
        ((j.factorial : ℚ) * (k+j+1).factorial * (n-k-2*j).factorial)

def p (j : ℕ) (n : ℚ) : ℚ :=
  match j with
  | 0 => -4*(3035*n-11997)*(2*n+1)*(n+1)
  | 1 => 2*(153546*n^3-490325*n^2-62942*n+71982)
  | 2 => 2*(-452090*n^3+1745622*n^2-1405285*n-226200)
  | 3 => -2*(n-2)*(83741*n^2-200458*n-19650)
  | 4 => -3*(n-2)*(n-3)*(46423*n+6938)
  | _ => 0

theorem main : ∀ n : ℕ, 4 ≤ n → ∑ j ∈ Finset.range 5, p j n * a (n-j) = 0 := by
  sorry

end OMA.S_oeis_a344502

