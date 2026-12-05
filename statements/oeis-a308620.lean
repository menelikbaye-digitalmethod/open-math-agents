import Mathlib

/-!
# Generating function and recurrence for OEIS A308620

The sequence counts the components of the state graph on an unlabeled path
in the parameter regime a+b ≤ 2. The finite binomial formula in the OEIS
entry is Theorem 3, equation (4.2), of Burger, van der Merwe and van Vuuren.
By their Theorem 2 each such component contains exactly one steady state.
In each of its three sums, put i=m+1. For a given offset h the term is present
when 5m+h ≤ n. Its surplus length is n−5m−h, halved with integer division for
the reflection-fixed terms. We use zero as the constant coefficient.

Sources: https://oeis.org/A308620 and https://doi.org/10.1016/j.dam.2012.04.022.
Credit: R. J. Mathar (entry) and Harvey P. Dale (recurrence conjecture).
-/

namespace OMA.S_oeis_a308620

open Finset PowerSeries

def block (h stride slope intercept n : ℕ) : ℚ :=
  ∑ m ∈ range (n+1), if 5*m+h ≤ n then
    (Nat.choose (slope*m+intercept+(n-(5*m+h))/stride) (slope*m+intercept) : ℚ)
    else 0

def a (n : ℕ) : ℚ :=
  (if n=0 then 0 else 1) +
  (block 1 1 2 0 n + block 1 2 1 0 n + block 7 1 2 2 n + block 7 2 1 1 n)/2 +
    block 4 1 2 1 n

/-- Residual of Dale's order-ten recurrence at index k+10. -/
def residual (k : ℕ) : ℚ :=
  a (k+10)-2*a (k+9)+2*a (k+7)-a (k+6)-2*a (k+5)+2*a (k+4)+a k

theorem main :
    (let x : PowerSeries ℚ := X
     let d := (x^5+x^2-1)*(x^5-x^2+2*x-1)
     d * (mk a - 2*x) = -(x^2)*(-2+2*x+x^2-2*x^3+3*x^5+x^7+x^9)) ∧
    (∀ k : ℕ, residual (k+2)=0) ∧ residual 1=1 := by sorry

end OMA.S_oeis_a308620
