import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# OEIS A283436, the Hankel transform of A191529

Source: https://oeis.org/A283436, both conjectures of Colin Barker (2018).
Credit: @jiyongparkphysics

The input sequence uses Wesley Ivan Hurt's second-difference formula from
https://oeis.org/A191529, with its first two terms specified separately.
The Hankel determinant at n has n+1 rows and columns and starts with s(0).
The formal series has offset zero. Its denominator has constant term one.
-/

namespace OMA.S_oeis_a283436

def middle (n : ℕ) : ℤ := n.choose (n/2)

def s : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | n+2 => middle (n+2) - 2*middle (n+1) + middle n

noncomputable def a (n : ℕ) : ℤ :=
  (Matrix.of fun i j : Fin (n+1) => s (i.val+j.val)).det

open PowerSeries in
theorem main :
    mk a * ((1-X)^3 * (1+X)^2 * (1-X+X^2) * (1+X+X^2)^2) =
      1+X-X^3-4*X^4-4*X^5-9*X^6-5*X^7-3*X^8-X^9+X^10 ∧
    ∀ n : ℕ, 10 < n →
      a n = a (n-2)+a (n-3)-a (n-5)+a (n-6)-a (n-8)-a (n-9)+a (n-11) := by
  sorry

end OMA.S_oeis_a283436
