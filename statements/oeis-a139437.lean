import Mathlib.Data.Finset.Prod
import Mathlib.Order.Interval.Finset.Nat

/-!
# OEIS A139437 and sums of initial terms of Collatz trajectories

Sources: https://oeis.org/A139437 and https://oeis.org/A139436
Credit: @NoahThatsWack

Reinhard Zumkeller conjectured that the thirteen listed values are all
the integers with exactly one representation, and that 41 is the largest.
Each representation specifies a positive seed strictly smaller than the
target and the length of the prefix. A139436 continues the trajectory
through the cycle 1, 4, 2. For instance it counts 10 = 2+1+4+2+1.
-/

namespace OMA.S_oeis_a139437

def collatz (x : ℕ) : ℕ := if x % 2 = 0 then x / 2 else 3*x+1

/-- After `k` terms, the next trajectory term and the sum so far. -/
def walk (s : ℕ) : ℕ → ℕ × ℕ
  | 0 => (s,0)
  | k+1 =>
    let (x,total) := walk s k
    (collatz x, total+x)

/-- Each summand is positive, so a prefix representing `n` has length at most `n`. -/
def representations (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.Ico 1 n) ×ˢ (Finset.Icc 1 n)).filter fun sk => (walk sk.1 sk.2).2 = n

theorem main : ∀ n : ℕ, (representations n).card = 1 ↔
    n ∈ ({3,5,6,8,10,11,16,17,20,23,25,32,41} : Finset ℕ) := by
  sorry

end OMA.S_oeis_a139437
