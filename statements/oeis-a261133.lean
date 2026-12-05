import Mathlib

/-!
Tiberiu Szocs-Mihai's A261133 takes the greatest index attaining the
maximum sum of Euclidean remainders in row n of Clark Kimberling's
A049828. Each call to T adds the new remainder and continues with the
divisor and that remainder. The search interval is exactly 1 through n.

Szocs-Mihai proved that the maximum value divided by n tends to 1
(A049831); his January 2011 article leaves the limiting position of the
maximum as a conjecture.
Sources: https://oeis.org/A261133, https://oeis.org/A049828,
https://oeis.org/A049831,
https://mathticks.blogspot.com/2011/01/discrete-connections-part-iv.html.
-/

namespace OMA.S_oeis_a261133
open Finset Filter

def T (n k : ℕ) : ℕ := if h : k=0 then 0 else n%k + T k (n%k)
termination_by k
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero h)

def rowMax (n : ℕ) := (Icc 1 n).sup (T n)
def winners (n : ℕ) := (Icc 1 n).filter fun k ↦ T n k=rowMax n
def a (n : ℕ) := (winners n).sup id

def Statement : Prop :=
  Tendsto (fun n : ℕ ↦ (a n:ℝ)/n) atTop (nhds ((Real.sqrt 5-1)/2))

theorem main : Statement := by sorry
end OMA.S_oeis_a261133
