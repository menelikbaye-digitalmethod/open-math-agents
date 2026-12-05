import Mathlib

/-!
# Four connected colors on a slanted strip, OEIS A165381

Source: https://oeis.org/A165381. Submitted by @VestigeClub.

In row i (starting at 0) the four absolute column coordinates are
i+j for j=0,1,2,3. Horizontal and vertical unit-grid edges only join
consecutive diagonal layers 2i+j. Each layer has at most two cells.
Its inner cell has j=1 or 2, its outer cell j=0 or 3. Between consecutive
layers all existing pairs are edges except outer-to-outer. The four corner
colors, in diagonal order, are 1 at outer layer 0, 2 at outer layer 3,
3 at outer layer 2n-2, and 4 at outer layer 2n+1.

A state records the previous layer's inner and outer colors p and q
(0 represents an absent cell), a four-bit mask of colors whose components
have closed, and two flags. The first flag says p and q are already
connected in the prefix. The second says that the inner cell has two
same-colored predecessors. On adding inner r and outer s, the new outer
can only join the old inner, while the new inner can join either old cell.
A closed color cannot return. Two distinct old components of a single
color cannot disappear together. When an old outer's color survives only
as the new outer, its old component must already join the old inner.
These three tests prevent losing one component and keeping another of its
color. The two new cells join exactly when they agree with the old inner.
Removing the last layer closes all four required components.
The old inner cell has degree four in its color exactly if its full flag is set and both new cells match it. That step is forbidden. An outer cell has at most two neighbors.

With n at least three, the first four layers and last four layers have
fixed shapes. The intervening 2(n-3) layers each have both cells present.
The n=2 strip has six layers and is listed separately because its corner
layers overlap that division. With n below two the four distinguished
corners cannot carry their prescribed distinct colors.
-/

namespace OMA.S_oeis_a165381

abbrev Phase := List ℕ × List ℕ

def colors : List ℕ := [1,2,3,4]

def pack (p q mask : ℕ) (joined full : Bool) : ℕ :=
  p+5*q+25*mask+(if joined then 400 else 0)+(if full then 800 else 0)

def maskOf (st : ℕ) : ℕ := st/25%16

def seen (m v : ℕ) : Bool := v != 0 && m.testBit (v-1)

def drop (m v r s : ℕ) : ℕ :=
  if v = 0 ∨ v = r ∨ v = s then m else m ||| (1 <<< (v-1))

def advance (st r s : ℕ) : Option ℕ :=
  let p := st%5
  let q := st/5%5
  let m := maskOf st
  let joined := st/400%2 != 0
  let full := st/800%2 != 0
  if seen m r || seen m s then none
  else if p != 0 && p == q && !joined && p != r && p != s then none
  else if q != 0 && r != q && s == q && !(p == q && joined) then none
  else if true && full && r == p && s == p then none
  else some (pack r s (drop (drop m p r s) q r s)
    (r != 0 && r == s && p == r) (r != 0 && p == r && q == r))

def nextLayer (st : ℕ) (ph : Phase) : List ℕ :=
  ph.1.flatMap (fun r => ph.2.filterMap (fun s => advance st r s))

def run (states : List ℕ) (phases : List Phase) : List ℕ :=
  phases.foldl (fun old ph => old.flatMap (fun st => nextLayer st ph)) states

def starterStates : List ℕ :=
  run [0] [([0],[1]), (colors,[0]), (colors,colors), (colors,[2])]

def accepted (states : List ℕ) : ℕ :=
  (states.filter (fun s => maskOf s == 15)).length

def finish (s : ℕ) : ℕ :=
  accepted (run [s] [(colors,[3]), (colors,colors), (colors,[0]), ([0],[4]), ([0],[0])])

def ways : ℕ → ℕ → ℕ
  | 0, s => finish s
  | k+1, s => ((nextLayer s (colors,colors)).map (ways k)).sum

def a : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | 2 => accepted (run [0] [([0],[1]), (colors,[0]), (colors,[3]), (colors,[2]),
      (colors,[0]), ([0],[4]), ([0],[0])])
  | k+3 => (starterStates.map (ways (2*k))).sum

theorem main :
    (let X : PowerSeries ℚ := PowerSeries.X
     PowerSeries.mk (fun n => (a n : ℚ)) * (1-X)^3 =
       X^2 * (37 + 174*X + 268*X^2 + 249*X^3 + 58*X^4 + 13*X^5 + X^6)) ∧
    (∀ n : ℕ, 5 < n → (a n : ℚ) = 4*(817 - 540*(n:ℚ) + 100*(n:ℚ)^2)) ∧
    (∀ n : ℕ, 9 ≤ n → (a n : ℚ) = 3*a (n-1) - 3*a (n-2) + a (n-3)) := by
  sorry

end OMA.S_oeis_a165381
