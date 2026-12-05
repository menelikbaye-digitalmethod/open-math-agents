import Mathlib

/-!
Clark Kimberling's A285590 and A285591 are the one-based positions of the
two letters after replacing disjoint pairs 00 and 11 by single letters,
left to right, in the even limiting word of 0 ↦ 11, 1 ↦ 0110.

An even iterate is a prefix of every later even iterate. The greedy
compressor preserves prefixes (a trailing unmatched digit is emitted as
soon as it is read). Thus the first prefix in these approximants containing
n copies defines precisely the nth position in the limiting word.
Sources: https://oeis.org/A285590, https://oeis.org/A285591,
https://oeis.org/A285589, https://oeis.org/A285565.
-/

namespace OMA.S_oeis_a285590
open Filter

def tile : Bool → List Bool
  | false => [true,true]
  | true => [false,true,true,false]

def iter : ℕ → List Bool
  | 0 => [false]
  | n+1 => (iter n).flatMap tile

def compress : Option Bool → List Bool → List Bool
  | _, [] => []
  | pending, b::w => if pending = some b then compress none w
      else b :: compress (some b) w

def word (k : ℕ) := compress none (iter (2*k+2))

noncomputable def pos (b : Bool) (n : ℕ) := sInf {p : ℕ | ∃ k,
  p ≤ (word k).length ∧ ((word k).take p).count b = n}

def Statement : Prop :=
  Tendsto (fun n : ℕ ↦ (pos false n : ℝ)/n) atTop (nhds (1+Real.sqrt (5/4))) ∧
  Tendsto (fun n : ℕ ↦ (pos true n : ℝ)/n) atTop (nhds (1+Real.sqrt (4/5)))

theorem main : Statement := by sorry
end OMA.S_oeis_a285590
