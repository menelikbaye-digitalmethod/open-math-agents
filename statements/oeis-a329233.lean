import Mathlib

/-!
# OEIS A329233: grasshopper procedure, conjecture a(3^n) = A087503(n-1) + 1

Source: https://oeis.org/A329233
Credit: @max-otc

Claim: for every n > 0, a(3^n) = A087503(n-1) + 1.
Conventions: positions are ZMod n. The grasshopper starts at 0, which counts as visited once. At step k ≥ 1 it compares the visit counts of pos+k (clockwise) and pos-k (counterclockwise). It hops counterclockwise only if that count is strictly smaller, and otherwise clockwise. Then the visit count of the new position increases by 1. a(n) is the first such k with a counterclockwise hop, or 0 if none (sInf of the empty set). Offset is 1. A087503 has offset 0.
Not stated here: the random first hop is replaced by a start at 0, which is equivalent by rotational symmetry.
-/

namespace OMA.S_oeis_a329233

/-- State (position, visit counts) after k hops, starting at 0 with 0 visited once. -/
def st (n : ℕ) : ℕ → ZMod n × (ZMod n → ℕ)
  | 0 => (0, fun x => if x = 0 then 1 else 0)
  | k + 1 =>
    let s := st n k
    let cw := s.1 + ((k + 1 : ℕ) : ZMod n)
    let ccw := s.1 - ((k + 1 : ℕ) : ZMod n)
    let q := if s.2 ccw < s.2 cw then ccw else cw
    (q, Function.update s.2 q (s.2 q + 1))

/-- A329233: first step t ≥ 1 that is counterclockwise, or 0 if none occurs. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf {t : ℕ | 1 ≤ t ∧
    (st n (t - 1)).2 ((st n (t - 1)).1 - (t : ZMod n)) <
    (st n (t - 1)).2 ((st n (t - 1)).1 + (t : ZMod n))}

/-- A087503: b(0)=1, b(1)=3, b(n+2) = 3*(b(n)+1). -/
def b : ℕ → ℕ
  | 0 => 1
  | 1 => 3
  | n + 2 => 3 * (b n + 1)

theorem main : ∀ n : ℕ, 0 < n → a (3 ^ n) = b (n - 1) + 1 := by
  sorry

end OMA.S_oeis_a329233
