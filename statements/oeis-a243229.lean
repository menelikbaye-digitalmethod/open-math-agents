import Mathlib

/-!
# Isoscent sequences with exactly 3 ascents
Colin Barker's conjectured generating function for https://oeis.org/A243229.
The first letter is zero. Each new letter is at most one plus the number of
equal adjacent pairs already present. A strict rise uses one remaining ascent.
-/
namespace OMA.S_oeis_a243229

/-- Count continuations by remaining length, last letter, prior level steps,
and the number of strict ascents still required. -/
def ways : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, j => if j = 0 then 1 else 0
  | d+1, i, t, j => ((List.range (t+2)).map fun k =>
      if i < k then (if j = 0 then 0 else ways d k t (j-1))
      else ways d k (if k = i then t+1 else t) j).sum

def a : ℕ → ℤ
  | 0 => 0
  | n+1 => (ways n 0 0 3 : ℕ)

/-- Coefficients of Barker's numerator and denominator, in increasing degree. -/
def numerator : List ℤ := [0, 0, 0, 0, 0, 0, 17, -213, 1118, -3135, 4851, -3492, -262, 1707, 82, -1050, 189, 297, -122, 11, 3]

def denominator : List ℤ := [1, -26, 309, -2222, 10779, -37197, 93680, -173362, 232960, -218316, 127777, -29017, -14249, 8163, 3770, -3577, 137, 466, -52, -24]

theorem main : ∀ n : ℕ, ((List.range (n+1)).map fun k =>
    (denominator[k]?.getD 0) * a (n-k)).sum = numerator[n]?.getD 0 := by
  sorry

end OMA.S_oeis_a243229
