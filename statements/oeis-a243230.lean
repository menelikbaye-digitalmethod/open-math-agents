import Mathlib

/-!
# Isoscent sequences with exactly 4 ascents
Colin Barker's conjectured generating function for https://oeis.org/A243230.
The first letter is zero. Each new letter is at most one plus the number of
equal adjacent pairs already present. A strict rise uses one remaining ascent.
-/
namespace OMA.S_oeis_a243230

/-- Count continuations by remaining length, last letter, prior level steps,
and the number of strict ascents still required. -/
def ways : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, j => if j = 0 then 1 else 0
  | d+1, i, t, j => ((List.range (t+2)).map fun k =>
      if i < k then (if j = 0 then 0 else ways d k t (j-1))
      else ways d k (if k = i then t+1 else t) j).sum

def a : ℕ → ℤ
  | 0 => 0
  | n+1 => (ways n 0 0 4 : ℕ)

/-- Coefficients of Barker's numerator and denominator, in increasing degree. -/
def numerator : List ℤ := [0, 0, 0, 0, 0, 0, 0, 2, 58, -3648, 72673, -842380, 6646402, -38326607, 167767231, -568689800, 1503499267, -3082877524, 4785455208, -5266898088, 3276181912, 633509453, -3771906622, 3792580950, -1396200816, -686750857, 1195721330, -1109678200, 1163509247, -851661184, 47666957, 460007148, -312042368, -2183667, 84057866, -24458487, -9560501, 5700026, 307683, -694453, 45182, 51672, -3534, -1395, -135]

def denominator : List ℤ := [1, -57, 1554, -26972, 334638, -3158840, 23574426, -142674888, 712559470, -2972339097, 10439704839, -31024216177, 78161515577, -166788018916, 300189765733, -451911230534, 560923363707, -560430642944, 432344418200, -238055944477, 79305547822, -14357218735, 17318991930, -25440682071, 11376401348, 6346674660, -8225187839, 308331385, 3386455125, -1195049593, -839438174, 564247881, 121833441, -155876129, -7960572, 30008835, -337211, -4162915, 60713, 382080, 12936, -18000, -2160]

theorem main : ∀ n : ℕ, ((List.range (n+1)).map fun k =>
    (denominator[k]?.getD 0) * a (n-k)).sum = numerator[n]?.getD 0 := by
  sorry

end OMA.S_oeis_a243230
