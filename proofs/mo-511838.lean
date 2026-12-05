import OMAStatements.S_mo_511838


namespace D8Knapsack
set_option maxHeartbeats 1000000 in
lemma cert (a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 : ℕ) (h : 13860*a2 + 9240*a3 + 6930*a4 + 5544*a5 + 4620*a6 + 3960*a7 + 3465*a8 + 3080*a9 + 2772*a10 + 2520*a11 + 2310*a12 < 27720) :
    13860*a2 + 9240*a3 + 6930*a4 + 5544*a5 + 4620*a6 + 3960*a7 + 3465*a8 + 3080*a9 + 2772*a10 + 2520*a11 + 2310*a12 ≤ 27713 := by
  by_contra hnot
  let S := 13860*a2 + 9240*a3 + 6930*a4 + 5544*a5 + 4620*a6 + 3960*a7 + 3465*a8 + 3080*a9 + 2772*a10 + 2520*a11 + 2310*a12
  let R := 180*a2 + 120*a3 + 90*a4 + 72*a5 + 60*a6 + 45*a8 + 40*a9 + 36*a10 + 30*a12
  let j := 27720-S
  have hlow : 27714 ≤ S := by dsimp [S]; omega
  have htop : S < 27720 := h
  have hj1 : 1 ≤ j := by dsimp [j]; omega
  have hj6 : j ≤ 6 := by dsimp [j]; omega
  have h7 : a7 ≤ 6 := by omega
  have h11 : a11 ≤ 10 := by omega
  have hform : 3960*a7 + 2520*a11 + 77*R = S := by dsimp [R,S]; ring
  have heq : 3960*a7 + 2520*a11 + 77*R+j = 27720 := by omega
  have hm7 : (5*a7+j)%7=0 := by
    have hh := congrArg (fun v : ℕ => v%7) heq
    simpa [Nat.add_mod,Nat.mul_mod] using hh
  have hm11 : (a11+j)%11=0 := by
    have hh := congrArg (fun v : ℕ => v%11) heq
    simpa [Nat.add_mod,Nat.mul_mod] using hh
  dsimp [R] at heq
  interval_cases j <;> try omega
  all_goals
    have h12 : a12 ≤ 1 := by omega
    interval_cases a12 <;> try omega
  all_goals
    have h10 : a10 ≤ 1 := by omega
    interval_cases a10 <;> omega
end D8Knapsack

namespace D8Knapsack
open OMA.S_mo_511838

def weight (c : ℕ → ℕ) : ℕ := 13860*(c 2) + 9240*(c 3) + 6930*(c 4) + 5544*(c 5) + 4620*(c 6) + 3960*(c 7) + 3465*(c 8) + 3080*(c 9) + 2772*(c 10) + 2520*(c 11) + 2310*(c 12)

lemma scale (c : ℕ → ℕ) : (weight c : ℚ) = 27720 * sumOf c 12 := by
  norm_num [weight, sumOf, Finset.sum_Icc_succ_top]
  ring

end D8Knapsack

open OMA.S_mo_511838 D8Knapsack

theorem OMA.solution : type_of% @OMA.S_mo_511838.main := by
  constructor
  · norm_num [sumOf, best, Finset.sum_Icc_succ_top]
  · intro c h
    have hwq : (weight c : ℚ) < 27720 := by rw [scale]; linarith
    have hwn : weight c < 27720 := by exact_mod_cast hwq
    have hc := D8Knapsack.cert (c 2) (c 3) (c 4) (c 5) (c 6) (c 7) (c 8) (c 9) (c 10) (c 11) (c 12) hwn
    have hcq : (weight c : ℚ) ≤ 27713 := by exact_mod_cast hc
    rw [scale] at hcq
    linarith


