import OMAReductions.R_oeis_a392508_R1
import Mathlib.Tactic.IntervalCases

namespace OMA.R_oeis_a392508_R1_H1_R1
open OMA.S_oeis_a392508

private theorem next_eq (p q : ℕ) (h : p < q) (hq : q.Prime)
    (none : ∀ r : ℕ, p < r → r < q → ¬ r.Prime) : nextPrime p = q := by
  unfold nextPrime
  refine (Nat.find_eq_iff _).2 ⟨⟨h,hq⟩,?_⟩
  intro r hr hpr
  exact none r hpr.1 hr hpr.2

private theorem next2 : nextPrime 2 = 3 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next3 : nextPrime 3 = 5 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next5 : nextPrime 5 = 7 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next7 : nextPrime 7 = 11 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next11 : nextPrime 11 = 13 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next13 : nextPrime 13 = 17 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next17 : nextPrime 17 = 19 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next19 : nextPrime 19 = 23 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next23 : nextPrime 23 = 29 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next29 : nextPrime 29 = 31 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next31 : nextPrime 31 = 37 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next37 : nextPrime 37 = 41 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next41 : nextPrime 41 = 43 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next43 : nextPrime 43 = 47 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next47 : nextPrime 47 = 53 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next53 : nextPrime 53 = 59 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next59 : nextPrime 59 = 61 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next61 : nextPrime 61 = 67 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next67 : nextPrime 67 = 71 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next71 : nextPrime 71 = 73 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next73 : nextPrime 73 = 79 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next79 : nextPrime 79 = 83 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next83 : nextPrime 83 = 89 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next89 : nextPrime 89 = 97 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next97 : nextPrime 97 = 101 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next101 : nextPrime 101 = 103 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next103 : nextPrime 103 = 107 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next107 : nextPrime 107 = 109 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next109 : nextPrime 109 = 113 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next113 : nextPrime 113 = 127 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next127 : nextPrime 127 = 131 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next131 : nextPrime 131 = 137 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next137 : nextPrime 137 = 139 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next139 : nextPrime 139 = 149 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next149 : nextPrime 149 = 151 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next151 : nextPrime 151 = 157 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next157 : nextPrime 157 = 163 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next163 : nextPrime 163 = 167 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next167 : nextPrime 167 = 173 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next173 : nextPrime 173 = 179 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next179 : nextPrime 179 = 181 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next181 : nextPrime 181 = 191 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next191 : nextPrime 191 = 193 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next193 : nextPrime 193 = 197 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next197 : nextPrime 197 = 199 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next199 : nextPrime 199 = 211 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next241 : nextPrime 241 = 251 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next271 : nextPrime 271 = 277 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next313 : nextPrime 313 = 317 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next331 : nextPrime 331 = 337 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next353 : nextPrime 353 = 359 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next449 : nextPrime 449 = 457 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next593 : nextPrime 593 = 599 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem next733 : nextPrime 733 = 739 := by
  apply next_eq _ _ (by norm_num) (by norm_num)
  intro r hlo hhi
  interval_cases r
  all_goals norm_num

private theorem edge2 : f 2 = 7 := by
  unfold f
  rw [next2]
  decide +kernel

private theorem edge3 : f 3 = 11 := by
  unfold f
  rw [next3]
  decide +kernel

private theorem edge7 : f 7 = 5 := by
  unfold f
  rw [next7]
  decide +kernel

private theorem edge11 : f 11 = 7 := by
  unfold f
  rw [next11]
  decide +kernel

private theorem edge13 : f 13 = 43 := by
  unfold f
  rw [next13]
  decide +kernel

private theorem edge17 : f 17 = 53 := by
  unfold f
  rw [next17]
  decide +kernel

private theorem edge19 : f 19 = 61 := by
  unfold f
  rw [next19]
  decide +kernel

private theorem edge23 : f 23 = 5 := by
  unfold f
  rw [next23]
  decide +kernel

private theorem edge29 : f 29 = 89 := by
  unfold f
  rw [next29]
  decide +kernel

private theorem edge37 : f 37 = 23 := by
  unfold f
  rw [next37]
  decide +kernel

private theorem edge41 : f 41 = 5 := by
  unfold f
  rw [next41]
  decide +kernel

private theorem edge43 : f 43 = 19 := by
  unfold f
  rw [next43]
  decide +kernel

private theorem edge53 : f 53 = 11 := by
  unfold f
  rw [next53]
  decide +kernel

private theorem edge59 : f 59 = 179 := by
  unfold f
  rw [next59]
  decide +kernel

private theorem edge61 : f 61 = 7 := by
  unfold f
  rw [next61]
  decide +kernel

private theorem edge71 : f 71 = 43 := by
  unfold f
  rw [next71]
  decide +kernel

private theorem edge79 : f 79 = 241 := by
  unfold f
  rw [next79]
  decide +kernel

private theorem edge89 : f 89 = 11 := by
  unfold f
  rw [next89]
  decide +kernel

private theorem edge103 : f 103 = 313 := by
  unfold f
  rw [next103]
  decide +kernel

private theorem edge109 : f 109 = 331 := by
  unfold f
  rw [next109]
  decide +kernel

private theorem edge113 : f 113 = 353 := by
  unfold f
  rw [next113]
  decide +kernel

private theorem edge149 : f 149 = 449 := by
  unfold f
  rw [next149]
  decide +kernel

private theorem edge179 : f 179 = 11 := by
  unfold f
  rw [next179]
  decide +kernel

private theorem edge197 : f 197 = 593 := by
  unfold f
  rw [next197]
  decide +kernel

private theorem edge241 : f 241 = 733 := by
  unfold f
  rw [next241]
  decide +kernel

private theorem edge271 : f 271 = 13 := by
  unfold f
  rw [next271]
  decide +kernel

private theorem edge313 : f 313 = 41 := by
  unfold f
  rw [next313]
  decide +kernel

private theorem edge331 : f 331 = 37 := by
  unfold f
  rw [next331]
  decide +kernel

private theorem edge353 : f 353 = 71 := by
  unfold f
  rw [next353]
  decide +kernel

private theorem edge449 : f 449 = 271 := by
  unfold f
  rw [next449]
  decide +kernel

private theorem edge593 : f 593 = 17 := by
  unfold f
  rw [next593]
  decide +kernel

private theorem edge733 : f 733 = 7 := by
  unfold f
  rw [next733]
  decide +kernel

private theorem reaches2 : ∃ k : ℕ, f^[k] 2 = 5 := by
  refine ⟨2,?_⟩
  rw [Function.iterate_succ_apply, edge2]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches3 : ∃ k : ℕ, f^[k] 3 = 5 := by
  refine ⟨3,?_⟩
  rw [Function.iterate_succ_apply, edge3]
  rw [Function.iterate_succ_apply, edge11]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches5 : ∃ k : ℕ, f^[k] 5 = 5 := by
  refine ⟨0,?_⟩
  rfl

private theorem reaches13 : ∃ k : ℕ, f^[k] 13 = 5 := by
  refine ⟨5,?_⟩
  rw [Function.iterate_succ_apply, edge13]
  rw [Function.iterate_succ_apply, edge43]
  rw [Function.iterate_succ_apply, edge19]
  rw [Function.iterate_succ_apply, edge61]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches17 : ∃ k : ℕ, f^[k] 17 = 5 := by
  refine ⟨4,?_⟩
  rw [Function.iterate_succ_apply, edge17]
  rw [Function.iterate_succ_apply, edge53]
  rw [Function.iterate_succ_apply, edge11]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches19 : ∃ k : ℕ, f^[k] 19 = 5 := by
  refine ⟨3,?_⟩
  rw [Function.iterate_succ_apply, edge19]
  rw [Function.iterate_succ_apply, edge61]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches29 : ∃ k : ℕ, f^[k] 29 = 5 := by
  refine ⟨4,?_⟩
  rw [Function.iterate_succ_apply, edge29]
  rw [Function.iterate_succ_apply, edge89]
  rw [Function.iterate_succ_apply, edge11]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches59 : ∃ k : ℕ, f^[k] 59 = 5 := by
  refine ⟨4,?_⟩
  rw [Function.iterate_succ_apply, edge59]
  rw [Function.iterate_succ_apply, edge179]
  rw [Function.iterate_succ_apply, edge11]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches79 : ∃ k : ℕ, f^[k] 79 = 5 := by
  refine ⟨4,?_⟩
  rw [Function.iterate_succ_apply, edge79]
  rw [Function.iterate_succ_apply, edge241]
  rw [Function.iterate_succ_apply, edge733]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches103 : ∃ k : ℕ, f^[k] 103 = 5 := by
  refine ⟨3,?_⟩
  rw [Function.iterate_succ_apply, edge103]
  rw [Function.iterate_succ_apply, edge313]
  rw [Function.iterate_succ_apply, edge41]
  rfl

private theorem reaches109 : ∃ k : ℕ, f^[k] 109 = 5 := by
  refine ⟨4,?_⟩
  rw [Function.iterate_succ_apply, edge109]
  rw [Function.iterate_succ_apply, edge331]
  rw [Function.iterate_succ_apply, edge37]
  rw [Function.iterate_succ_apply, edge23]
  rfl

private theorem reaches113 : ∃ k : ℕ, f^[k] 113 = 5 := by
  refine ⟨7,?_⟩
  rw [Function.iterate_succ_apply, edge113]
  rw [Function.iterate_succ_apply, edge353]
  rw [Function.iterate_succ_apply, edge71]
  rw [Function.iterate_succ_apply, edge43]
  rw [Function.iterate_succ_apply, edge19]
  rw [Function.iterate_succ_apply, edge61]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches149 : ∃ k : ℕ, f^[k] 149 = 5 := by
  refine ⟨8,?_⟩
  rw [Function.iterate_succ_apply, edge149]
  rw [Function.iterate_succ_apply, edge449]
  rw [Function.iterate_succ_apply, edge271]
  rw [Function.iterate_succ_apply, edge13]
  rw [Function.iterate_succ_apply, edge43]
  rw [Function.iterate_succ_apply, edge19]
  rw [Function.iterate_succ_apply, edge61]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem reaches197 : ∃ k : ℕ, f^[k] 197 = 5 := by
  refine ⟨6,?_⟩
  rw [Function.iterate_succ_apply, edge197]
  rw [Function.iterate_succ_apply, edge593]
  rw [Function.iterate_succ_apply, edge17]
  rw [Function.iterate_succ_apply, edge53]
  rw [Function.iterate_succ_apply, edge11]
  rw [Function.iterate_succ_apply, edge7]
  rfl

private theorem checked (p : ℕ) (hp : p.Prime) (hle : p ≤ 200)
    (hs : (2*p+nextPrime p).Prime) : ∃ k : ℕ, f^[k] p = 5 := by
  have h2 := hp.two_le
  interval_cases p
  · exact reaches2
  · exact reaches3
  · norm_num at hp
  · exact reaches5
  · norm_num at hp
  · rw [next7] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next11] at hs
    norm_num at hs
  · norm_num at hp
  · exact reaches13
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact reaches17
  · norm_num at hp
  · exact reaches19
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next23] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact reaches29
  · norm_num at hp
  · rw [next31] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next37] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next41] at hs
    norm_num at hs
  · norm_num at hp
  · rw [next43] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next47] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next53] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact reaches59
  · norm_num at hp
  · rw [next61] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next67] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next71] at hs
    norm_num at hs
  · norm_num at hp
  · rw [next73] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact reaches79
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next83] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next89] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next97] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next101] at hs
    norm_num at hs
  · norm_num at hp
  · exact reaches103
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next107] at hs
    norm_num at hs
  · norm_num at hp
  · exact reaches109
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact reaches113
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next127] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next131] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next137] at hs
    norm_num at hs
  · norm_num at hp
  · rw [next139] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact reaches149
  · norm_num at hp
  · rw [next151] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next157] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next163] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next167] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next173] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next179] at hs
    norm_num at hs
  · norm_num at hp
  · rw [next181] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · rw [next191] at hs
    norm_num at hs
  · norm_num at hp
  · rw [next193] at hs
    norm_num at hs
  · norm_num at hp
  · norm_num at hp
  · norm_num at hp
  · exact reaches197
  · norm_num at hp
  · rw [next199] at hs
    norm_num at hs
  · norm_num at hp

/-- From larger prime-to-prime starts with residue one, the first iterate reaches five. -/
def H1 : Prop := ∀ p : ℕ, 200 < p → p.Prime → p % 3 = 1 →
    (2*p+nextPrime p).Prime → ∃ k : ℕ, f^[k] (2*p+nextPrime p) = 5

/-- The second residue class of larger prime-to-prime starts. -/
def H2 : Prop := ∀ p : ℕ, 200 < p → p.Prime → p % 3 = 2 →
    (2*p+nextPrime p).Prime → ∃ k : ℕ, f^[k] (2*p+nextPrime p) = 5

theorem main : H1 → H2 → OMA.R_oeis_a392508_R1.H1 := by
  intro h1 h2 p hp hs
  by_cases small : p ≤ 200
  · exact checked p hp small hs
  have hnot : p % 3 ≠ 0 := by
    intro hzero
    rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero hzero) with he | he <;> omega
  have hreach : ∃ k : ℕ, f^[k] (2*p+nextPrime p) = 5 := by
    by_cases h : p % 3 = 1
    · exact h1 p (by omega) hp h hs
    · exact h2 p (by omega) hp (by omega) hs
  have hf : f p = 2*p+nextPrime p := by simp [f,gpf,hs.primeFactors]
  obtain ⟨k,hk⟩ := hreach
  exact ⟨k+1,by rw [Function.iterate_succ_apply,hf,hk]⟩

end OMA.R_oeis_a392508_R1_H1_R1

