import OMAReductions.R_OeisA233544_conjecture_1_R1
import Mathlib.Tactic.IntervalCases

/-!
For every n from 2 through 256, certify an explicit k whose summand in the
count is one. The two hypotheses cover the remaining even and odd inputs.
-/

namespace OMA.R_OeisA233544_conjecture_1_R1_H1_R1

open OeisA233544 ArithmeticFunction
open scoped ArithmeticFunction.sigma

private theorem certify {n k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (hlim : 2*k^2 ≤ n)
    (hp : ((∑ d ∈ (k^2).divisors, d) + (n-k^2).totient).Prime) : 0 < a n := by
  have hp' : (σ 1 (k^2) + (n-k^2).totient).Prime := by
    simpa only [sigma_apply, pow_one] using hp
  unfold a
  apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
  exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk,hkn⟩,hlim⟩, by simp [hp']⟩

set_option maxRecDepth 4000 in
private theorem block2 (n : ℕ) (hl : 2 ≤ n) (hu : n < 17) : 0 < a n := by
  interval_cases n
  · exact certify (n := 2) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 3) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 4) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 5) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 6) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 7) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 8) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 9) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 10) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 11) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 12) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 13) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 14) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 15) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 16) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block17 (n : ℕ) (hl : 17 ≤ n) (hu : n < 32) : 0 < a n := by
  interval_cases n
  · exact certify (n := 17) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 18) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 19) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 20) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 21) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 22) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 23) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 24) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 25) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 26) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 27) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 28) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 29) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 30) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 31) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block32 (n : ℕ) (hl : 32 ≤ n) (hu : n < 47) : 0 < a n := by
  interval_cases n
  · exact certify (n := 32) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 33) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 34) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 35) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 36) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 37) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 38) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 39) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 40) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 41) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 42) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 43) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 44) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 45) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 46) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block47 (n : ℕ) (hl : 47 ≤ n) (hu : n < 62) : 0 < a n := by
  interval_cases n
  · exact certify (n := 47) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 48) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 49) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 50) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 51) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 52) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 53) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 54) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 55) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 56) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 57) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 58) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 59) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 60) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 61) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block62 (n : ℕ) (hl : 62 ≤ n) (hu : n < 77) : 0 < a n := by
  interval_cases n
  · exact certify (n := 62) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 63) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 64) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 65) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 66) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 67) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 68) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 69) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 70) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 71) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 72) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 73) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 74) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 75) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 76) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block77 (n : ℕ) (hl : 77 ≤ n) (hu : n < 92) : 0 < a n := by
  interval_cases n
  · exact certify (n := 77) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 78) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 79) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 80) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 81) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 82) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 83) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 84) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 85) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 86) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 87) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 88) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 89) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 90) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 91) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block92 (n : ℕ) (hl : 92 ≤ n) (hu : n < 107) : 0 < a n := by
  interval_cases n
  · exact certify (n := 92) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 93) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 94) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 95) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 96) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 97) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 98) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 99) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 100) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 101) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 102) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 103) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 104) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 105) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 106) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block107 (n : ℕ) (hl : 107 ≤ n) (hu : n < 122) : 0 < a n := by
  interval_cases n
  · exact certify (n := 107) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 108) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 109) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 110) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 111) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 112) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 113) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 114) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 115) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 116) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 117) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 118) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 119) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 120) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 121) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block122 (n : ℕ) (hl : 122 ≤ n) (hu : n < 137) : 0 < a n := by
  interval_cases n
  · exact certify (n := 122) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 123) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 124) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 125) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 126) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 127) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 128) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 129) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 130) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 131) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 132) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 133) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 134) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 135) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 136) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block137 (n : ℕ) (hl : 137 ≤ n) (hu : n < 152) : 0 < a n := by
  interval_cases n
  · exact certify (n := 137) (k := 5) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 138) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 139) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 140) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 141) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 142) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 143) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 144) (k := 5) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 145) (k := 6) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 146) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 147) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 148) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 149) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 150) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 151) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block152 (n : ℕ) (hl : 152 ≤ n) (hu : n < 167) : 0 < a n := by
  interval_cases n
  · exact certify (n := 152) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 153) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 154) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 155) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 156) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 157) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 158) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 159) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 160) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 161) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 162) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 163) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 164) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 165) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 166) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block167 (n : ℕ) (hl : 167 ≤ n) (hu : n < 182) : 0 < a n := by
  interval_cases n
  · exact certify (n := 167) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 168) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 169) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 170) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 171) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 172) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 173) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 174) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 175) (k := 5) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 176) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 177) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 178) (k := 5) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 179) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 180) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 181) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block182 (n : ℕ) (hl : 182 ≤ n) (hu : n < 197) : 0 < a n := by
  interval_cases n
  · exact certify (n := 182) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 183) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 184) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 185) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 186) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 187) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 188) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 189) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 190) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 191) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 192) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 193) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 194) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 195) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 196) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block197 (n : ℕ) (hl : 197 ≤ n) (hu : n < 212) : 0 < a n := by
  interval_cases n
  · exact certify (n := 197) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 198) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 199) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 200) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 201) (k := 8) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 202) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 203) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 204) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 205) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 206) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 207) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 208) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 209) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 210) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 211) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block212 (n : ℕ) (hl : 212 ≤ n) (hu : n < 227) : 0 < a n := by
  interval_cases n
  · exact certify (n := 212) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 213) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 214) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 215) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 216) (k := 6) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 217) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 218) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 219) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 220) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 221) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 222) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 223) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 224) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 225) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 226) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block227 (n : ℕ) (hl : 227 ≤ n) (hu : n < 242) : 0 < a n := by
  interval_cases n
  · exact certify (n := 227) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 228) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 229) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 230) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 231) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 232) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 233) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 234) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 235) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 236) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 237) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 238) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 239) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 240) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 241) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block242 (n : ℕ) (hl : 242 ≤ n) (hu : n < 257) : 0 < a n := by
  interval_cases n
  · exact certify (n := 242) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 243) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 244) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 245) (k := 6) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 246) (k := 5) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 247) (k := 3) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 248) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 249) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 250) (k := 4) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 251) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 252) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 253) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 254) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 255) (k := 1) (by decide) (by decide) (by decide) (by decide +kernel)
  · exact certify (n := 256) (k := 2) (by decide) (by decide) (by decide) (by decide +kernel)

private theorem smallCases (n : ℕ) (hl : 2 ≤ n) (hu : n ≤ 256) : 0 < a n := by
  by_cases h17 : n < 17
  · exact block2 n (by omega) h17
  by_cases h32 : n < 32
  · exact block17 n (by omega) h32
  by_cases h47 : n < 47
  · exact block32 n (by omega) h47
  by_cases h62 : n < 62
  · exact block47 n (by omega) h62
  by_cases h77 : n < 77
  · exact block62 n (by omega) h77
  by_cases h92 : n < 92
  · exact block77 n (by omega) h92
  by_cases h107 : n < 107
  · exact block92 n (by omega) h107
  by_cases h122 : n < 122
  · exact block107 n (by omega) h122
  by_cases h137 : n < 137
  · exact block122 n (by omega) h137
  by_cases h152 : n < 152
  · exact block137 n (by omega) h152
  by_cases h167 : n < 167
  · exact block152 n (by omega) h167
  by_cases h182 : n < 182
  · exact block167 n (by omega) h182
  by_cases h197 : n < 197
  · exact block182 n (by omega) h197
  by_cases h212 : n < 212
  · exact block197 n (by omega) h212
  by_cases h227 : n < 227
  · exact block212 n (by omega) h227
  by_cases h242 : n < 242
  · exact block227 n (by omega) h242
  exact block242 n (by omega) (by omega)

def H1 : Prop := ∀ n : ℕ, 256 < n → n ≤ 10^8 → n % 2 = 0 → 0 < a n

def H2 : Prop := ∀ n : ℕ, 256 < n → n ≤ 10^8 → n % 2 = 1 → 0 < a n

theorem main : H1 → H2 → OMA.R_OeisA233544_conjecture_1_R1.H1 := by
  intro h1 h2 n hn hu
  by_cases hs : n ≤ 256
  · exact smallCases n (by omega) hs
  · rcases Nat.mod_two_eq_zero_or_one n with h | h
    · exact h1 n (by omega) hu h
    · exact h2 n (by omega) hu h

end OMA.R_OeisA233544_conjecture_1_R1_H1_R1
