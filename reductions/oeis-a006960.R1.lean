import OMAStatements.S_oeis_a006960
import Mathlib.Tactic.IntervalCases

/-!
Certify a palindrome witness for every positive starting value below 196.
Check the first 80 iterates from 196 and leave the two parity classes after
that point as independent hypotheses.
-/

namespace OMA.R_oeis_a006960_R1

open OMA.S_oeis_a006960

private theorem verify (n k : ℕ)
    (h : (Nat.digits 10 (revAdd^[k] n)).reverse = Nat.digits 10 (revAdd^[k] n)) :
    ∃ j : ℕ, IsPalindrome (revAdd^[j] n) := ⟨k,h⟩

set_option maxRecDepth 4000 in
private theorem block1 (n : ℕ) (h1 : 1 ≤ n) (h2 : n < 16) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 1 0 (by decide +kernel)
  · exact verify 2 0 (by decide +kernel)
  · exact verify 3 0 (by decide +kernel)
  · exact verify 4 0 (by decide +kernel)
  · exact verify 5 0 (by decide +kernel)
  · exact verify 6 0 (by decide +kernel)
  · exact verify 7 0 (by decide +kernel)
  · exact verify 8 0 (by decide +kernel)
  · exact verify 9 0 (by decide +kernel)
  · exact verify 10 1 (by decide +kernel)
  · exact verify 11 0 (by decide +kernel)
  · exact verify 12 1 (by decide +kernel)
  · exact verify 13 1 (by decide +kernel)
  · exact verify 14 1 (by decide +kernel)
  · exact verify 15 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block16 (n : ℕ) (h1 : 16 ≤ n) (h2 : n < 31) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 16 1 (by decide +kernel)
  · exact verify 17 1 (by decide +kernel)
  · exact verify 18 1 (by decide +kernel)
  · exact verify 19 2 (by decide +kernel)
  · exact verify 20 1 (by decide +kernel)
  · exact verify 21 1 (by decide +kernel)
  · exact verify 22 0 (by decide +kernel)
  · exact verify 23 1 (by decide +kernel)
  · exact verify 24 1 (by decide +kernel)
  · exact verify 25 1 (by decide +kernel)
  · exact verify 26 1 (by decide +kernel)
  · exact verify 27 1 (by decide +kernel)
  · exact verify 28 2 (by decide +kernel)
  · exact verify 29 1 (by decide +kernel)
  · exact verify 30 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block31 (n : ℕ) (h1 : 31 ≤ n) (h2 : n < 46) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 31 1 (by decide +kernel)
  · exact verify 32 1 (by decide +kernel)
  · exact verify 33 0 (by decide +kernel)
  · exact verify 34 1 (by decide +kernel)
  · exact verify 35 1 (by decide +kernel)
  · exact verify 36 1 (by decide +kernel)
  · exact verify 37 2 (by decide +kernel)
  · exact verify 38 1 (by decide +kernel)
  · exact verify 39 2 (by decide +kernel)
  · exact verify 40 1 (by decide +kernel)
  · exact verify 41 1 (by decide +kernel)
  · exact verify 42 1 (by decide +kernel)
  · exact verify 43 1 (by decide +kernel)
  · exact verify 44 0 (by decide +kernel)
  · exact verify 45 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block46 (n : ℕ) (h1 : 46 ≤ n) (h2 : n < 61) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 46 2 (by decide +kernel)
  · exact verify 47 1 (by decide +kernel)
  · exact verify 48 2 (by decide +kernel)
  · exact verify 49 2 (by decide +kernel)
  · exact verify 50 1 (by decide +kernel)
  · exact verify 51 1 (by decide +kernel)
  · exact verify 52 1 (by decide +kernel)
  · exact verify 53 1 (by decide +kernel)
  · exact verify 54 1 (by decide +kernel)
  · exact verify 55 0 (by decide +kernel)
  · exact verify 56 1 (by decide +kernel)
  · exact verify 57 2 (by decide +kernel)
  · exact verify 58 2 (by decide +kernel)
  · exact verify 59 3 (by decide +kernel)
  · exact verify 60 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block61 (n : ℕ) (h1 : 61 ≤ n) (h2 : n < 76) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 61 1 (by decide +kernel)
  · exact verify 62 1 (by decide +kernel)
  · exact verify 63 1 (by decide +kernel)
  · exact verify 64 2 (by decide +kernel)
  · exact verify 65 1 (by decide +kernel)
  · exact verify 66 0 (by decide +kernel)
  · exact verify 67 2 (by decide +kernel)
  · exact verify 68 3 (by decide +kernel)
  · exact verify 69 4 (by decide +kernel)
  · exact verify 70 1 (by decide +kernel)
  · exact verify 71 1 (by decide +kernel)
  · exact verify 72 1 (by decide +kernel)
  · exact verify 73 2 (by decide +kernel)
  · exact verify 74 1 (by decide +kernel)
  · exact verify 75 2 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block76 (n : ℕ) (h1 : 76 ≤ n) (h2 : n < 91) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 76 2 (by decide +kernel)
  · exact verify 77 0 (by decide +kernel)
  · exact verify 78 4 (by decide +kernel)
  · exact verify 79 6 (by decide +kernel)
  · exact verify 80 1 (by decide +kernel)
  · exact verify 81 1 (by decide +kernel)
  · exact verify 82 2 (by decide +kernel)
  · exact verify 83 1 (by decide +kernel)
  · exact verify 84 2 (by decide +kernel)
  · exact verify 85 2 (by decide +kernel)
  · exact verify 86 3 (by decide +kernel)
  · exact verify 87 4 (by decide +kernel)
  · exact verify 88 0 (by decide +kernel)
  · exact verify 89 24 (by decide +kernel)
  · exact verify 90 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block91 (n : ℕ) (h1 : 91 ≤ n) (h2 : n < 106) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 91 2 (by decide +kernel)
  · exact verify 92 1 (by decide +kernel)
  · exact verify 93 2 (by decide +kernel)
  · exact verify 94 2 (by decide +kernel)
  · exact verify 95 3 (by decide +kernel)
  · exact verify 96 4 (by decide +kernel)
  · exact verify 97 6 (by decide +kernel)
  · exact verify 98 24 (by decide +kernel)
  · exact verify 99 0 (by decide +kernel)
  · exact verify 100 1 (by decide +kernel)
  · exact verify 101 0 (by decide +kernel)
  · exact verify 102 1 (by decide +kernel)
  · exact verify 103 1 (by decide +kernel)
  · exact verify 104 1 (by decide +kernel)
  · exact verify 105 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block106 (n : ℕ) (h1 : 106 ≤ n) (h2 : n < 121) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 106 1 (by decide +kernel)
  · exact verify 107 1 (by decide +kernel)
  · exact verify 108 1 (by decide +kernel)
  · exact verify 109 2 (by decide +kernel)
  · exact verify 110 1 (by decide +kernel)
  · exact verify 111 0 (by decide +kernel)
  · exact verify 112 1 (by decide +kernel)
  · exact verify 113 1 (by decide +kernel)
  · exact verify 114 1 (by decide +kernel)
  · exact verify 115 1 (by decide +kernel)
  · exact verify 116 1 (by decide +kernel)
  · exact verify 117 1 (by decide +kernel)
  · exact verify 118 1 (by decide +kernel)
  · exact verify 119 2 (by decide +kernel)
  · exact verify 120 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block121 (n : ℕ) (h1 : 121 ≤ n) (h2 : n < 136) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 121 0 (by decide +kernel)
  · exact verify 122 1 (by decide +kernel)
  · exact verify 123 1 (by decide +kernel)
  · exact verify 124 1 (by decide +kernel)
  · exact verify 125 1 (by decide +kernel)
  · exact verify 126 1 (by decide +kernel)
  · exact verify 127 1 (by decide +kernel)
  · exact verify 128 1 (by decide +kernel)
  · exact verify 129 2 (by decide +kernel)
  · exact verify 130 1 (by decide +kernel)
  · exact verify 131 0 (by decide +kernel)
  · exact verify 132 1 (by decide +kernel)
  · exact verify 133 1 (by decide +kernel)
  · exact verify 134 1 (by decide +kernel)
  · exact verify 135 1 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block136 (n : ℕ) (h1 : 136 ≤ n) (h2 : n < 151) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 136 1 (by decide +kernel)
  · exact verify 137 1 (by decide +kernel)
  · exact verify 138 1 (by decide +kernel)
  · exact verify 139 2 (by decide +kernel)
  · exact verify 140 1 (by decide +kernel)
  · exact verify 141 0 (by decide +kernel)
  · exact verify 142 1 (by decide +kernel)
  · exact verify 143 1 (by decide +kernel)
  · exact verify 144 1 (by decide +kernel)
  · exact verify 145 1 (by decide +kernel)
  · exact verify 146 1 (by decide +kernel)
  · exact verify 147 1 (by decide +kernel)
  · exact verify 148 1 (by decide +kernel)
  · exact verify 149 2 (by decide +kernel)
  · exact verify 150 2 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block151 (n : ℕ) (h1 : 151 ≤ n) (h2 : n < 166) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 151 0 (by decide +kernel)
  · exact verify 152 2 (by decide +kernel)
  · exact verify 153 2 (by decide +kernel)
  · exact verify 154 2 (by decide +kernel)
  · exact verify 155 3 (by decide +kernel)
  · exact verify 156 3 (by decide +kernel)
  · exact verify 157 3 (by decide +kernel)
  · exact verify 158 3 (by decide +kernel)
  · exact verify 159 2 (by decide +kernel)
  · exact verify 160 2 (by decide +kernel)
  · exact verify 161 0 (by decide +kernel)
  · exact verify 162 2 (by decide +kernel)
  · exact verify 163 2 (by decide +kernel)
  · exact verify 164 3 (by decide +kernel)
  · exact verify 165 3 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block166 (n : ℕ) (h1 : 166 ≤ n) (h2 : n < 181) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 166 5 (by decide +kernel)
  · exact verify 167 11 (by decide +kernel)
  · exact verify 168 3 (by decide +kernel)
  · exact verify 169 2 (by decide +kernel)
  · exact verify 170 2 (by decide +kernel)
  · exact verify 171 0 (by decide +kernel)
  · exact verify 172 2 (by decide +kernel)
  · exact verify 173 2 (by decide +kernel)
  · exact verify 174 4 (by decide +kernel)
  · exact verify 175 4 (by decide +kernel)
  · exact verify 176 5 (by decide +kernel)
  · exact verify 177 15 (by decide +kernel)
  · exact verify 178 3 (by decide +kernel)
  · exact verify 179 2 (by decide +kernel)
  · exact verify 180 3 (by decide +kernel)

set_option maxRecDepth 4000 in
private theorem block181 (n : ℕ) (h1 : 181 ≤ n) (h2 : n < 196) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  interval_cases n
  · exact verify 181 0 (by decide +kernel)
  · exact verify 182 6 (by decide +kernel)
  · exact verify 183 4 (by decide +kernel)
  · exact verify 184 3 (by decide +kernel)
  · exact verify 185 3 (by decide +kernel)
  · exact verify 186 3 (by decide +kernel)
  · exact verify 187 23 (by decide +kernel)
  · exact verify 188 7 (by decide +kernel)
  · exact verify 189 2 (by decide +kernel)
  · exact verify 190 7 (by decide +kernel)
  · exact verify 191 0 (by decide +kernel)
  · exact verify 192 4 (by decide +kernel)
  · exact verify 193 8 (by decide +kernel)
  · exact verify 194 3 (by decide +kernel)
  · exact verify 195 4 (by decide +kernel)

private theorem smallStart (n : ℕ) (hn : 0 < n) (hu : n < 196) :
    ∃ k : ℕ, IsPalindrome (revAdd^[k] n) := by
  by_cases h16 : n < 16
  · exact block1 n (by omega) h16
  by_cases h31 : n < 31
  · exact block16 n (by omega) h31
  by_cases h46 : n < 46
  · exact block31 n (by omega) h46
  by_cases h61 : n < 61
  · exact block46 n (by omega) h61
  by_cases h76 : n < 76
  · exact block61 n (by omega) h76
  by_cases h91 : n < 91
  · exact block76 n (by omega) h91
  by_cases h106 : n < 106
  · exact block91 n (by omega) h106
  by_cases h121 : n < 121
  · exact block106 n (by omega) h121
  by_cases h136 : n < 136
  · exact block121 n (by omega) h136
  by_cases h151 : n < 151
  · exact block136 n (by omega) h151
  by_cases h166 : n < 166
  · exact block151 n (by omega) h166
  by_cases h181 : n < 181
  · exact block166 n (by omega) h181
  exact block181 n (by omega) hu

set_option maxRecDepth 6000 in
private theorem early0 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[0+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

set_option maxRecDepth 6000 in
private theorem early10 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[10+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

set_option maxRecDepth 6000 in
private theorem early20 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[20+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

set_option maxRecDepth 6000 in
private theorem early30 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[30+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

set_option maxRecDepth 6000 in
private theorem early40 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[40+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

set_option maxRecDepth 6000 in
private theorem early50 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[50+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

set_option maxRecDepth 6000 in
private theorem early60 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[60+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

set_option maxRecDepth 6000 in
private theorem early70 (j : Fin 10) :
    ¬ IsPalindrome (revAdd^[70+j.val] 196) := by
  unfold IsPalindrome
  revert j
  decide +kernel

private theorem early (k : ℕ) (hk : k < 80) : ¬ IsPalindrome (revAdd^[k] 196) := by
  by_cases h10 : k < 10
  · let j : Fin 10 := ⟨k-0, by omega⟩
    have h : 0+j.val=k := by dsimp [j]; omega
    simpa only [h] using early0 j
  by_cases h20 : k < 20
  · let j : Fin 10 := ⟨k-10, by omega⟩
    have h : 10+j.val=k := by dsimp [j]; omega
    simpa only [h] using early10 j
  by_cases h30 : k < 30
  · let j : Fin 10 := ⟨k-20, by omega⟩
    have h : 20+j.val=k := by dsimp [j]; omega
    simpa only [h] using early20 j
  by_cases h40 : k < 40
  · let j : Fin 10 := ⟨k-30, by omega⟩
    have h : 30+j.val=k := by dsimp [j]; omega
    simpa only [h] using early30 j
  by_cases h50 : k < 50
  · let j : Fin 10 := ⟨k-40, by omega⟩
    have h : 40+j.val=k := by dsimp [j]; omega
    simpa only [h] using early40 j
  by_cases h60 : k < 60
  · let j : Fin 10 := ⟨k-50, by omega⟩
    have h : 50+j.val=k := by dsimp [j]; omega
    simpa only [h] using early50 j
  by_cases h70 : k < 70
  · let j : Fin 10 := ⟨k-60, by omega⟩
    have h : 60+j.val=k := by dsimp [j]; omega
    simpa only [h] using early60 j
  let j : Fin 10 := ⟨k-70, by omega⟩
  have h : 70+j.val=k := by dsimp [j]; omega
  simpa only [h] using early70 j

def H1 : Prop := ∀ k : ℕ, 80 ≤ k → k%2=0 → ¬ IsPalindrome (revAdd^[k] 196)

def H2 : Prop := ∀ k : ℕ, 80 ≤ k → k%2=1 → ¬ IsPalindrome (revAdd^[k] 196)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a006960.main := by
  intro h1 h2
  refine ⟨?_, smallStart⟩
  intro k
  by_cases hk : k < 80
  · exact early k hk
  · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
    · exact h1 k (by omega) hp
    · exact h2 k (by omega) hp

end OMA.R_oeis_a006960_R1
