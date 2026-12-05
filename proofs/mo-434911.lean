import OMAStatements.S_mo_434911
import Mathlib

open OMA.S_mo_434911

theorem mo434911_qodd (q : ℕ → ℕ) (h : ∀ n, q (2 * n + 1) = 0) (k n : ℕ) (hk : k = 2 * n + 1) :
    q k = 0 := by subst hk; exact h n

theorem mo434911_qeven (q : ℕ → ℕ) (h : ∀ n, 1 ≤ n → q (2 * n) = q n + 1) (k n e : ℕ)
    (hk : k = 2 * n) (he : q n = e) (hn : 1 ≤ n := by norm_num) : q k = e + 1 := by
  subst hk; rw [h n hn, he]

theorem mo434911_aodd (a : ℕ → ℕ) (h : ∀ n, a (2 * n + 1) = a n) (k n v : ℕ) (hk : k = 2 * n + 1)
    (hv : a n = v) : a k = v := by subst hk; rw [h n, hv]

theorem mo434911_aeven (q a : ℕ → ℕ)
    (h : ∀ n, 1 ≤ n → a (2 * n) = a n + a (n - 2 ^ q n) + a (2 * n - 2 ^ q n))
    (k n e u w v1 v2 v3 v : ℕ) (hk : k = 2 * n) (hq : q n = e) (h1 : a n = v1) (h2 : a u = v2)
    (h3 : a w = v3) (hn : 1 ≤ n := by norm_num) (hu : n - 2 ^ e = u := by norm_num)
    (hw : 2 * n - 2 ^ e = w := by norm_num) (hv : v1 + v2 + v3 = v := by norm_num) : a k = v := by
  subst hk; rw [h n hn, hq, hu, hw, h1, h2, h3, hv]

theorem OMA.solution : type_of% @OMA.S_mo_434911.main := by
  intro q a hq1 hq2 a0 ha1 ha2
  have q1 : q 1 = 0 := mo434911_qodd q hq1 1 0 rfl
  have q2 : q 2 = 1 := mo434911_qeven q hq2 2 1 0 rfl q1
  have q3 : q 3 = 0 := mo434911_qodd q hq1 3 1 rfl
  have q4 : q 4 = 2 := mo434911_qeven q hq2 4 2 1 rfl q2
  have q5 : q 5 = 0 := mo434911_qodd q hq1 5 2 rfl
  have q6 : q 6 = 1 := mo434911_qeven q hq2 6 3 0 rfl q3
  have q7 : q 7 = 0 := mo434911_qodd q hq1 7 3 rfl
  have q8 : q 8 = 3 := mo434911_qeven q hq2 8 4 2 rfl q4
  have q9 : q 9 = 0 := mo434911_qodd q hq1 9 4 rfl
  have q10 : q 10 = 1 := mo434911_qeven q hq2 10 5 0 rfl q5
  have q12 : q 12 = 2 := mo434911_qeven q hq2 12 6 1 rfl q6
  have q13 : q 13 = 0 := mo434911_qodd q hq1 13 6 rfl
  have q14 : q 14 = 1 := mo434911_qeven q hq2 14 7 0 rfl q7
  have q15 : q 15 = 0 := mo434911_qodd q hq1 15 7 rfl
  have q17 : q 17 = 0 := mo434911_qodd q hq1 17 8 rfl
  have q18 : q 18 = 1 := mo434911_qeven q hq2 18 9 0 rfl q9
  have q20 : q 20 = 2 := mo434911_qeven q hq2 20 10 1 rfl q10
  have q24 : q 24 = 3 := mo434911_qeven q hq2 24 12 2 rfl q12
  have q25 : q 25 = 0 := mo434911_qodd q hq1 25 12 rfl
  have q26 : q 26 = 1 := mo434911_qeven q hq2 26 13 0 rfl q13
  have q28 : q 28 = 2 := mo434911_qeven q hq2 28 14 1 rfl q14
  have q29 : q 29 = 0 := mo434911_qodd q hq1 29 14 rfl
  have q30 : q 30 = 1 := mo434911_qeven q hq2 30 15 0 rfl q15
  have q49 : q 49 = 0 := mo434911_qodd q hq1 49 24 rfl
  have q50 : q 50 = 1 := mo434911_qeven q hq2 50 25 0 rfl q25
  have q52 : q 52 = 2 := mo434911_qeven q hq2 52 26 1 rfl q26
  have q56 : q 56 = 3 := mo434911_qeven q hq2 56 28 2 rfl q28
  have q57 : q 57 = 0 := mo434911_qodd q hq1 57 28 rfl
  have q58 : q 58 = 1 := mo434911_qeven q hq2 58 29 0 rfl q29
  have q60 : q 60 = 2 := mo434911_qeven q hq2 60 30 1 rfl q30
  have q113 : q 113 = 0 := mo434911_qodd q hq1 113 56 rfl
  have q114 : q 114 = 1 := mo434911_qeven q hq2 114 57 0 rfl q57
  have q116 : q 116 = 2 := mo434911_qeven q hq2 116 58 1 rfl q58
  have q120 : q 120 = 3 := mo434911_qeven q hq2 120 60 2 rfl q60
  have a1 : a 1 = 1 := mo434911_aodd a ha1 1 0 1 rfl a0
  have a3 : a 3 = 1 := mo434911_aodd a ha1 3 1 1 rfl a1
  have a7 : a 7 = 1 := mo434911_aodd a ha1 7 3 1 rfl a3
  have a15 : a 15 = 1 := mo434911_aodd a ha1 15 7 1 rfl a7
  have a2 : a 2 = 3 := mo434911_aeven q a ha2 2 1 0 0 1 1 1 1 3 rfl q1 a1 a0 a1
  have a5 : a 5 = 3 := mo434911_aodd a ha1 5 2 3 rfl a2
  have a6 : a 6 = 7 := mo434911_aeven q a ha2 6 3 0 2 5 1 3 3 7 rfl q3 a3 a2 a5
  have a13 : a 13 = 7 := mo434911_aodd a ha1 13 6 7 rfl a6
  have a14 : a 14 = 15 := mo434911_aeven q a ha2 14 7 0 6 13 1 7 7 15 rfl q7 a7 a6 a13
  have a29 : a 29 = 15 := mo434911_aodd a ha1 29 14 15 rfl a14
  have a30 : a 30 = 31 := mo434911_aeven q a ha2 30 15 0 14 29 1 15 15 31 rfl q15 a15 a14 a29
  have a4 : a 4 = 7 := mo434911_aeven q a ha2 4 2 1 0 2 3 1 3 7 rfl q2 a2 a0 a2
  have a9 : a 9 = 7 := mo434911_aodd a ha1 9 4 7 rfl a4
  have a10 : a 10 = 17 := mo434911_aeven q a ha2 10 5 0 4 9 3 7 7 17 rfl q5 a5 a4 a9
  have a12 : a 12 = 31 := mo434911_aeven q a ha2 12 6 1 4 10 7 7 17 31 rfl q6 a6 a4 a10
  have a25 : a 25 = 31 := mo434911_aodd a ha1 25 12 31 rfl a12
  have a26 : a 26 = 69 := mo434911_aeven q a ha2 26 13 0 12 25 7 31 31 69 rfl q13 a13 a12 a25
  have a28 : a 28 = 115 := mo434911_aeven q a ha2 28 14 1 12 26 15 31 69 115 rfl q14 a14 a12 a26
  have a57 : a 57 = 115 := mo434911_aodd a ha1 57 28 115 rfl a28
  have a58 : a 58 = 245 := mo434911_aeven q a ha2 58 29 0 28 57 15 115 115 245 rfl q29 a29 a28 a57
  have a60 : a 60 = 391 := mo434911_aeven q a ha2 60 30 1 28 58 31 115 245 391 rfl q30 a30 a28 a58
  have a8 : a 8 = 15 := mo434911_aeven q a ha2 8 4 2 0 4 7 1 7 15 rfl q4 a4 a0 a4
  have a17 : a 17 = 15 := mo434911_aodd a ha1 17 8 15 rfl a8
  have a18 : a 18 = 37 := mo434911_aeven q a ha2 18 9 0 8 17 7 15 15 37 rfl q9 a9 a8 a17
  have a20 : a 20 = 69 := mo434911_aeven q a ha2 20 10 1 8 18 17 15 37 69 rfl q10 a10 a8 a18
  have a24 : a 24 = 115 := mo434911_aeven q a ha2 24 12 2 8 20 31 15 69 115 rfl q12 a12 a8 a20
  have a49 : a 49 = 115 := mo434911_aodd a ha1 49 24 115 rfl a24
  have a50 : a 50 = 261 := mo434911_aeven q a ha2 50 25 0 24 49 31 115 115 261 rfl q25 a25 a24 a49
  have a52 : a 52 = 445 := mo434911_aeven q a ha2 52 26 1 24 50 69 115 261 445 rfl q26 a26 a24 a50
  have a56 : a 56 = 675 := mo434911_aeven q a ha2 56 28 2 24 52 115 115 445 675 rfl q28 a28 a24 a52
  have a113 : a 113 = 675 := mo434911_aodd a ha1 113 56 675 rfl a56
  have a114 : a 114 = 1465 := mo434911_aeven q a ha2 114 57 0 56 113 115 675 675 1465 rfl q57 a57 a56 a113
  have a116 : a 116 = 2385 := mo434911_aeven q a ha2 116 58 1 56 114 245 675 1465 2385 rfl q58 a58 a56 a114
  have a120 : a 120 = 3451 := mo434911_aeven q a ha2 120 60 2 56 116 391 675 2385 3451 rfl q60 a60 a56 a116
  have a16 : a 16 = 31 := mo434911_aeven q a ha2 16 8 3 0 8 15 1 15 31 rfl q8 a8 a0 a8
  have a33 : a 33 = 31 := mo434911_aodd a ha1 33 16 31 rfl a16
  have a34 : a 34 = 77 := mo434911_aeven q a ha2 34 17 0 16 33 15 31 31 77 rfl q17 a17 a16 a33
  have a36 : a 36 = 145 := mo434911_aeven q a ha2 36 18 1 16 34 37 31 77 145 rfl q18 a18 a16 a34
  have a40 : a 40 = 245 := mo434911_aeven q a ha2 40 20 2 16 36 69 31 145 245 rfl q20 a20 a16 a36
  have a48 : a 48 = 391 := mo434911_aeven q a ha2 48 24 3 16 40 115 31 245 391 rfl q24 a24 a16 a40
  have a97 : a 97 = 391 := mo434911_aodd a ha1 97 48 391 rfl a48
  have a98 : a 98 = 897 := mo434911_aeven q a ha2 98 49 0 48 97 115 391 391 897 rfl q49 a49 a48 a97
  have a100 : a 100 = 1549 := mo434911_aeven q a ha2 100 50 1 48 98 261 391 897 1549 rfl q50 a50 a48 a98
  have a104 : a 104 = 2385 := mo434911_aeven q a ha2 104 52 2 48 100 445 391 1549 2385 rfl q52 a52 a48 a100
  have a112 : a 112 = 3451 := mo434911_aeven q a ha2 112 56 3 48 104 675 391 2385 3451 rfl q56 a56 a48 a104
  have a225 : a 225 = 3451 := mo434911_aodd a ha1 225 112 3451 rfl a112
  have a226 : a 226 = 7577 := mo434911_aeven q a ha2 226 113 0 112 225 675 3451 3451 7577 rfl q113 a113 a112 a225
  have a228 : a 228 = 12493 := mo434911_aeven q a ha2 228 114 1 112 226 1465 3451 7577 12493 rfl q114 a114 a112 a226
  have a232 : a 232 = 18329 := mo434911_aeven q a ha2 232 116 2 112 228 2385 3451 12493 18329 rfl q116 a116 a112 a228
  have a240 : a 240 = 25231 := mo434911_aeven q a ha2 240 120 3 112 232 3451 3451 18329 25231 rfl q120 a120 a112 a232
  intro m hm n hn
  simp only [Finset.mem_range] at hm hn
  interval_cases m <;> interval_cases n <;>
    simp only [Nat.reducePow, Nat.reduceMul, Nat.reduceSub] <;>
    first
      | (rw [a0]; decide)
      | (rw [a1]; decide)
      | (rw [a2]; decide)
      | (rw [a3]; decide)
      | (rw [a4]; decide)
      | (rw [a6]; decide)
      | (rw [a7]; decide)
      | (rw [a8]; decide)
      | (rw [a12]; decide)
      | (rw [a14]; decide)
      | (rw [a15]; decide)
      | (rw [a16]; decide)
      | (rw [a24]; decide)
      | (rw [a28]; decide)
      | (rw [a30]; decide)
      | (rw [a48]; decide)
      | (rw [a56]; decide)
      | (rw [a60]; decide)
      | (rw [a112]; decide)
      | (rw [a120]; decide)
      | (rw [a240]; decide)
