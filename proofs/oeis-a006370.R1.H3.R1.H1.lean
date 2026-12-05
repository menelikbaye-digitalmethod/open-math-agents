import OMAReductions.R_oeis_a006370_R1_H3_R1
import Mathlib

open OMA.S_oeis_a006370

/-! Stopping-time certificates: for `n = 2^s q + r` the first iterates are linear in `q` with
parities fixed by `r`, and the last one is below `n`. -/

lemma OMA.Ccol.sE {v w : ℕ} (h : v = 2 * w) : collatzStep v = w := by
  subst h; unfold collatzStep; rw [if_pos (even_two_mul w)]; omega

lemma OMA.Ccol.sO {v w : ℕ} (h : v = 2 * w + 1) : collatzStep v = 3 * v + 1 := by
  subst h; unfold collatzStep; rw [if_neg (by rw [Nat.not_even_iff_odd]; exact odd_two_mul_add_one w)]

lemma OMA.Ccol.d7_59 (n : ℕ) (h : n % 128 = 59) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 128 * q + 59 := ⟨n / 128, by omega⟩
  · have e0 : collatzStep^[0] n = 128 * q + 59 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 384 * q + 178 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 128 * q + 59) (w := 64 * q + 29) (by ring)]; ring
    have e2 : collatzStep^[2] n = 192 * q + 89 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 384 * q + 178) (w := 192 * q + 89) (by ring)]
    have e3 : collatzStep^[3] n = 576 * q + 268 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 192 * q + 89) (w := 96 * q + 44) (by ring)]; ring
    have e4 : collatzStep^[4] n = 288 * q + 134 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 576 * q + 268) (w := 288 * q + 134) (by ring)]
    have e5 : collatzStep^[5] n = 144 * q + 67 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 288 * q + 134) (w := 144 * q + 67) (by ring)]
    have e6 : collatzStep^[6] n = 432 * q + 202 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 144 * q + 67) (w := 72 * q + 33) (by ring)]; ring
    have e7 : collatzStep^[7] n = 216 * q + 101 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 432 * q + 202) (w := 216 * q + 101) (by ring)]
    have e8 : collatzStep^[8] n = 648 * q + 304 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 216 * q + 101) (w := 108 * q + 50) (by ring)]; ring
    have e9 : collatzStep^[9] n = 324 * q + 152 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 648 * q + 304) (w := 324 * q + 152) (by ring)]
    have e10 : collatzStep^[10] n = 162 * q + 76 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 324 * q + 152) (w := 162 * q + 76) (by ring)]
    have e11 : collatzStep^[11] n = 81 * q + 38 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 162 * q + 76) (w := 81 * q + 38) (by ring)]
    exact ⟨11, by rw [e11]; omega⟩
lemma OMA.Ccol.d8_123 (n : ℕ) (h : n % 256 = 123) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 123 := ⟨n / 256, by omega⟩
  · have e0 : collatzStep^[0] n = 256 * q + 123 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 768 * q + 370 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 256 * q + 123) (w := 128 * q + 61) (by ring)]; ring
    have e2 : collatzStep^[2] n = 384 * q + 185 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 768 * q + 370) (w := 384 * q + 185) (by ring)]
    have e3 : collatzStep^[3] n = 1152 * q + 556 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 384 * q + 185) (w := 192 * q + 92) (by ring)]; ring
    have e4 : collatzStep^[4] n = 576 * q + 278 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 1152 * q + 556) (w := 576 * q + 278) (by ring)]
    have e5 : collatzStep^[5] n = 288 * q + 139 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 576 * q + 278) (w := 288 * q + 139) (by ring)]
    have e6 : collatzStep^[6] n = 864 * q + 418 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 288 * q + 139) (w := 144 * q + 69) (by ring)]; ring
    have e7 : collatzStep^[7] n = 432 * q + 209 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 864 * q + 418) (w := 432 * q + 209) (by ring)]
    have e8 : collatzStep^[8] n = 1296 * q + 628 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 432 * q + 209) (w := 216 * q + 104) (by ring)]; ring
    have e9 : collatzStep^[9] n = 648 * q + 314 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 1296 * q + 628) (w := 648 * q + 314) (by ring)]
    have e10 : collatzStep^[10] n = 324 * q + 157 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 648 * q + 314) (w := 324 * q + 157) (by ring)]
    have e11 : collatzStep^[11] n = 972 * q + 472 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 324 * q + 157) (w := 162 * q + 78) (by ring)]; ring
    have e12 : collatzStep^[12] n = 486 * q + 236 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 972 * q + 472) (w := 486 * q + 236) (by ring)]
    have e13 : collatzStep^[13] n = 243 * q + 118 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 486 * q + 236) (w := 243 * q + 118) (by ring)]
    exact ⟨13, by rw [e13]; omega⟩
lemma OMA.Ccol.d8_219 (n : ℕ) (h : n % 256 = 219) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 256 * q + 219 := ⟨n / 256, by omega⟩
  · have e0 : collatzStep^[0] n = 256 * q + 219 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 768 * q + 658 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 256 * q + 219) (w := 128 * q + 109) (by ring)]; ring
    have e2 : collatzStep^[2] n = 384 * q + 329 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 768 * q + 658) (w := 384 * q + 329) (by ring)]
    have e3 : collatzStep^[3] n = 1152 * q + 988 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 384 * q + 329) (w := 192 * q + 164) (by ring)]; ring
    have e4 : collatzStep^[4] n = 576 * q + 494 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 1152 * q + 988) (w := 576 * q + 494) (by ring)]
    have e5 : collatzStep^[5] n = 288 * q + 247 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 576 * q + 494) (w := 288 * q + 247) (by ring)]
    have e6 : collatzStep^[6] n = 864 * q + 742 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 288 * q + 247) (w := 144 * q + 123) (by ring)]; ring
    have e7 : collatzStep^[7] n = 432 * q + 371 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 864 * q + 742) (w := 432 * q + 371) (by ring)]
    have e8 : collatzStep^[8] n = 1296 * q + 1114 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 432 * q + 371) (w := 216 * q + 185) (by ring)]; ring
    have e9 : collatzStep^[9] n = 648 * q + 557 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 1296 * q + 1114) (w := 648 * q + 557) (by ring)]
    have e10 : collatzStep^[10] n = 1944 * q + 1672 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 648 * q + 557) (w := 324 * q + 278) (by ring)]; ring
    have e11 : collatzStep^[11] n = 972 * q + 836 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 1944 * q + 1672) (w := 972 * q + 836) (by ring)]
    have e12 : collatzStep^[12] n = 486 * q + 418 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 972 * q + 836) (w := 486 * q + 418) (by ring)]
    have e13 : collatzStep^[13] n = 243 * q + 209 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 486 * q + 418) (w := 243 * q + 209) (by ring)]
    exact ⟨13, by rw [e13]; omega⟩
lemma OMA.Ccol.d10_347 (n : ℕ) (h : n % 1024 = 347) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 347 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 347 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 1042 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 347) (w := 512 * q + 173) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 521 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 1042) (w := 1536 * q + 521) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 1564 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 521) (w := 768 * q + 260) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 782 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 1564) (w := 2304 * q + 782) (by ring)]
    have e5 : collatzStep^[5] n = 1152 * q + 391 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 2304 * q + 782) (w := 1152 * q + 391) (by ring)]
    have e6 : collatzStep^[6] n = 3456 * q + 1174 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 1152 * q + 391) (w := 576 * q + 195) (by ring)]; ring
    have e7 : collatzStep^[7] n = 1728 * q + 587 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3456 * q + 1174) (w := 1728 * q + 587) (by ring)]
    have e8 : collatzStep^[8] n = 5184 * q + 1762 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 1728 * q + 587) (w := 864 * q + 293) (by ring)]; ring
    have e9 : collatzStep^[9] n = 2592 * q + 881 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 1762) (w := 2592 * q + 881) (by ring)]
    have e10 : collatzStep^[10] n = 7776 * q + 2644 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 2592 * q + 881) (w := 1296 * q + 440) (by ring)]; ring
    have e11 : collatzStep^[11] n = 3888 * q + 1322 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 2644) (w := 3888 * q + 1322) (by ring)]
    have e12 : collatzStep^[12] n = 1944 * q + 661 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 3888 * q + 1322) (w := 1944 * q + 661) (by ring)]
    have e13 : collatzStep^[13] n = 5832 * q + 1984 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 1944 * q + 661) (w := 972 * q + 330) (by ring)]; ring
    have e14 : collatzStep^[14] n = 2916 * q + 992 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 1984) (w := 2916 * q + 992) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 496 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 992) (w := 1458 * q + 496) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 248 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 496) (w := 729 * q + 248) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d10_507 (n : ℕ) (h : n % 1024 = 507) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 507 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 507 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 1522 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 507) (w := 512 * q + 253) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 761 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 1522) (w := 1536 * q + 761) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 2284 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 761) (w := 768 * q + 380) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 1142 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 2284) (w := 2304 * q + 1142) (by ring)]
    have e5 : collatzStep^[5] n = 1152 * q + 571 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 2304 * q + 1142) (w := 1152 * q + 571) (by ring)]
    have e6 : collatzStep^[6] n = 3456 * q + 1714 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 1152 * q + 571) (w := 576 * q + 285) (by ring)]; ring
    have e7 : collatzStep^[7] n = 1728 * q + 857 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3456 * q + 1714) (w := 1728 * q + 857) (by ring)]
    have e8 : collatzStep^[8] n = 5184 * q + 2572 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 1728 * q + 857) (w := 864 * q + 428) (by ring)]; ring
    have e9 : collatzStep^[9] n = 2592 * q + 1286 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 2572) (w := 2592 * q + 1286) (by ring)]
    have e10 : collatzStep^[10] n = 1296 * q + 643 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 2592 * q + 1286) (w := 1296 * q + 643) (by ring)]
    have e11 : collatzStep^[11] n = 3888 * q + 1930 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 1296 * q + 643) (w := 648 * q + 321) (by ring)]; ring
    have e12 : collatzStep^[12] n = 1944 * q + 965 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 3888 * q + 1930) (w := 1944 * q + 965) (by ring)]
    have e13 : collatzStep^[13] n = 5832 * q + 2896 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 1944 * q + 965) (w := 972 * q + 482) (by ring)]; ring
    have e14 : collatzStep^[14] n = 2916 * q + 1448 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 2896) (w := 2916 * q + 1448) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 724 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 1448) (w := 1458 * q + 724) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 362 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 724) (w := 729 * q + 362) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d13_539 (n : ℕ) (h : n % 8192 = 539) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 539 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 539 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 1618 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 539) (w := 4096 * q + 269) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 809 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 1618) (w := 12288 * q + 809) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 2428 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 809) (w := 6144 * q + 404) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 1214 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 2428) (w := 18432 * q + 1214) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 607 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 1214) (w := 9216 * q + 607) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 1822 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 607) (w := 4608 * q + 303) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 911 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 1822) (w := 13824 * q + 911) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 2734 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 911) (w := 6912 * q + 455) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 1367 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 2734) (w := 20736 * q + 1367) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 4102 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 1367) (w := 10368 * q + 683) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 2051 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 4102) (w := 31104 * q + 2051) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 6154 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 2051) (w := 15552 * q + 1025) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 3077 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 6154) (w := 46656 * q + 3077) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 9232 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 3077) (w := 23328 * q + 1538) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 4616 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 9232) (w := 69984 * q + 4616) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 2308 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 4616) (w := 34992 * q + 2308) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 1154 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 2308) (w := 17496 * q + 1154) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 577 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 1154) (w := 8748 * q + 577) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 1732 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 577) (w := 4374 * q + 288) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 866 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 1732) (w := 13122 * q + 866) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 433 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 866) (w := 6561 * q + 433) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d10_923 (n : ℕ) (h : n % 1024 = 923) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 1024 * q + 923 := ⟨n / 1024, by omega⟩
  · have e0 : collatzStep^[0] n = 1024 * q + 923 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 3072 * q + 2770 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 1024 * q + 923) (w := 512 * q + 461) (by ring)]; ring
    have e2 : collatzStep^[2] n = 1536 * q + 1385 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 3072 * q + 2770) (w := 1536 * q + 1385) (by ring)]
    have e3 : collatzStep^[3] n = 4608 * q + 4156 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 1536 * q + 1385) (w := 768 * q + 692) (by ring)]; ring
    have e4 : collatzStep^[4] n = 2304 * q + 2078 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 4608 * q + 4156) (w := 2304 * q + 2078) (by ring)]
    have e5 : collatzStep^[5] n = 1152 * q + 1039 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 2304 * q + 2078) (w := 1152 * q + 1039) (by ring)]
    have e6 : collatzStep^[6] n = 3456 * q + 3118 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 1152 * q + 1039) (w := 576 * q + 519) (by ring)]; ring
    have e7 : collatzStep^[7] n = 1728 * q + 1559 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 3456 * q + 3118) (w := 1728 * q + 1559) (by ring)]
    have e8 : collatzStep^[8] n = 5184 * q + 4678 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 1728 * q + 1559) (w := 864 * q + 779) (by ring)]; ring
    have e9 : collatzStep^[9] n = 2592 * q + 2339 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 5184 * q + 4678) (w := 2592 * q + 2339) (by ring)]
    have e10 : collatzStep^[10] n = 7776 * q + 7018 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 2592 * q + 2339) (w := 1296 * q + 1169) (by ring)]; ring
    have e11 : collatzStep^[11] n = 3888 * q + 3509 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 7776 * q + 7018) (w := 3888 * q + 3509) (by ring)]
    have e12 : collatzStep^[12] n = 11664 * q + 10528 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 3888 * q + 3509) (w := 1944 * q + 1754) (by ring)]; ring
    have e13 : collatzStep^[13] n = 5832 * q + 5264 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 11664 * q + 10528) (w := 5832 * q + 5264) (by ring)]
    have e14 : collatzStep^[14] n = 2916 * q + 2632 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 5832 * q + 5264) (w := 2916 * q + 2632) (by ring)]
    have e15 : collatzStep^[15] n = 1458 * q + 1316 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 2916 * q + 2632) (w := 1458 * q + 1316) (by ring)]
    have e16 : collatzStep^[16] n = 729 * q + 658 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 1458 * q + 1316) (w := 729 * q + 658) (by ring)]
    exact ⟨16, by rw [e16]; omega⟩
lemma OMA.Ccol.d12_1019 (n : ℕ) (h : n % 4096 = 1019) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1019 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 1019 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 3058 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1019) (w := 2048 * q + 509) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 1529 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 3058) (w := 6144 * q + 1529) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 4588 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 1529) (w := 3072 * q + 764) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 2294 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 4588) (w := 9216 * q + 2294) (by ring)]
    have e5 : collatzStep^[5] n = 4608 * q + 1147 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 9216 * q + 2294) (w := 4608 * q + 1147) (by ring)]
    have e6 : collatzStep^[6] n = 13824 * q + 3442 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 4608 * q + 1147) (w := 2304 * q + 573) (by ring)]; ring
    have e7 : collatzStep^[7] n = 6912 * q + 1721 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 3442) (w := 6912 * q + 1721) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 5164 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 1721) (w := 3456 * q + 860) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 2582 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 5164) (w := 10368 * q + 2582) (by ring)]
    have e10 : collatzStep^[10] n = 5184 * q + 1291 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 10368 * q + 2582) (w := 5184 * q + 1291) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 3874 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 5184 * q + 1291) (w := 2592 * q + 645) (by ring)]; ring
    have e12 : collatzStep^[12] n = 7776 * q + 1937 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 3874) (w := 7776 * q + 1937) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 5812 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 1937) (w := 3888 * q + 968) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 2906 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 5812) (w := 11664 * q + 2906) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 1453 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 2906) (w := 5832 * q + 1453) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 4360 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 1453) (w := 2916 * q + 726) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 2180 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 4360) (w := 8748 * q + 2180) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1090 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 2180) (w := 4374 * q + 1090) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 545 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1090) (w := 2187 * q + 545) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d12_1435 (n : ℕ) (h : n % 4096 = 1435) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1435 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 1435 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 4306 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1435) (w := 2048 * q + 717) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 2153 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 4306) (w := 6144 * q + 2153) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 6460 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 2153) (w := 3072 * q + 1076) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 3230 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 6460) (w := 9216 * q + 3230) (by ring)]
    have e5 : collatzStep^[5] n = 4608 * q + 1615 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 9216 * q + 3230) (w := 4608 * q + 1615) (by ring)]
    have e6 : collatzStep^[6] n = 13824 * q + 4846 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 4608 * q + 1615) (w := 2304 * q + 807) (by ring)]; ring
    have e7 : collatzStep^[7] n = 6912 * q + 2423 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 4846) (w := 6912 * q + 2423) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 7270 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 2423) (w := 3456 * q + 1211) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 3635 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 7270) (w := 10368 * q + 3635) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 10906 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 3635) (w := 5184 * q + 1817) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 5453 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 10906) (w := 15552 * q + 5453) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 16360 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 5453) (w := 7776 * q + 2726) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 8180 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 16360) (w := 23328 * q + 8180) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 4090 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 8180) (w := 11664 * q + 4090) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 2045 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 4090) (w := 5832 * q + 2045) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 6136 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 2045) (w := 2916 * q + 1022) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 3068 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 6136) (w := 8748 * q + 3068) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1534 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 3068) (w := 4374 * q + 1534) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 767 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1534) (w := 2187 * q + 767) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_1563 (n : ℕ) (h : n % 8192 = 1563) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 1563 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 1563 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 4690 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 1563) (w := 4096 * q + 781) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 2345 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 4690) (w := 12288 * q + 2345) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 7036 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 2345) (w := 6144 * q + 1172) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 3518 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 7036) (w := 18432 * q + 3518) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 1759 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 3518) (w := 9216 * q + 1759) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 5278 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 1759) (w := 4608 * q + 879) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 2639 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 5278) (w := 13824 * q + 2639) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 7918 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 2639) (w := 6912 * q + 1319) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 3959 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 7918) (w := 20736 * q + 3959) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 11878 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 3959) (w := 10368 * q + 1979) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 5939 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 11878) (w := 31104 * q + 5939) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 17818 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 5939) (w := 15552 * q + 2969) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 8909 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 17818) (w := 46656 * q + 8909) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 26728 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 8909) (w := 23328 * q + 4454) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 13364 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 26728) (w := 69984 * q + 13364) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 6682 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 13364) (w := 34992 * q + 6682) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 3341 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 6682) (w := 17496 * q + 3341) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 10024 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 3341) (w := 8748 * q + 1670) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 5012 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 10024) (w := 26244 * q + 5012) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 2506 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 5012) (w := 13122 * q + 2506) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1253 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 2506) (w := 6561 * q + 1253) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_1787 (n : ℕ) (h : n % 4096 = 1787) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 1787 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 1787 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 5362 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 1787) (w := 2048 * q + 893) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 2681 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 5362) (w := 6144 * q + 2681) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 8044 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 2681) (w := 3072 * q + 1340) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 4022 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 8044) (w := 9216 * q + 4022) (by ring)]
    have e5 : collatzStep^[5] n = 4608 * q + 2011 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 9216 * q + 4022) (w := 4608 * q + 2011) (by ring)]
    have e6 : collatzStep^[6] n = 13824 * q + 6034 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 4608 * q + 2011) (w := 2304 * q + 1005) (by ring)]; ring
    have e7 : collatzStep^[7] n = 6912 * q + 3017 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 6034) (w := 6912 * q + 3017) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 9052 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 3017) (w := 3456 * q + 1508) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 4526 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 9052) (w := 10368 * q + 4526) (by ring)]
    have e10 : collatzStep^[10] n = 5184 * q + 2263 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 10368 * q + 4526) (w := 5184 * q + 2263) (by ring)]
    have e11 : collatzStep^[11] n = 15552 * q + 6790 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 5184 * q + 2263) (w := 2592 * q + 1131) (by ring)]; ring
    have e12 : collatzStep^[12] n = 7776 * q + 3395 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 6790) (w := 7776 * q + 3395) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 10186 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 3395) (w := 3888 * q + 1697) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 5093 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 10186) (w := 11664 * q + 5093) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 15280 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 5093) (w := 5832 * q + 2546) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 7640 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 15280) (w := 17496 * q + 7640) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 3820 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 7640) (w := 8748 * q + 3820) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 1910 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 3820) (w := 4374 * q + 1910) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 955 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 1910) (w := 2187 * q + 955) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_2075 (n : ℕ) (h : n % 8192 = 2075) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2075 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 2075 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 6226 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2075) (w := 4096 * q + 1037) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 3113 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 6226) (w := 12288 * q + 3113) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 9340 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3113) (w := 6144 * q + 1556) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 4670 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 9340) (w := 18432 * q + 4670) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 2335 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 4670) (w := 9216 * q + 2335) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 7006 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 2335) (w := 4608 * q + 1167) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 3503 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 7006) (w := 13824 * q + 3503) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 10510 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 3503) (w := 6912 * q + 1751) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 5255 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 10510) (w := 20736 * q + 5255) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 15766 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 5255) (w := 10368 * q + 2627) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 7883 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 15766) (w := 31104 * q + 7883) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 23650 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 7883) (w := 15552 * q + 3941) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 11825 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 23650) (w := 46656 * q + 11825) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 35476 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 11825) (w := 23328 * q + 5912) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 17738 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 35476) (w := 69984 * q + 17738) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 8869 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 17738) (w := 34992 * q + 8869) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 26608 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 8869) (w := 17496 * q + 4434) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 13304 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 26608) (w := 52488 * q + 13304) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 6652 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 13304) (w := 26244 * q + 6652) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 3326 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 6652) (w := 13122 * q + 3326) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1663 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3326) (w := 6561 * q + 1663) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_2203 (n : ℕ) (h : n % 4096 = 2203) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2203 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 2203 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 6610 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2203) (w := 2048 * q + 1101) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 3305 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 6610) (w := 6144 * q + 3305) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 9916 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 3305) (w := 3072 * q + 1652) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 4958 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 9916) (w := 9216 * q + 4958) (by ring)]
    have e5 : collatzStep^[5] n = 4608 * q + 2479 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 9216 * q + 4958) (w := 4608 * q + 2479) (by ring)]
    have e6 : collatzStep^[6] n = 13824 * q + 7438 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 4608 * q + 2479) (w := 2304 * q + 1239) (by ring)]; ring
    have e7 : collatzStep^[7] n = 6912 * q + 3719 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 7438) (w := 6912 * q + 3719) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 11158 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 3719) (w := 3456 * q + 1859) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 5579 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 11158) (w := 10368 * q + 5579) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 16738 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 5579) (w := 5184 * q + 2789) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 8369 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 16738) (w := 15552 * q + 8369) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 25108 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 8369) (w := 7776 * q + 4184) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 12554 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 25108) (w := 23328 * q + 12554) (by ring)]
    have e14 : collatzStep^[14] n = 11664 * q + 6277 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 12554) (w := 11664 * q + 6277) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 18832 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 6277) (w := 5832 * q + 3138) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 9416 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 18832) (w := 17496 * q + 9416) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 4708 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 9416) (w := 8748 * q + 4708) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 2354 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 4708) (w := 4374 * q + 2354) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1177 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 2354) (w := 2187 * q + 1177) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_2331 (n : ℕ) (h : n % 8192 = 2331) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 2331 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 2331 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 6994 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 2331) (w := 4096 * q + 1165) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 3497 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 6994) (w := 12288 * q + 3497) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 10492 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 3497) (w := 6144 * q + 1748) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 5246 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 10492) (w := 18432 * q + 5246) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 2623 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 5246) (w := 9216 * q + 2623) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 7870 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 2623) (w := 4608 * q + 1311) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 3935 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 7870) (w := 13824 * q + 3935) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 11806 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 3935) (w := 6912 * q + 1967) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 5903 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 11806) (w := 20736 * q + 5903) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 17710 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 5903) (w := 10368 * q + 2951) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 8855 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 17710) (w := 31104 * q + 8855) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 26566 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 8855) (w := 15552 * q + 4427) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 13283 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 26566) (w := 46656 * q + 13283) (by ring)]
    have e14 : collatzStep^[14] n = 139968 * q + 39850 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 46656 * q + 13283) (w := 23328 * q + 6641) (by ring)]; ring
    have e15 : collatzStep^[15] n = 69984 * q + 19925 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 139968 * q + 39850) (w := 69984 * q + 19925) (by ring)]
    have e16 : collatzStep^[16] n = 209952 * q + 59776 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 69984 * q + 19925) (w := 34992 * q + 9962) (by ring)]; ring
    have e17 : collatzStep^[17] n = 104976 * q + 29888 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 209952 * q + 59776) (w := 104976 * q + 29888) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 14944 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 29888) (w := 52488 * q + 14944) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 7472 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 14944) (w := 26244 * q + 7472) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 3736 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 7472) (w := 13122 * q + 3736) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 1868 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 3736) (w := 6561 * q + 1868) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_2587 (n : ℕ) (h : n % 4096 = 2587) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2587 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 2587 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 7762 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2587) (w := 2048 * q + 1293) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 3881 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 7762) (w := 6144 * q + 3881) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 11644 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 3881) (w := 3072 * q + 1940) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 5822 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 11644) (w := 9216 * q + 5822) (by ring)]
    have e5 : collatzStep^[5] n = 4608 * q + 2911 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 9216 * q + 5822) (w := 4608 * q + 2911) (by ring)]
    have e6 : collatzStep^[6] n = 13824 * q + 8734 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 4608 * q + 2911) (w := 2304 * q + 1455) (by ring)]; ring
    have e7 : collatzStep^[7] n = 6912 * q + 4367 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 8734) (w := 6912 * q + 4367) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 13102 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 4367) (w := 3456 * q + 2183) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 6551 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 13102) (w := 10368 * q + 6551) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 19654 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 6551) (w := 5184 * q + 3275) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 9827 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 19654) (w := 15552 * q + 9827) (by ring)]
    have e12 : collatzStep^[12] n = 46656 * q + 29482 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 15552 * q + 9827) (w := 7776 * q + 4913) (by ring)]; ring
    have e13 : collatzStep^[13] n = 23328 * q + 14741 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 46656 * q + 29482) (w := 23328 * q + 14741) (by ring)]
    have e14 : collatzStep^[14] n = 69984 * q + 44224 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sO (v := 23328 * q + 14741) (w := 11664 * q + 7370) (by ring)]; ring
    have e15 : collatzStep^[15] n = 34992 * q + 22112 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 69984 * q + 44224) (w := 34992 * q + 22112) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 11056 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 22112) (w := 17496 * q + 11056) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 5528 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 11056) (w := 8748 * q + 5528) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 2764 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 5528) (w := 4374 * q + 2764) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1382 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 2764) (w := 2187 * q + 1382) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d12_2907 (n : ℕ) (h : n % 4096 = 2907) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 2907 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 2907 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 8722 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 2907) (w := 2048 * q + 1453) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 4361 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 8722) (w := 6144 * q + 4361) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 13084 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 4361) (w := 3072 * q + 2180) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 6542 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 13084) (w := 9216 * q + 6542) (by ring)]
    have e5 : collatzStep^[5] n = 4608 * q + 3271 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 9216 * q + 6542) (w := 4608 * q + 3271) (by ring)]
    have e6 : collatzStep^[6] n = 13824 * q + 9814 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 4608 * q + 3271) (w := 2304 * q + 1635) (by ring)]; ring
    have e7 : collatzStep^[7] n = 6912 * q + 4907 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 9814) (w := 6912 * q + 4907) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 14722 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 4907) (w := 3456 * q + 2453) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 7361 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 14722) (w := 10368 * q + 7361) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 22084 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 7361) (w := 5184 * q + 3680) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 11042 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 22084) (w := 15552 * q + 11042) (by ring)]
    have e12 : collatzStep^[12] n = 7776 * q + 5521 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 11042) (w := 7776 * q + 5521) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 16564 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 5521) (w := 3888 * q + 2760) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 8282 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 16564) (w := 11664 * q + 8282) (by ring)]
    have e15 : collatzStep^[15] n = 5832 * q + 4141 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 11664 * q + 8282) (w := 5832 * q + 4141) (by ring)]
    have e16 : collatzStep^[16] n = 17496 * q + 12424 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 5832 * q + 4141) (w := 2916 * q + 2070) (by ring)]; ring
    have e17 : collatzStep^[17] n = 8748 * q + 6212 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 12424) (w := 8748 * q + 6212) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 3106 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 6212) (w := 4374 * q + 3106) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1553 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 3106) (w := 2187 * q + 1553) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_3067 (n : ℕ) (h : n % 8192 = 3067) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3067 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3067 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 9202 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3067) (w := 4096 * q + 1533) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 4601 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 9202) (w := 12288 * q + 4601) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 13804 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 4601) (w := 6144 * q + 2300) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 6902 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 13804) (w := 18432 * q + 6902) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 3451 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 6902) (w := 9216 * q + 3451) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 10354 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 3451) (w := 4608 * q + 1725) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 5177 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 10354) (w := 13824 * q + 5177) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 15532 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 5177) (w := 6912 * q + 2588) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 7766 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 15532) (w := 20736 * q + 7766) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 3883 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 7766) (w := 10368 * q + 3883) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 11650 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 3883) (w := 5184 * q + 1941) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 5825 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 11650) (w := 15552 * q + 5825) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 17476 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 5825) (w := 7776 * q + 2912) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 8738 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 17476) (w := 23328 * q + 8738) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 4369 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 8738) (w := 11664 * q + 4369) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 13108 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 4369) (w := 5832 * q + 2184) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 6554 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 13108) (w := 17496 * q + 6554) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 3277 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 6554) (w := 8748 * q + 3277) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 9832 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 3277) (w := 4374 * q + 1638) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 4916 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 9832) (w := 13122 * q + 4916) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2458 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 4916) (w := 6561 * q + 2458) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_3483 (n : ℕ) (h : n % 8192 = 3483) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3483 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3483 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 10450 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3483) (w := 4096 * q + 1741) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 5225 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 10450) (w := 12288 * q + 5225) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 15676 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 5225) (w := 6144 * q + 2612) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 7838 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 15676) (w := 18432 * q + 7838) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 3919 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 7838) (w := 9216 * q + 3919) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 11758 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 3919) (w := 4608 * q + 1959) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 5879 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 11758) (w := 13824 * q + 5879) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 17638 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 5879) (w := 6912 * q + 2939) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 8819 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 17638) (w := 20736 * q + 8819) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 26458 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 8819) (w := 10368 * q + 4409) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 13229 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 26458) (w := 31104 * q + 13229) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 39688 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 13229) (w := 15552 * q + 6614) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 19844 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 39688) (w := 46656 * q + 19844) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 9922 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 19844) (w := 23328 * q + 9922) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 4961 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 9922) (w := 11664 * q + 4961) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 14884 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 4961) (w := 5832 * q + 2480) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 7442 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 14884) (w := 17496 * q + 7442) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 3721 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 7442) (w := 8748 * q + 3721) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 11164 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 3721) (w := 4374 * q + 1860) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 5582 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 11164) (w := 13122 * q + 5582) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 2791 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 5582) (w := 6561 * q + 2791) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d12_3675 (n : ℕ) (h : n % 4096 = 3675) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 4096 * q + 3675 := ⟨n / 4096, by omega⟩
  · have e0 : collatzStep^[0] n = 4096 * q + 3675 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 12288 * q + 11026 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 4096 * q + 3675) (w := 2048 * q + 1837) (by ring)]; ring
    have e2 : collatzStep^[2] n = 6144 * q + 5513 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 12288 * q + 11026) (w := 6144 * q + 5513) (by ring)]
    have e3 : collatzStep^[3] n = 18432 * q + 16540 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 6144 * q + 5513) (w := 3072 * q + 2756) (by ring)]; ring
    have e4 : collatzStep^[4] n = 9216 * q + 8270 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 18432 * q + 16540) (w := 9216 * q + 8270) (by ring)]
    have e5 : collatzStep^[5] n = 4608 * q + 4135 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 9216 * q + 8270) (w := 4608 * q + 4135) (by ring)]
    have e6 : collatzStep^[6] n = 13824 * q + 12406 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 4608 * q + 4135) (w := 2304 * q + 2067) (by ring)]; ring
    have e7 : collatzStep^[7] n = 6912 * q + 6203 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 13824 * q + 12406) (w := 6912 * q + 6203) (by ring)]
    have e8 : collatzStep^[8] n = 20736 * q + 18610 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 6912 * q + 6203) (w := 3456 * q + 3101) (by ring)]; ring
    have e9 : collatzStep^[9] n = 10368 * q + 9305 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 20736 * q + 18610) (w := 10368 * q + 9305) (by ring)]
    have e10 : collatzStep^[10] n = 31104 * q + 27916 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 10368 * q + 9305) (w := 5184 * q + 4652) (by ring)]; ring
    have e11 : collatzStep^[11] n = 15552 * q + 13958 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 31104 * q + 27916) (w := 15552 * q + 13958) (by ring)]
    have e12 : collatzStep^[12] n = 7776 * q + 6979 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 15552 * q + 13958) (w := 7776 * q + 6979) (by ring)]
    have e13 : collatzStep^[13] n = 23328 * q + 20938 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 7776 * q + 6979) (w := 3888 * q + 3489) (by ring)]; ring
    have e14 : collatzStep^[14] n = 11664 * q + 10469 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 23328 * q + 20938) (w := 11664 * q + 10469) (by ring)]
    have e15 : collatzStep^[15] n = 34992 * q + 31408 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 11664 * q + 10469) (w := 5832 * q + 5234) (by ring)]; ring
    have e16 : collatzStep^[16] n = 17496 * q + 15704 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 34992 * q + 31408) (w := 17496 * q + 15704) (by ring)]
    have e17 : collatzStep^[17] n = 8748 * q + 7852 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 17496 * q + 15704) (w := 8748 * q + 7852) (by ring)]
    have e18 : collatzStep^[18] n = 4374 * q + 3926 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 8748 * q + 7852) (w := 4374 * q + 3926) (by ring)]
    have e19 : collatzStep^[19] n = 2187 * q + 1963 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 4374 * q + 3926) (w := 2187 * q + 1963) (by ring)]
    exact ⟨19, by rw [e19]; omega⟩
lemma OMA.Ccol.d13_3835 (n : ℕ) (h : n % 8192 = 3835) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 3835 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 3835 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 11506 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 3835) (w := 4096 * q + 1917) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 5753 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 11506) (w := 12288 * q + 5753) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 17260 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 5753) (w := 6144 * q + 2876) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 8630 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 17260) (w := 18432 * q + 8630) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 4315 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 8630) (w := 9216 * q + 4315) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 12946 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 4315) (w := 4608 * q + 2157) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 6473 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 12946) (w := 13824 * q + 6473) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 19420 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 6473) (w := 6912 * q + 3236) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 9710 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 19420) (w := 20736 * q + 9710) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 4855 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 9710) (w := 10368 * q + 4855) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 14566 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 4855) (w := 5184 * q + 2427) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 7283 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 14566) (w := 15552 * q + 7283) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 21850 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 7283) (w := 7776 * q + 3641) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 10925 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 21850) (w := 23328 * q + 10925) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 32776 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 10925) (w := 11664 * q + 5462) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 16388 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 32776) (w := 34992 * q + 16388) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 8194 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 16388) (w := 17496 * q + 8194) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 4097 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 8194) (w := 8748 * q + 4097) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 12292 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 4097) (w := 4374 * q + 2048) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 6146 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 12292) (w := 13122 * q + 6146) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3073 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6146) (w := 6561 * q + 3073) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4091 (n : ℕ) (h : n % 8192 = 4091) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4091 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4091 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 12274 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4091) (w := 4096 * q + 2045) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 6137 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 12274) (w := 12288 * q + 6137) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 18412 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6137) (w := 6144 * q + 3068) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 9206 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 18412) (w := 18432 * q + 9206) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 4603 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 9206) (w := 9216 * q + 4603) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 13810 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 4603) (w := 4608 * q + 2301) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 6905 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 13810) (w := 13824 * q + 6905) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 20716 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 6905) (w := 6912 * q + 3452) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 10358 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 20716) (w := 20736 * q + 10358) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 5179 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 10358) (w := 10368 * q + 5179) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 15538 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 5179) (w := 5184 * q + 2589) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 7769 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 15538) (w := 15552 * q + 7769) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 23308 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 7769) (w := 7776 * q + 3884) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 11654 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 23308) (w := 23328 * q + 11654) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 5827 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 11654) (w := 11664 * q + 5827) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 17482 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 5827) (w := 5832 * q + 2913) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 8741 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 17482) (w := 17496 * q + 8741) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 26224 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 8741) (w := 8748 * q + 4370) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 13112 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 26224) (w := 26244 * q + 13112) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 6556 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 13112) (w := 13122 * q + 6556) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3278 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6556) (w := 6561 * q + 3278) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4251 (n : ℕ) (h : n % 8192 = 4251) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4251 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4251 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 12754 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4251) (w := 4096 * q + 2125) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 6377 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 12754) (w := 12288 * q + 6377) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 19132 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6377) (w := 6144 * q + 3188) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 9566 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 19132) (w := 18432 * q + 9566) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 4783 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 9566) (w := 9216 * q + 4783) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 14350 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 4783) (w := 4608 * q + 2391) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 7175 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 14350) (w := 13824 * q + 7175) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 21526 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 7175) (w := 6912 * q + 3587) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 10763 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 21526) (w := 20736 * q + 10763) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 32290 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 10763) (w := 10368 * q + 5381) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 16145 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 32290) (w := 31104 * q + 16145) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 48436 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 16145) (w := 15552 * q + 8072) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 24218 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 48436) (w := 46656 * q + 24218) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 12109 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 24218) (w := 23328 * q + 12109) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 36328 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 12109) (w := 11664 * q + 6054) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 18164 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 36328) (w := 34992 * q + 18164) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 9082 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 18164) (w := 17496 * q + 9082) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 4541 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 9082) (w := 8748 * q + 4541) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 13624 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 4541) (w := 4374 * q + 2270) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 6812 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 13624) (w := 13122 * q + 6812) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3406 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 6812) (w := 6561 * q + 3406) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4507 (n : ℕ) (h : n % 8192 = 4507) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4507 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4507 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 13522 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4507) (w := 4096 * q + 2253) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 6761 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 13522) (w := 12288 * q + 6761) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 20284 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 6761) (w := 6144 * q + 3380) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 10142 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 20284) (w := 18432 * q + 10142) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 5071 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 10142) (w := 9216 * q + 5071) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 15214 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 5071) (w := 4608 * q + 2535) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 7607 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 15214) (w := 13824 * q + 7607) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 22822 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 7607) (w := 6912 * q + 3803) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 11411 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 22822) (w := 20736 * q + 11411) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 34234 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 11411) (w := 10368 * q + 5705) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 17117 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 34234) (w := 31104 * q + 17117) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 51352 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 17117) (w := 15552 * q + 8558) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 25676 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 51352) (w := 46656 * q + 25676) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 12838 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 25676) (w := 23328 * q + 12838) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 6419 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 12838) (w := 11664 * q + 6419) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 19258 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 6419) (w := 5832 * q + 3209) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 9629 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 19258) (w := 17496 * q + 9629) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 28888 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 9629) (w := 8748 * q + 4814) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 14444 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 28888) (w := 26244 * q + 14444) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 7222 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 14444) (w := 13122 * q + 7222) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3611 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 7222) (w := 6561 * q + 3611) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4859 (n : ℕ) (h : n % 8192 = 4859) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4859 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4859 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 14578 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4859) (w := 4096 * q + 2429) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 7289 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 14578) (w := 12288 * q + 7289) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 21868 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 7289) (w := 6144 * q + 3644) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 10934 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 21868) (w := 18432 * q + 10934) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 5467 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 10934) (w := 9216 * q + 5467) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 16402 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 5467) (w := 4608 * q + 2733) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 8201 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 16402) (w := 13824 * q + 8201) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 24604 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 8201) (w := 6912 * q + 4100) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 12302 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 24604) (w := 20736 * q + 12302) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 6151 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 12302) (w := 10368 * q + 6151) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 18454 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 6151) (w := 5184 * q + 3075) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 9227 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 18454) (w := 15552 * q + 9227) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 27682 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 9227) (w := 7776 * q + 4613) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 13841 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 27682) (w := 23328 * q + 13841) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 41524 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 13841) (w := 11664 * q + 6920) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 20762 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 41524) (w := 34992 * q + 20762) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 10381 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 20762) (w := 17496 * q + 10381) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 31144 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 10381) (w := 8748 * q + 5190) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 15572 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 31144) (w := 26244 * q + 15572) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 7786 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 15572) (w := 13122 * q + 7786) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3893 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 7786) (w := 6561 * q + 3893) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_4955 (n : ℕ) (h : n % 8192 = 4955) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 4955 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 4955 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 14866 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 4955) (w := 4096 * q + 2477) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 7433 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 14866) (w := 12288 * q + 7433) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 22300 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 7433) (w := 6144 * q + 3716) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 11150 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 22300) (w := 18432 * q + 11150) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 5575 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 11150) (w := 9216 * q + 5575) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 16726 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 5575) (w := 4608 * q + 2787) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 8363 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 16726) (w := 13824 * q + 8363) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 25090 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 8363) (w := 6912 * q + 4181) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 12545 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 25090) (w := 20736 * q + 12545) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 37636 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 12545) (w := 10368 * q + 6272) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 18818 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 37636) (w := 31104 * q + 18818) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 9409 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 18818) (w := 15552 * q + 9409) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 28228 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 9409) (w := 7776 * q + 4704) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 14114 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 28228) (w := 23328 * q + 14114) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 7057 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 14114) (w := 11664 * q + 7057) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 21172 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 7057) (w := 5832 * q + 3528) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 10586 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 21172) (w := 17496 * q + 10586) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 5293 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 10586) (w := 8748 * q + 5293) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 15880 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 5293) (w := 4374 * q + 2646) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 7940 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 15880) (w := 13122 * q + 7940) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 3970 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 7940) (w := 6561 * q + 3970) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5275 (n : ℕ) (h : n % 8192 = 5275) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5275 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5275 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 15826 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5275) (w := 4096 * q + 2637) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 7913 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 15826) (w := 12288 * q + 7913) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 23740 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 7913) (w := 6144 * q + 3956) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 11870 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 23740) (w := 18432 * q + 11870) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 5935 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 11870) (w := 9216 * q + 5935) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 17806 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 5935) (w := 4608 * q + 2967) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 8903 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 17806) (w := 13824 * q + 8903) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 26710 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 8903) (w := 6912 * q + 4451) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 13355 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 26710) (w := 20736 * q + 13355) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 40066 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 13355) (w := 10368 * q + 6677) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 20033 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 40066) (w := 31104 * q + 20033) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 60100 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 20033) (w := 15552 * q + 10016) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 30050 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 60100) (w := 46656 * q + 30050) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 15025 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 30050) (w := 23328 * q + 15025) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 45076 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 15025) (w := 11664 * q + 7512) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 22538 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 45076) (w := 34992 * q + 22538) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 11269 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 22538) (w := 17496 * q + 11269) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 33808 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 11269) (w := 8748 * q + 5634) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 16904 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 33808) (w := 26244 * q + 16904) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 8452 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 16904) (w := 13122 * q + 8452) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4226 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8452) (w := 6561 * q + 4226) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5371 (n : ℕ) (h : n % 8192 = 5371) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5371 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5371 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 16114 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5371) (w := 4096 * q + 2685) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 8057 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 16114) (w := 12288 * q + 8057) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 24172 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8057) (w := 6144 * q + 4028) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 12086 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 24172) (w := 18432 * q + 12086) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 6043 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 12086) (w := 9216 * q + 6043) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 18130 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 6043) (w := 4608 * q + 3021) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 9065 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 18130) (w := 13824 * q + 9065) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 27196 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 9065) (w := 6912 * q + 4532) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 13598 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 27196) (w := 20736 * q + 13598) (by ring)]
    have e10 : collatzStep^[10] n = 10368 * q + 6799 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sE (v := 20736 * q + 13598) (w := 10368 * q + 6799) (by ring)]
    have e11 : collatzStep^[11] n = 31104 * q + 20398 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sO (v := 10368 * q + 6799) (w := 5184 * q + 3399) (by ring)]; ring
    have e12 : collatzStep^[12] n = 15552 * q + 10199 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 20398) (w := 15552 * q + 10199) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 30598 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 10199) (w := 7776 * q + 5099) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 15299 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 30598) (w := 23328 * q + 15299) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 45898 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 15299) (w := 11664 * q + 7649) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 22949 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 45898) (w := 34992 * q + 22949) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 68848 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 22949) (w := 17496 * q + 11474) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 34424 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 68848) (w := 52488 * q + 34424) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 17212 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 34424) (w := 26244 * q + 17212) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 8606 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 17212) (w := 13122 * q + 8606) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4303 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 8606) (w := 6561 * q + 4303) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5723 (n : ℕ) (h : n % 8192 = 5723) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5723 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5723 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 17170 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5723) (w := 4096 * q + 2861) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 8585 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 17170) (w := 12288 * q + 8585) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 25756 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8585) (w := 6144 * q + 4292) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 12878 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 25756) (w := 18432 * q + 12878) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 6439 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 12878) (w := 9216 * q + 6439) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 19318 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 6439) (w := 4608 * q + 3219) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 9659 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 19318) (w := 13824 * q + 9659) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 28978 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 9659) (w := 6912 * q + 4829) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 14489 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 28978) (w := 20736 * q + 14489) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 43468 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 14489) (w := 10368 * q + 7244) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 21734 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 43468) (w := 31104 * q + 21734) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 10867 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 21734) (w := 15552 * q + 10867) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 32602 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 10867) (w := 7776 * q + 5433) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 16301 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 32602) (w := 23328 * q + 16301) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 48904 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 16301) (w := 11664 * q + 8150) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 24452 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 48904) (w := 34992 * q + 24452) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 12226 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 24452) (w := 17496 * q + 12226) (by ring)]
    have e18 : collatzStep^[18] n = 8748 * q + 6113 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 17496 * q + 12226) (w := 8748 * q + 6113) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 18340 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sO (v := 8748 * q + 6113) (w := 4374 * q + 3056) (by ring)]; ring
    have e20 : collatzStep^[20] n = 13122 * q + 9170 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 18340) (w := 13122 * q + 9170) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4585 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 9170) (w := 6561 * q + 4585) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5787 (n : ℕ) (h : n % 8192 = 5787) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5787 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5787 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 17362 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5787) (w := 4096 * q + 2893) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 8681 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 17362) (w := 12288 * q + 8681) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 26044 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8681) (w := 6144 * q + 4340) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 13022 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 26044) (w := 18432 * q + 13022) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 6511 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 13022) (w := 9216 * q + 6511) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 19534 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 6511) (w := 4608 * q + 3255) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 9767 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 19534) (w := 13824 * q + 9767) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 29302 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 9767) (w := 6912 * q + 4883) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 14651 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 29302) (w := 20736 * q + 14651) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 43954 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 14651) (w := 10368 * q + 7325) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 21977 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 43954) (w := 31104 * q + 21977) (by ring)]
    have e12 : collatzStep^[12] n = 93312 * q + 65932 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sO (v := 31104 * q + 21977) (w := 15552 * q + 10988) (by ring)]; ring
    have e13 : collatzStep^[13] n = 46656 * q + 32966 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sE (v := 93312 * q + 65932) (w := 46656 * q + 32966) (by ring)]
    have e14 : collatzStep^[14] n = 23328 * q + 16483 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 32966) (w := 23328 * q + 16483) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 49450 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 16483) (w := 11664 * q + 8241) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 24725 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 49450) (w := 34992 * q + 24725) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 74176 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 24725) (w := 17496 * q + 12362) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 37088 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 74176) (w := 52488 * q + 37088) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 18544 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 37088) (w := 26244 * q + 18544) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 9272 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 18544) (w := 13122 * q + 9272) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4636 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 9272) (w := 6561 * q + 4636) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_5979 (n : ℕ) (h : n % 8192 = 5979) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 5979 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 5979 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 17938 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 5979) (w := 4096 * q + 2989) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 8969 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 17938) (w := 12288 * q + 8969) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 26908 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 8969) (w := 6144 * q + 4484) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 13454 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 26908) (w := 18432 * q + 13454) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 6727 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 13454) (w := 9216 * q + 6727) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 20182 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 6727) (w := 4608 * q + 3363) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 10091 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 20182) (w := 13824 * q + 10091) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 30274 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 10091) (w := 6912 * q + 5045) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 15137 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 30274) (w := 20736 * q + 15137) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 45412 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 15137) (w := 10368 * q + 7568) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 22706 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 45412) (w := 31104 * q + 22706) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 11353 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 22706) (w := 15552 * q + 11353) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 34060 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 11353) (w := 7776 * q + 5676) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 17030 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 34060) (w := 23328 * q + 17030) (by ring)]
    have e15 : collatzStep^[15] n = 11664 * q + 8515 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sE (v := 23328 * q + 17030) (w := 11664 * q + 8515) (by ring)]
    have e16 : collatzStep^[16] n = 34992 * q + 25546 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sO (v := 11664 * q + 8515) (w := 5832 * q + 4257) (by ring)]; ring
    have e17 : collatzStep^[17] n = 17496 * q + 12773 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 25546) (w := 17496 * q + 12773) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 38320 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 12773) (w := 8748 * q + 6386) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 19160 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 38320) (w := 26244 * q + 19160) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 9580 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 19160) (w := 13122 * q + 9580) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 4790 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 9580) (w := 6561 * q + 4790) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_6747 (n : ℕ) (h : n % 8192 = 6747) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 6747 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 6747 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 20242 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 6747) (w := 4096 * q + 3373) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 10121 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 20242) (w := 12288 * q + 10121) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 30364 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 10121) (w := 6144 * q + 5060) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 15182 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 30364) (w := 18432 * q + 15182) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 7591 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 15182) (w := 9216 * q + 7591) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 22774 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 7591) (w := 4608 * q + 3795) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 11387 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 22774) (w := 13824 * q + 11387) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 34162 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 11387) (w := 6912 * q + 5693) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 17081 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 34162) (w := 20736 * q + 17081) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 51244 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 17081) (w := 10368 * q + 8540) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 25622 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 51244) (w := 31104 * q + 25622) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 12811 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 25622) (w := 15552 * q + 12811) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 38434 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 12811) (w := 7776 * q + 6405) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 19217 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 38434) (w := 23328 * q + 19217) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 57652 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 19217) (w := 11664 * q + 9608) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 28826 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 57652) (w := 34992 * q + 28826) (by ring)]
    have e17 : collatzStep^[17] n = 17496 * q + 14413 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sE (v := 34992 * q + 28826) (w := 17496 * q + 14413) (by ring)]
    have e18 : collatzStep^[18] n = 52488 * q + 43240 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sO (v := 17496 * q + 14413) (w := 8748 * q + 7206) (by ring)]; ring
    have e19 : collatzStep^[19] n = 26244 * q + 21620 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 43240) (w := 26244 * q + 21620) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 10810 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 21620) (w := 13122 * q + 10810) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5405 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 10810) (w := 6561 * q + 5405) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
lemma OMA.Ccol.d13_7259 (n : ℕ) (h : n % 8192 = 7259) :
    ∃ k : ℕ, collatzStep^[k] n < n := by
  obtain ⟨q, hq⟩ : ∃ q, n = 8192 * q + 7259 := ⟨n / 8192, by omega⟩
  · have e0 : collatzStep^[0] n = 8192 * q + 7259 := by simp only [Function.iterate_zero, id_eq]; omega
    have e1 : collatzStep^[1] n = 24576 * q + 21778 := by
      rw [Function.iterate_succ_apply', e0, OMA.Ccol.sO (v := 8192 * q + 7259) (w := 4096 * q + 3629) (by ring)]; ring
    have e2 : collatzStep^[2] n = 12288 * q + 10889 := by
      rw [Function.iterate_succ_apply', e1, OMA.Ccol.sE (v := 24576 * q + 21778) (w := 12288 * q + 10889) (by ring)]
    have e3 : collatzStep^[3] n = 36864 * q + 32668 := by
      rw [Function.iterate_succ_apply', e2, OMA.Ccol.sO (v := 12288 * q + 10889) (w := 6144 * q + 5444) (by ring)]; ring
    have e4 : collatzStep^[4] n = 18432 * q + 16334 := by
      rw [Function.iterate_succ_apply', e3, OMA.Ccol.sE (v := 36864 * q + 32668) (w := 18432 * q + 16334) (by ring)]
    have e5 : collatzStep^[5] n = 9216 * q + 8167 := by
      rw [Function.iterate_succ_apply', e4, OMA.Ccol.sE (v := 18432 * q + 16334) (w := 9216 * q + 8167) (by ring)]
    have e6 : collatzStep^[6] n = 27648 * q + 24502 := by
      rw [Function.iterate_succ_apply', e5, OMA.Ccol.sO (v := 9216 * q + 8167) (w := 4608 * q + 4083) (by ring)]; ring
    have e7 : collatzStep^[7] n = 13824 * q + 12251 := by
      rw [Function.iterate_succ_apply', e6, OMA.Ccol.sE (v := 27648 * q + 24502) (w := 13824 * q + 12251) (by ring)]
    have e8 : collatzStep^[8] n = 41472 * q + 36754 := by
      rw [Function.iterate_succ_apply', e7, OMA.Ccol.sO (v := 13824 * q + 12251) (w := 6912 * q + 6125) (by ring)]; ring
    have e9 : collatzStep^[9] n = 20736 * q + 18377 := by
      rw [Function.iterate_succ_apply', e8, OMA.Ccol.sE (v := 41472 * q + 36754) (w := 20736 * q + 18377) (by ring)]
    have e10 : collatzStep^[10] n = 62208 * q + 55132 := by
      rw [Function.iterate_succ_apply', e9, OMA.Ccol.sO (v := 20736 * q + 18377) (w := 10368 * q + 9188) (by ring)]; ring
    have e11 : collatzStep^[11] n = 31104 * q + 27566 := by
      rw [Function.iterate_succ_apply', e10, OMA.Ccol.sE (v := 62208 * q + 55132) (w := 31104 * q + 27566) (by ring)]
    have e12 : collatzStep^[12] n = 15552 * q + 13783 := by
      rw [Function.iterate_succ_apply', e11, OMA.Ccol.sE (v := 31104 * q + 27566) (w := 15552 * q + 13783) (by ring)]
    have e13 : collatzStep^[13] n = 46656 * q + 41350 := by
      rw [Function.iterate_succ_apply', e12, OMA.Ccol.sO (v := 15552 * q + 13783) (w := 7776 * q + 6891) (by ring)]; ring
    have e14 : collatzStep^[14] n = 23328 * q + 20675 := by
      rw [Function.iterate_succ_apply', e13, OMA.Ccol.sE (v := 46656 * q + 41350) (w := 23328 * q + 20675) (by ring)]
    have e15 : collatzStep^[15] n = 69984 * q + 62026 := by
      rw [Function.iterate_succ_apply', e14, OMA.Ccol.sO (v := 23328 * q + 20675) (w := 11664 * q + 10337) (by ring)]; ring
    have e16 : collatzStep^[16] n = 34992 * q + 31013 := by
      rw [Function.iterate_succ_apply', e15, OMA.Ccol.sE (v := 69984 * q + 62026) (w := 34992 * q + 31013) (by ring)]
    have e17 : collatzStep^[17] n = 104976 * q + 93040 := by
      rw [Function.iterate_succ_apply', e16, OMA.Ccol.sO (v := 34992 * q + 31013) (w := 17496 * q + 15506) (by ring)]; ring
    have e18 : collatzStep^[18] n = 52488 * q + 46520 := by
      rw [Function.iterate_succ_apply', e17, OMA.Ccol.sE (v := 104976 * q + 93040) (w := 52488 * q + 46520) (by ring)]
    have e19 : collatzStep^[19] n = 26244 * q + 23260 := by
      rw [Function.iterate_succ_apply', e18, OMA.Ccol.sE (v := 52488 * q + 46520) (w := 26244 * q + 23260) (by ring)]
    have e20 : collatzStep^[20] n = 13122 * q + 11630 := by
      rw [Function.iterate_succ_apply', e19, OMA.Ccol.sE (v := 26244 * q + 23260) (w := 13122 * q + 11630) (by ring)]
    have e21 : collatzStep^[21] n = 6561 * q + 5815 := by
      rw [Function.iterate_succ_apply', e20, OMA.Ccol.sE (v := 13122 * q + 11630) (w := 6561 * q + 5815) (by ring)]
    exact ⟨21, by rw [e21]; omega⟩
set_option maxRecDepth 100000 in
theorem OMA.solution : OMA.R_oeis_a006370_R1_H3_R1.H1 := by
  intro n _ hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d13_539 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d12_1019 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d12_1435 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d13_1563 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d12_1787 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d13_2075 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d12_2203 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d13_2331 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d12_2587 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d12_2907 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d13_3067 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d13_3483 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d12_3675 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d13_3835 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d13_4091 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d13_4251 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d13_4507 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d13_4859 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d13_4955 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d12_1019 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d13_5275 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d13_5371 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d12_1435 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d13_5723 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d13_5787 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d12_1787 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d13_5979 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d12_2203 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d12_2587 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d13_6747 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d12_2907 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d13_7259 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d10_347 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d10_507 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d12_3675 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_123 n (by omega)
  · exact OMA.Ccol.d10_923 n (by omega)
  · exact OMA.Ccol.d7_59 n (by omega)
  · exact OMA.Ccol.d8_219 n (by omega)
