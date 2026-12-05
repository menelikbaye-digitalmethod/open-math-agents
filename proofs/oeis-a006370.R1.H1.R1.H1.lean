import OMAReductions.R_oeis_a006370_R1_H1_R1
import Mathlib

-- Step oeis-a006370.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a006370.R1.H1.R1
-- Credit: @EtienneLefranc

/-!
Uniform Collatz descent on the 185 residue classes modulo 8192 isolated by the
reduction as having a stopping time short enough for a symbolic certificate.
Each lemma tracks n = 8192 * t + r through a fixed chain of 3n+1 and n/2 steps
until the iterate is below n for every t (including t = 0).
-/

namespace OMA.Step_oeis_a006370_R1_H1_R1_H1

open OMA.S_oeis_a006370

lemma s_val (y v : ℕ) (h : (y % 2 = 0 ∧ 2 * v = y) ∨ (y % 2 = 1 ∧ v = 3 * y + 1)) :
    collatzStep y = v := by
  unfold collatzStep
  by_cases hE : Even y
  · rw [if_pos hE]
    have : y % 2 = 0 := Nat.even_iff.mp hE
    omega
  · rw [if_neg hE]
    have : y % 2 = 1 := Nat.not_even_iff.mp hE
    omega

lemma desc_7 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7) < 8192 * t + 7 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7) (24576 * t + 22) (by omega),
    s_val (24576 * t + 22) (12288 * t + 11) (by omega),
    s_val (12288 * t + 11) (36864 * t + 34) (by omega),
    s_val (36864 * t + 34) (18432 * t + 17) (by omega),
    s_val (18432 * t + 17) (55296 * t + 52) (by omega),
    s_val (55296 * t + 52) (27648 * t + 26) (by omega),
    s_val (27648 * t + 26) (13824 * t + 13) (by omega),
    s_val (13824 * t + 13) (41472 * t + 40) (by omega),
    s_val (41472 * t + 40) (20736 * t + 20) (by omega),
    s_val (20736 * t + 20) (10368 * t + 10) (by omega),
    s_val (10368 * t + 10) (5184 * t + 5) (by omega)]
  omega
lemma desc_39 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 39) < 8192 * t + 39 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 39) (24576 * t + 118) (by omega),
    s_val (24576 * t + 118) (12288 * t + 59) (by omega),
    s_val (12288 * t + 59) (36864 * t + 178) (by omega),
    s_val (36864 * t + 178) (18432 * t + 89) (by omega),
    s_val (18432 * t + 89) (55296 * t + 268) (by omega),
    s_val (55296 * t + 268) (27648 * t + 134) (by omega),
    s_val (27648 * t + 134) (13824 * t + 67) (by omega),
    s_val (13824 * t + 67) (41472 * t + 202) (by omega),
    s_val (41472 * t + 202) (20736 * t + 101) (by omega),
    s_val (20736 * t + 101) (62208 * t + 304) (by omega),
    s_val (62208 * t + 304) (31104 * t + 152) (by omega),
    s_val (31104 * t + 152) (15552 * t + 76) (by omega),
    s_val (15552 * t + 76) (7776 * t + 38) (by omega)]
  omega
lemma desc_135 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 135) < 8192 * t + 135 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 135) (24576 * t + 406) (by omega),
    s_val (24576 * t + 406) (12288 * t + 203) (by omega),
    s_val (12288 * t + 203) (36864 * t + 610) (by omega),
    s_val (36864 * t + 610) (18432 * t + 305) (by omega),
    s_val (18432 * t + 305) (55296 * t + 916) (by omega),
    s_val (55296 * t + 916) (27648 * t + 458) (by omega),
    s_val (27648 * t + 458) (13824 * t + 229) (by omega),
    s_val (13824 * t + 229) (41472 * t + 688) (by omega),
    s_val (41472 * t + 688) (20736 * t + 344) (by omega),
    s_val (20736 * t + 344) (10368 * t + 172) (by omega),
    s_val (10368 * t + 172) (5184 * t + 86) (by omega)]
  omega
lemma desc_199 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 199) < 8192 * t + 199 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 199) (24576 * t + 598) (by omega),
    s_val (24576 * t + 598) (12288 * t + 299) (by omega),
    s_val (12288 * t + 299) (36864 * t + 898) (by omega),
    s_val (36864 * t + 898) (18432 * t + 449) (by omega),
    s_val (18432 * t + 449) (55296 * t + 1348) (by omega),
    s_val (55296 * t + 1348) (27648 * t + 674) (by omega),
    s_val (27648 * t + 674) (13824 * t + 337) (by omega),
    s_val (13824 * t + 337) (41472 * t + 1012) (by omega),
    s_val (41472 * t + 1012) (20736 * t + 506) (by omega),
    s_val (20736 * t + 506) (10368 * t + 253) (by omega),
    s_val (10368 * t + 253) (31104 * t + 760) (by omega),
    s_val (31104 * t + 760) (15552 * t + 380) (by omega),
    s_val (15552 * t + 380) (7776 * t + 190) (by omega)]
  omega
lemma desc_231 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 231) < 8192 * t + 231 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 231) (24576 * t + 694) (by omega),
    s_val (24576 * t + 694) (12288 * t + 347) (by omega),
    s_val (12288 * t + 347) (36864 * t + 1042) (by omega),
    s_val (36864 * t + 1042) (18432 * t + 521) (by omega),
    s_val (18432 * t + 521) (55296 * t + 1564) (by omega),
    s_val (55296 * t + 1564) (27648 * t + 782) (by omega),
    s_val (27648 * t + 782) (13824 * t + 391) (by omega),
    s_val (13824 * t + 391) (41472 * t + 1174) (by omega),
    s_val (41472 * t + 1174) (20736 * t + 587) (by omega),
    s_val (20736 * t + 587) (62208 * t + 1762) (by omega),
    s_val (62208 * t + 1762) (31104 * t + 881) (by omega),
    s_val (31104 * t + 881) (93312 * t + 2644) (by omega),
    s_val (93312 * t + 2644) (46656 * t + 1322) (by omega),
    s_val (46656 * t + 1322) (23328 * t + 661) (by omega),
    s_val (23328 * t + 661) (69984 * t + 1984) (by omega),
    s_val (69984 * t + 1984) (34992 * t + 992) (by omega),
    s_val (34992 * t + 992) (17496 * t + 496) (by omega),
    s_val (17496 * t + 496) (8748 * t + 248) (by omega),
    s_val (8748 * t + 248) (4374 * t + 124) (by omega)]
  omega
lemma desc_263 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 263) < 8192 * t + 263 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 263) (24576 * t + 790) (by omega),
    s_val (24576 * t + 790) (12288 * t + 395) (by omega),
    s_val (12288 * t + 395) (36864 * t + 1186) (by omega),
    s_val (36864 * t + 1186) (18432 * t + 593) (by omega),
    s_val (18432 * t + 593) (55296 * t + 1780) (by omega),
    s_val (55296 * t + 1780) (27648 * t + 890) (by omega),
    s_val (27648 * t + 890) (13824 * t + 445) (by omega),
    s_val (13824 * t + 445) (41472 * t + 1336) (by omega),
    s_val (41472 * t + 1336) (20736 * t + 668) (by omega),
    s_val (20736 * t + 668) (10368 * t + 334) (by omega),
    s_val (10368 * t + 334) (5184 * t + 167) (by omega)]
  omega
lemma desc_295 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 295) < 8192 * t + 295 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 295) (24576 * t + 886) (by omega),
    s_val (24576 * t + 886) (12288 * t + 443) (by omega),
    s_val (12288 * t + 443) (36864 * t + 1330) (by omega),
    s_val (36864 * t + 1330) (18432 * t + 665) (by omega),
    s_val (18432 * t + 665) (55296 * t + 1996) (by omega),
    s_val (55296 * t + 1996) (27648 * t + 998) (by omega),
    s_val (27648 * t + 998) (13824 * t + 499) (by omega),
    s_val (13824 * t + 499) (41472 * t + 1498) (by omega),
    s_val (41472 * t + 1498) (20736 * t + 749) (by omega),
    s_val (20736 * t + 749) (62208 * t + 2248) (by omega),
    s_val (62208 * t + 2248) (31104 * t + 1124) (by omega),
    s_val (31104 * t + 1124) (15552 * t + 562) (by omega),
    s_val (15552 * t + 562) (7776 * t + 281) (by omega)]
  omega
lemma desc_391 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 391) < 8192 * t + 391 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 391) (24576 * t + 1174) (by omega),
    s_val (24576 * t + 1174) (12288 * t + 587) (by omega),
    s_val (12288 * t + 587) (36864 * t + 1762) (by omega),
    s_val (36864 * t + 1762) (18432 * t + 881) (by omega),
    s_val (18432 * t + 881) (55296 * t + 2644) (by omega),
    s_val (55296 * t + 2644) (27648 * t + 1322) (by omega),
    s_val (27648 * t + 1322) (13824 * t + 661) (by omega),
    s_val (13824 * t + 661) (41472 * t + 1984) (by omega),
    s_val (41472 * t + 1984) (20736 * t + 992) (by omega),
    s_val (20736 * t + 992) (10368 * t + 496) (by omega),
    s_val (10368 * t + 496) (5184 * t + 248) (by omega)]
  omega
lemma desc_423 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 423) < 8192 * t + 423 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 423) (24576 * t + 1270) (by omega),
    s_val (24576 * t + 1270) (12288 * t + 635) (by omega),
    s_val (12288 * t + 635) (36864 * t + 1906) (by omega),
    s_val (36864 * t + 1906) (18432 * t + 953) (by omega),
    s_val (18432 * t + 953) (55296 * t + 2860) (by omega),
    s_val (55296 * t + 2860) (27648 * t + 1430) (by omega),
    s_val (27648 * t + 1430) (13824 * t + 715) (by omega),
    s_val (13824 * t + 715) (41472 * t + 2146) (by omega),
    s_val (41472 * t + 2146) (20736 * t + 1073) (by omega),
    s_val (20736 * t + 1073) (62208 * t + 3220) (by omega),
    s_val (62208 * t + 3220) (31104 * t + 1610) (by omega),
    s_val (31104 * t + 1610) (15552 * t + 805) (by omega),
    s_val (15552 * t + 805) (46656 * t + 2416) (by omega),
    s_val (46656 * t + 2416) (23328 * t + 1208) (by omega),
    s_val (23328 * t + 1208) (11664 * t + 604) (by omega),
    s_val (11664 * t + 604) (5832 * t + 302) (by omega)]
  omega
lemma desc_455 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 455) < 8192 * t + 455 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 455) (24576 * t + 1366) (by omega),
    s_val (24576 * t + 1366) (12288 * t + 683) (by omega),
    s_val (12288 * t + 683) (36864 * t + 2050) (by omega),
    s_val (36864 * t + 2050) (18432 * t + 1025) (by omega),
    s_val (18432 * t + 1025) (55296 * t + 3076) (by omega),
    s_val (55296 * t + 3076) (27648 * t + 1538) (by omega),
    s_val (27648 * t + 1538) (13824 * t + 769) (by omega),
    s_val (13824 * t + 769) (41472 * t + 2308) (by omega),
    s_val (41472 * t + 2308) (20736 * t + 1154) (by omega),
    s_val (20736 * t + 1154) (10368 * t + 577) (by omega),
    s_val (10368 * t + 577) (31104 * t + 1732) (by omega),
    s_val (31104 * t + 1732) (15552 * t + 866) (by omega),
    s_val (15552 * t + 866) (7776 * t + 433) (by omega)]
  omega
lemma desc_519 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 519) < 8192 * t + 519 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 519) (24576 * t + 1558) (by omega),
    s_val (24576 * t + 1558) (12288 * t + 779) (by omega),
    s_val (12288 * t + 779) (36864 * t + 2338) (by omega),
    s_val (36864 * t + 2338) (18432 * t + 1169) (by omega),
    s_val (18432 * t + 1169) (55296 * t + 3508) (by omega),
    s_val (55296 * t + 3508) (27648 * t + 1754) (by omega),
    s_val (27648 * t + 1754) (13824 * t + 877) (by omega),
    s_val (13824 * t + 877) (41472 * t + 2632) (by omega),
    s_val (41472 * t + 2632) (20736 * t + 1316) (by omega),
    s_val (20736 * t + 1316) (10368 * t + 658) (by omega),
    s_val (10368 * t + 658) (5184 * t + 329) (by omega)]
  omega
lemma desc_551 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 551) < 8192 * t + 551 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 551) (24576 * t + 1654) (by omega),
    s_val (24576 * t + 1654) (12288 * t + 827) (by omega),
    s_val (12288 * t + 827) (36864 * t + 2482) (by omega),
    s_val (36864 * t + 2482) (18432 * t + 1241) (by omega),
    s_val (18432 * t + 1241) (55296 * t + 3724) (by omega),
    s_val (55296 * t + 3724) (27648 * t + 1862) (by omega),
    s_val (27648 * t + 1862) (13824 * t + 931) (by omega),
    s_val (13824 * t + 931) (41472 * t + 2794) (by omega),
    s_val (41472 * t + 2794) (20736 * t + 1397) (by omega),
    s_val (20736 * t + 1397) (62208 * t + 4192) (by omega),
    s_val (62208 * t + 4192) (31104 * t + 2096) (by omega),
    s_val (31104 * t + 2096) (15552 * t + 1048) (by omega),
    s_val (15552 * t + 1048) (7776 * t + 524) (by omega)]
  omega
lemma desc_583 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 583) < 8192 * t + 583 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 583) (24576 * t + 1750) (by omega),
    s_val (24576 * t + 1750) (12288 * t + 875) (by omega),
    s_val (12288 * t + 875) (36864 * t + 2626) (by omega),
    s_val (36864 * t + 2626) (18432 * t + 1313) (by omega),
    s_val (18432 * t + 1313) (55296 * t + 3940) (by omega),
    s_val (55296 * t + 3940) (27648 * t + 1970) (by omega),
    s_val (27648 * t + 1970) (13824 * t + 985) (by omega),
    s_val (13824 * t + 985) (41472 * t + 2956) (by omega),
    s_val (41472 * t + 2956) (20736 * t + 1478) (by omega),
    s_val (20736 * t + 1478) (10368 * t + 739) (by omega),
    s_val (10368 * t + 739) (31104 * t + 2218) (by omega),
    s_val (31104 * t + 2218) (15552 * t + 1109) (by omega),
    s_val (15552 * t + 1109) (46656 * t + 3328) (by omega),
    s_val (46656 * t + 3328) (23328 * t + 1664) (by omega),
    s_val (23328 * t + 1664) (11664 * t + 832) (by omega),
    s_val (11664 * t + 832) (5832 * t + 416) (by omega)]
  omega
lemma desc_615 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 615) < 8192 * t + 615 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 615) (24576 * t + 1846) (by omega),
    s_val (24576 * t + 1846) (12288 * t + 923) (by omega),
    s_val (12288 * t + 923) (36864 * t + 2770) (by omega),
    s_val (36864 * t + 2770) (18432 * t + 1385) (by omega),
    s_val (18432 * t + 1385) (55296 * t + 4156) (by omega),
    s_val (55296 * t + 4156) (27648 * t + 2078) (by omega),
    s_val (27648 * t + 2078) (13824 * t + 1039) (by omega),
    s_val (13824 * t + 1039) (41472 * t + 3118) (by omega),
    s_val (41472 * t + 3118) (20736 * t + 1559) (by omega),
    s_val (20736 * t + 1559) (62208 * t + 4678) (by omega),
    s_val (62208 * t + 4678) (31104 * t + 2339) (by omega),
    s_val (31104 * t + 2339) (93312 * t + 7018) (by omega),
    s_val (93312 * t + 7018) (46656 * t + 3509) (by omega),
    s_val (46656 * t + 3509) (139968 * t + 10528) (by omega),
    s_val (139968 * t + 10528) (69984 * t + 5264) (by omega),
    s_val (69984 * t + 5264) (34992 * t + 2632) (by omega),
    s_val (34992 * t + 2632) (17496 * t + 1316) (by omega),
    s_val (17496 * t + 1316) (8748 * t + 658) (by omega),
    s_val (8748 * t + 658) (4374 * t + 329) (by omega)]
  omega
lemma desc_647 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 647) < 8192 * t + 647 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 647) (24576 * t + 1942) (by omega),
    s_val (24576 * t + 1942) (12288 * t + 971) (by omega),
    s_val (12288 * t + 971) (36864 * t + 2914) (by omega),
    s_val (36864 * t + 2914) (18432 * t + 1457) (by omega),
    s_val (18432 * t + 1457) (55296 * t + 4372) (by omega),
    s_val (55296 * t + 4372) (27648 * t + 2186) (by omega),
    s_val (27648 * t + 2186) (13824 * t + 1093) (by omega),
    s_val (13824 * t + 1093) (41472 * t + 3280) (by omega),
    s_val (41472 * t + 3280) (20736 * t + 1640) (by omega),
    s_val (20736 * t + 1640) (10368 * t + 820) (by omega),
    s_val (10368 * t + 820) (5184 * t + 410) (by omega)]
  omega
lemma desc_679 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 679) < 8192 * t + 679 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 679) (24576 * t + 2038) (by omega),
    s_val (24576 * t + 2038) (12288 * t + 1019) (by omega),
    s_val (12288 * t + 1019) (36864 * t + 3058) (by omega),
    s_val (36864 * t + 3058) (18432 * t + 1529) (by omega),
    s_val (18432 * t + 1529) (55296 * t + 4588) (by omega),
    s_val (55296 * t + 4588) (27648 * t + 2294) (by omega),
    s_val (27648 * t + 2294) (13824 * t + 1147) (by omega),
    s_val (13824 * t + 1147) (41472 * t + 3442) (by omega),
    s_val (41472 * t + 3442) (20736 * t + 1721) (by omega),
    s_val (20736 * t + 1721) (62208 * t + 5164) (by omega),
    s_val (62208 * t + 5164) (31104 * t + 2582) (by omega),
    s_val (31104 * t + 2582) (15552 * t + 1291) (by omega),
    s_val (15552 * t + 1291) (46656 * t + 3874) (by omega),
    s_val (46656 * t + 3874) (23328 * t + 1937) (by omega),
    s_val (23328 * t + 1937) (69984 * t + 5812) (by omega),
    s_val (69984 * t + 5812) (34992 * t + 2906) (by omega),
    s_val (34992 * t + 2906) (17496 * t + 1453) (by omega),
    s_val (17496 * t + 1453) (52488 * t + 4360) (by omega),
    s_val (52488 * t + 4360) (26244 * t + 2180) (by omega),
    s_val (26244 * t + 2180) (13122 * t + 1090) (by omega),
    s_val (13122 * t + 1090) (6561 * t + 545) (by omega)]
  omega
lemma desc_711 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 711) < 8192 * t + 711 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 711) (24576 * t + 2134) (by omega),
    s_val (24576 * t + 2134) (12288 * t + 1067) (by omega),
    s_val (12288 * t + 1067) (36864 * t + 3202) (by omega),
    s_val (36864 * t + 3202) (18432 * t + 1601) (by omega),
    s_val (18432 * t + 1601) (55296 * t + 4804) (by omega),
    s_val (55296 * t + 4804) (27648 * t + 2402) (by omega),
    s_val (27648 * t + 2402) (13824 * t + 1201) (by omega),
    s_val (13824 * t + 1201) (41472 * t + 3604) (by omega),
    s_val (41472 * t + 3604) (20736 * t + 1802) (by omega),
    s_val (20736 * t + 1802) (10368 * t + 901) (by omega),
    s_val (10368 * t + 901) (31104 * t + 2704) (by omega),
    s_val (31104 * t + 2704) (15552 * t + 1352) (by omega),
    s_val (15552 * t + 1352) (7776 * t + 676) (by omega)]
  omega
lemma desc_775 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 775) < 8192 * t + 775 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 775) (24576 * t + 2326) (by omega),
    s_val (24576 * t + 2326) (12288 * t + 1163) (by omega),
    s_val (12288 * t + 1163) (36864 * t + 3490) (by omega),
    s_val (36864 * t + 3490) (18432 * t + 1745) (by omega),
    s_val (18432 * t + 1745) (55296 * t + 5236) (by omega),
    s_val (55296 * t + 5236) (27648 * t + 2618) (by omega),
    s_val (27648 * t + 2618) (13824 * t + 1309) (by omega),
    s_val (13824 * t + 1309) (41472 * t + 3928) (by omega),
    s_val (41472 * t + 3928) (20736 * t + 1964) (by omega),
    s_val (20736 * t + 1964) (10368 * t + 982) (by omega),
    s_val (10368 * t + 982) (5184 * t + 491) (by omega)]
  omega
lemma desc_807 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 807) < 8192 * t + 807 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 807) (24576 * t + 2422) (by omega),
    s_val (24576 * t + 2422) (12288 * t + 1211) (by omega),
    s_val (12288 * t + 1211) (36864 * t + 3634) (by omega),
    s_val (36864 * t + 3634) (18432 * t + 1817) (by omega),
    s_val (18432 * t + 1817) (55296 * t + 5452) (by omega),
    s_val (55296 * t + 5452) (27648 * t + 2726) (by omega),
    s_val (27648 * t + 2726) (13824 * t + 1363) (by omega),
    s_val (13824 * t + 1363) (41472 * t + 4090) (by omega),
    s_val (41472 * t + 4090) (20736 * t + 2045) (by omega),
    s_val (20736 * t + 2045) (62208 * t + 6136) (by omega),
    s_val (62208 * t + 6136) (31104 * t + 3068) (by omega),
    s_val (31104 * t + 3068) (15552 * t + 1534) (by omega),
    s_val (15552 * t + 1534) (7776 * t + 767) (by omega)]
  omega
lemma desc_903 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 903) < 8192 * t + 903 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 903) (24576 * t + 2710) (by omega),
    s_val (24576 * t + 2710) (12288 * t + 1355) (by omega),
    s_val (12288 * t + 1355) (36864 * t + 4066) (by omega),
    s_val (36864 * t + 4066) (18432 * t + 2033) (by omega),
    s_val (18432 * t + 2033) (55296 * t + 6100) (by omega),
    s_val (55296 * t + 6100) (27648 * t + 3050) (by omega),
    s_val (27648 * t + 3050) (13824 * t + 1525) (by omega),
    s_val (13824 * t + 1525) (41472 * t + 4576) (by omega),
    s_val (41472 * t + 4576) (20736 * t + 2288) (by omega),
    s_val (20736 * t + 2288) (10368 * t + 1144) (by omega),
    s_val (10368 * t + 1144) (5184 * t + 572) (by omega)]
  omega
lemma desc_935 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 935) < 8192 * t + 935 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 935) (24576 * t + 2806) (by omega),
    s_val (24576 * t + 2806) (12288 * t + 1403) (by omega),
    s_val (12288 * t + 1403) (36864 * t + 4210) (by omega),
    s_val (36864 * t + 4210) (18432 * t + 2105) (by omega),
    s_val (18432 * t + 2105) (55296 * t + 6316) (by omega),
    s_val (55296 * t + 6316) (27648 * t + 3158) (by omega),
    s_val (27648 * t + 3158) (13824 * t + 1579) (by omega),
    s_val (13824 * t + 1579) (41472 * t + 4738) (by omega),
    s_val (41472 * t + 4738) (20736 * t + 2369) (by omega),
    s_val (20736 * t + 2369) (62208 * t + 7108) (by omega),
    s_val (62208 * t + 7108) (31104 * t + 3554) (by omega),
    s_val (31104 * t + 3554) (15552 * t + 1777) (by omega),
    s_val (15552 * t + 1777) (46656 * t + 5332) (by omega),
    s_val (46656 * t + 5332) (23328 * t + 2666) (by omega),
    s_val (23328 * t + 2666) (11664 * t + 1333) (by omega),
    s_val (11664 * t + 1333) (34992 * t + 4000) (by omega),
    s_val (34992 * t + 4000) (17496 * t + 2000) (by omega),
    s_val (17496 * t + 2000) (8748 * t + 1000) (by omega),
    s_val (8748 * t + 1000) (4374 * t + 500) (by omega)]
  omega
lemma desc_967 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 967) < 8192 * t + 967 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 967) (24576 * t + 2902) (by omega),
    s_val (24576 * t + 2902) (12288 * t + 1451) (by omega),
    s_val (12288 * t + 1451) (36864 * t + 4354) (by omega),
    s_val (36864 * t + 4354) (18432 * t + 2177) (by omega),
    s_val (18432 * t + 2177) (55296 * t + 6532) (by omega),
    s_val (55296 * t + 6532) (27648 * t + 3266) (by omega),
    s_val (27648 * t + 3266) (13824 * t + 1633) (by omega),
    s_val (13824 * t + 1633) (41472 * t + 4900) (by omega),
    s_val (41472 * t + 4900) (20736 * t + 2450) (by omega),
    s_val (20736 * t + 2450) (10368 * t + 1225) (by omega),
    s_val (10368 * t + 1225) (31104 * t + 3676) (by omega),
    s_val (31104 * t + 3676) (15552 * t + 1838) (by omega),
    s_val (15552 * t + 1838) (7776 * t + 919) (by omega)]
  omega
lemma desc_999 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 999) < 8192 * t + 999 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 999) (24576 * t + 2998) (by omega),
    s_val (24576 * t + 2998) (12288 * t + 1499) (by omega),
    s_val (12288 * t + 1499) (36864 * t + 4498) (by omega),
    s_val (36864 * t + 4498) (18432 * t + 2249) (by omega),
    s_val (18432 * t + 2249) (55296 * t + 6748) (by omega),
    s_val (55296 * t + 6748) (27648 * t + 3374) (by omega),
    s_val (27648 * t + 3374) (13824 * t + 1687) (by omega),
    s_val (13824 * t + 1687) (41472 * t + 5062) (by omega),
    s_val (41472 * t + 5062) (20736 * t + 2531) (by omega),
    s_val (20736 * t + 2531) (62208 * t + 7594) (by omega),
    s_val (62208 * t + 7594) (31104 * t + 3797) (by omega),
    s_val (31104 * t + 3797) (93312 * t + 11392) (by omega),
    s_val (93312 * t + 11392) (46656 * t + 5696) (by omega),
    s_val (46656 * t + 5696) (23328 * t + 2848) (by omega),
    s_val (23328 * t + 2848) (11664 * t + 1424) (by omega),
    s_val (11664 * t + 1424) (5832 * t + 712) (by omega)]
  omega
lemma desc_1031 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1031) < 8192 * t + 1031 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1031) (24576 * t + 3094) (by omega),
    s_val (24576 * t + 3094) (12288 * t + 1547) (by omega),
    s_val (12288 * t + 1547) (36864 * t + 4642) (by omega),
    s_val (36864 * t + 4642) (18432 * t + 2321) (by omega),
    s_val (18432 * t + 2321) (55296 * t + 6964) (by omega),
    s_val (55296 * t + 6964) (27648 * t + 3482) (by omega),
    s_val (27648 * t + 3482) (13824 * t + 1741) (by omega),
    s_val (13824 * t + 1741) (41472 * t + 5224) (by omega),
    s_val (41472 * t + 5224) (20736 * t + 2612) (by omega),
    s_val (20736 * t + 2612) (10368 * t + 1306) (by omega),
    s_val (10368 * t + 1306) (5184 * t + 653) (by omega)]
  omega
lemma desc_1063 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1063) < 8192 * t + 1063 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1063) (24576 * t + 3190) (by omega),
    s_val (24576 * t + 3190) (12288 * t + 1595) (by omega),
    s_val (12288 * t + 1595) (36864 * t + 4786) (by omega),
    s_val (36864 * t + 4786) (18432 * t + 2393) (by omega),
    s_val (18432 * t + 2393) (55296 * t + 7180) (by omega),
    s_val (55296 * t + 7180) (27648 * t + 3590) (by omega),
    s_val (27648 * t + 3590) (13824 * t + 1795) (by omega),
    s_val (13824 * t + 1795) (41472 * t + 5386) (by omega),
    s_val (41472 * t + 5386) (20736 * t + 2693) (by omega),
    s_val (20736 * t + 2693) (62208 * t + 8080) (by omega),
    s_val (62208 * t + 8080) (31104 * t + 4040) (by omega),
    s_val (31104 * t + 4040) (15552 * t + 2020) (by omega),
    s_val (15552 * t + 2020) (7776 * t + 1010) (by omega)]
  omega
lemma desc_1159 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1159) < 8192 * t + 1159 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1159) (24576 * t + 3478) (by omega),
    s_val (24576 * t + 3478) (12288 * t + 1739) (by omega),
    s_val (12288 * t + 1739) (36864 * t + 5218) (by omega),
    s_val (36864 * t + 5218) (18432 * t + 2609) (by omega),
    s_val (18432 * t + 2609) (55296 * t + 7828) (by omega),
    s_val (55296 * t + 7828) (27648 * t + 3914) (by omega),
    s_val (27648 * t + 3914) (13824 * t + 1957) (by omega),
    s_val (13824 * t + 1957) (41472 * t + 5872) (by omega),
    s_val (41472 * t + 5872) (20736 * t + 2936) (by omega),
    s_val (20736 * t + 2936) (10368 * t + 1468) (by omega),
    s_val (10368 * t + 1468) (5184 * t + 734) (by omega)]
  omega
lemma desc_1191 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1191) < 8192 * t + 1191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1191) (24576 * t + 3574) (by omega),
    s_val (24576 * t + 3574) (12288 * t + 1787) (by omega),
    s_val (12288 * t + 1787) (36864 * t + 5362) (by omega),
    s_val (36864 * t + 5362) (18432 * t + 2681) (by omega),
    s_val (18432 * t + 2681) (55296 * t + 8044) (by omega),
    s_val (55296 * t + 8044) (27648 * t + 4022) (by omega),
    s_val (27648 * t + 4022) (13824 * t + 2011) (by omega),
    s_val (13824 * t + 2011) (41472 * t + 6034) (by omega),
    s_val (41472 * t + 6034) (20736 * t + 3017) (by omega),
    s_val (20736 * t + 3017) (62208 * t + 9052) (by omega),
    s_val (62208 * t + 9052) (31104 * t + 4526) (by omega),
    s_val (31104 * t + 4526) (15552 * t + 2263) (by omega),
    s_val (15552 * t + 2263) (46656 * t + 6790) (by omega),
    s_val (46656 * t + 6790) (23328 * t + 3395) (by omega),
    s_val (23328 * t + 3395) (69984 * t + 10186) (by omega),
    s_val (69984 * t + 10186) (34992 * t + 5093) (by omega),
    s_val (34992 * t + 5093) (104976 * t + 15280) (by omega),
    s_val (104976 * t + 15280) (52488 * t + 7640) (by omega),
    s_val (52488 * t + 7640) (26244 * t + 3820) (by omega),
    s_val (26244 * t + 3820) (13122 * t + 1910) (by omega),
    s_val (13122 * t + 1910) (6561 * t + 955) (by omega)]
  omega
lemma desc_1223 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1223) < 8192 * t + 1223 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1223) (24576 * t + 3670) (by omega),
    s_val (24576 * t + 3670) (12288 * t + 1835) (by omega),
    s_val (12288 * t + 1835) (36864 * t + 5506) (by omega),
    s_val (36864 * t + 5506) (18432 * t + 2753) (by omega),
    s_val (18432 * t + 2753) (55296 * t + 8260) (by omega),
    s_val (55296 * t + 8260) (27648 * t + 4130) (by omega),
    s_val (27648 * t + 4130) (13824 * t + 2065) (by omega),
    s_val (13824 * t + 2065) (41472 * t + 6196) (by omega),
    s_val (41472 * t + 6196) (20736 * t + 3098) (by omega),
    s_val (20736 * t + 3098) (10368 * t + 1549) (by omega),
    s_val (10368 * t + 1549) (31104 * t + 4648) (by omega),
    s_val (31104 * t + 4648) (15552 * t + 2324) (by omega),
    s_val (15552 * t + 2324) (7776 * t + 1162) (by omega)]
  omega
lemma desc_1287 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1287) < 8192 * t + 1287 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1287) (24576 * t + 3862) (by omega),
    s_val (24576 * t + 3862) (12288 * t + 1931) (by omega),
    s_val (12288 * t + 1931) (36864 * t + 5794) (by omega),
    s_val (36864 * t + 5794) (18432 * t + 2897) (by omega),
    s_val (18432 * t + 2897) (55296 * t + 8692) (by omega),
    s_val (55296 * t + 8692) (27648 * t + 4346) (by omega),
    s_val (27648 * t + 4346) (13824 * t + 2173) (by omega),
    s_val (13824 * t + 2173) (41472 * t + 6520) (by omega),
    s_val (41472 * t + 6520) (20736 * t + 3260) (by omega),
    s_val (20736 * t + 3260) (10368 * t + 1630) (by omega),
    s_val (10368 * t + 1630) (5184 * t + 815) (by omega)]
  omega
lemma desc_1319 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1319) < 8192 * t + 1319 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1319) (24576 * t + 3958) (by omega),
    s_val (24576 * t + 3958) (12288 * t + 1979) (by omega),
    s_val (12288 * t + 1979) (36864 * t + 5938) (by omega),
    s_val (36864 * t + 5938) (18432 * t + 2969) (by omega),
    s_val (18432 * t + 2969) (55296 * t + 8908) (by omega),
    s_val (55296 * t + 8908) (27648 * t + 4454) (by omega),
    s_val (27648 * t + 4454) (13824 * t + 2227) (by omega),
    s_val (13824 * t + 2227) (41472 * t + 6682) (by omega),
    s_val (41472 * t + 6682) (20736 * t + 3341) (by omega),
    s_val (20736 * t + 3341) (62208 * t + 10024) (by omega),
    s_val (62208 * t + 10024) (31104 * t + 5012) (by omega),
    s_val (31104 * t + 5012) (15552 * t + 2506) (by omega),
    s_val (15552 * t + 2506) (7776 * t + 1253) (by omega)]
  omega
lemma desc_1415 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1415) < 8192 * t + 1415 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1415) (24576 * t + 4246) (by omega),
    s_val (24576 * t + 4246) (12288 * t + 2123) (by omega),
    s_val (12288 * t + 2123) (36864 * t + 6370) (by omega),
    s_val (36864 * t + 6370) (18432 * t + 3185) (by omega),
    s_val (18432 * t + 3185) (55296 * t + 9556) (by omega),
    s_val (55296 * t + 9556) (27648 * t + 4778) (by omega),
    s_val (27648 * t + 4778) (13824 * t + 2389) (by omega),
    s_val (13824 * t + 2389) (41472 * t + 7168) (by omega),
    s_val (41472 * t + 7168) (20736 * t + 3584) (by omega),
    s_val (20736 * t + 3584) (10368 * t + 1792) (by omega),
    s_val (10368 * t + 1792) (5184 * t + 896) (by omega)]
  omega
lemma desc_1447 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1447) < 8192 * t + 1447 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1447) (24576 * t + 4342) (by omega),
    s_val (24576 * t + 4342) (12288 * t + 2171) (by omega),
    s_val (12288 * t + 2171) (36864 * t + 6514) (by omega),
    s_val (36864 * t + 6514) (18432 * t + 3257) (by omega),
    s_val (18432 * t + 3257) (55296 * t + 9772) (by omega),
    s_val (55296 * t + 9772) (27648 * t + 4886) (by omega),
    s_val (27648 * t + 4886) (13824 * t + 2443) (by omega),
    s_val (13824 * t + 2443) (41472 * t + 7330) (by omega),
    s_val (41472 * t + 7330) (20736 * t + 3665) (by omega),
    s_val (20736 * t + 3665) (62208 * t + 10996) (by omega),
    s_val (62208 * t + 10996) (31104 * t + 5498) (by omega),
    s_val (31104 * t + 5498) (15552 * t + 2749) (by omega),
    s_val (15552 * t + 2749) (46656 * t + 8248) (by omega),
    s_val (46656 * t + 8248) (23328 * t + 4124) (by omega),
    s_val (23328 * t + 4124) (11664 * t + 2062) (by omega),
    s_val (11664 * t + 2062) (5832 * t + 1031) (by omega)]
  omega
lemma desc_1479 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1479) < 8192 * t + 1479 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1479) (24576 * t + 4438) (by omega),
    s_val (24576 * t + 4438) (12288 * t + 2219) (by omega),
    s_val (12288 * t + 2219) (36864 * t + 6658) (by omega),
    s_val (36864 * t + 6658) (18432 * t + 3329) (by omega),
    s_val (18432 * t + 3329) (55296 * t + 9988) (by omega),
    s_val (55296 * t + 9988) (27648 * t + 4994) (by omega),
    s_val (27648 * t + 4994) (13824 * t + 2497) (by omega),
    s_val (13824 * t + 2497) (41472 * t + 7492) (by omega),
    s_val (41472 * t + 7492) (20736 * t + 3746) (by omega),
    s_val (20736 * t + 3746) (10368 * t + 1873) (by omega),
    s_val (10368 * t + 1873) (31104 * t + 5620) (by omega),
    s_val (31104 * t + 5620) (15552 * t + 2810) (by omega),
    s_val (15552 * t + 2810) (7776 * t + 1405) (by omega)]
  omega
lemma desc_1543 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1543) < 8192 * t + 1543 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1543) (24576 * t + 4630) (by omega),
    s_val (24576 * t + 4630) (12288 * t + 2315) (by omega),
    s_val (12288 * t + 2315) (36864 * t + 6946) (by omega),
    s_val (36864 * t + 6946) (18432 * t + 3473) (by omega),
    s_val (18432 * t + 3473) (55296 * t + 10420) (by omega),
    s_val (55296 * t + 10420) (27648 * t + 5210) (by omega),
    s_val (27648 * t + 5210) (13824 * t + 2605) (by omega),
    s_val (13824 * t + 2605) (41472 * t + 7816) (by omega),
    s_val (41472 * t + 7816) (20736 * t + 3908) (by omega),
    s_val (20736 * t + 3908) (10368 * t + 1954) (by omega),
    s_val (10368 * t + 1954) (5184 * t + 977) (by omega)]
  omega
lemma desc_1575 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1575) < 8192 * t + 1575 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1575) (24576 * t + 4726) (by omega),
    s_val (24576 * t + 4726) (12288 * t + 2363) (by omega),
    s_val (12288 * t + 2363) (36864 * t + 7090) (by omega),
    s_val (36864 * t + 7090) (18432 * t + 3545) (by omega),
    s_val (18432 * t + 3545) (55296 * t + 10636) (by omega),
    s_val (55296 * t + 10636) (27648 * t + 5318) (by omega),
    s_val (27648 * t + 5318) (13824 * t + 2659) (by omega),
    s_val (13824 * t + 2659) (41472 * t + 7978) (by omega),
    s_val (41472 * t + 7978) (20736 * t + 3989) (by omega),
    s_val (20736 * t + 3989) (62208 * t + 11968) (by omega),
    s_val (62208 * t + 11968) (31104 * t + 5984) (by omega),
    s_val (31104 * t + 5984) (15552 * t + 2992) (by omega),
    s_val (15552 * t + 2992) (7776 * t + 1496) (by omega)]
  omega
lemma desc_1607 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1607) < 8192 * t + 1607 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1607) (24576 * t + 4822) (by omega),
    s_val (24576 * t + 4822) (12288 * t + 2411) (by omega),
    s_val (12288 * t + 2411) (36864 * t + 7234) (by omega),
    s_val (36864 * t + 7234) (18432 * t + 3617) (by omega),
    s_val (18432 * t + 3617) (55296 * t + 10852) (by omega),
    s_val (55296 * t + 10852) (27648 * t + 5426) (by omega),
    s_val (27648 * t + 5426) (13824 * t + 2713) (by omega),
    s_val (13824 * t + 2713) (41472 * t + 8140) (by omega),
    s_val (41472 * t + 8140) (20736 * t + 4070) (by omega),
    s_val (20736 * t + 4070) (10368 * t + 2035) (by omega),
    s_val (10368 * t + 2035) (31104 * t + 6106) (by omega),
    s_val (31104 * t + 6106) (15552 * t + 3053) (by omega),
    s_val (15552 * t + 3053) (46656 * t + 9160) (by omega),
    s_val (46656 * t + 9160) (23328 * t + 4580) (by omega),
    s_val (23328 * t + 4580) (11664 * t + 2290) (by omega),
    s_val (11664 * t + 2290) (5832 * t + 1145) (by omega)]
  omega
lemma desc_1671 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1671) < 8192 * t + 1671 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1671) (24576 * t + 5014) (by omega),
    s_val (24576 * t + 5014) (12288 * t + 2507) (by omega),
    s_val (12288 * t + 2507) (36864 * t + 7522) (by omega),
    s_val (36864 * t + 7522) (18432 * t + 3761) (by omega),
    s_val (18432 * t + 3761) (55296 * t + 11284) (by omega),
    s_val (55296 * t + 11284) (27648 * t + 5642) (by omega),
    s_val (27648 * t + 5642) (13824 * t + 2821) (by omega),
    s_val (13824 * t + 2821) (41472 * t + 8464) (by omega),
    s_val (41472 * t + 8464) (20736 * t + 4232) (by omega),
    s_val (20736 * t + 4232) (10368 * t + 2116) (by omega),
    s_val (10368 * t + 2116) (5184 * t + 1058) (by omega)]
  omega
lemma desc_1703 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1703) < 8192 * t + 1703 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1703) (24576 * t + 5110) (by omega),
    s_val (24576 * t + 5110) (12288 * t + 2555) (by omega),
    s_val (12288 * t + 2555) (36864 * t + 7666) (by omega),
    s_val (36864 * t + 7666) (18432 * t + 3833) (by omega),
    s_val (18432 * t + 3833) (55296 * t + 11500) (by omega),
    s_val (55296 * t + 11500) (27648 * t + 5750) (by omega),
    s_val (27648 * t + 5750) (13824 * t + 2875) (by omega),
    s_val (13824 * t + 2875) (41472 * t + 8626) (by omega),
    s_val (41472 * t + 8626) (20736 * t + 4313) (by omega),
    s_val (20736 * t + 4313) (62208 * t + 12940) (by omega),
    s_val (62208 * t + 12940) (31104 * t + 6470) (by omega),
    s_val (31104 * t + 6470) (15552 * t + 3235) (by omega),
    s_val (15552 * t + 3235) (46656 * t + 9706) (by omega),
    s_val (46656 * t + 9706) (23328 * t + 4853) (by omega),
    s_val (23328 * t + 4853) (69984 * t + 14560) (by omega),
    s_val (69984 * t + 14560) (34992 * t + 7280) (by omega),
    s_val (34992 * t + 7280) (17496 * t + 3640) (by omega),
    s_val (17496 * t + 3640) (8748 * t + 1820) (by omega),
    s_val (8748 * t + 1820) (4374 * t + 910) (by omega)]
  omega
lemma desc_1735 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1735) < 8192 * t + 1735 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1735) (24576 * t + 5206) (by omega),
    s_val (24576 * t + 5206) (12288 * t + 2603) (by omega),
    s_val (12288 * t + 2603) (36864 * t + 7810) (by omega),
    s_val (36864 * t + 7810) (18432 * t + 3905) (by omega),
    s_val (18432 * t + 3905) (55296 * t + 11716) (by omega),
    s_val (55296 * t + 11716) (27648 * t + 5858) (by omega),
    s_val (27648 * t + 5858) (13824 * t + 2929) (by omega),
    s_val (13824 * t + 2929) (41472 * t + 8788) (by omega),
    s_val (41472 * t + 8788) (20736 * t + 4394) (by omega),
    s_val (20736 * t + 4394) (10368 * t + 2197) (by omega),
    s_val (10368 * t + 2197) (31104 * t + 6592) (by omega),
    s_val (31104 * t + 6592) (15552 * t + 3296) (by omega),
    s_val (15552 * t + 3296) (7776 * t + 1648) (by omega)]
  omega
lemma desc_1799 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1799) < 8192 * t + 1799 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1799) (24576 * t + 5398) (by omega),
    s_val (24576 * t + 5398) (12288 * t + 2699) (by omega),
    s_val (12288 * t + 2699) (36864 * t + 8098) (by omega),
    s_val (36864 * t + 8098) (18432 * t + 4049) (by omega),
    s_val (18432 * t + 4049) (55296 * t + 12148) (by omega),
    s_val (55296 * t + 12148) (27648 * t + 6074) (by omega),
    s_val (27648 * t + 6074) (13824 * t + 3037) (by omega),
    s_val (13824 * t + 3037) (41472 * t + 9112) (by omega),
    s_val (41472 * t + 9112) (20736 * t + 4556) (by omega),
    s_val (20736 * t + 4556) (10368 * t + 2278) (by omega),
    s_val (10368 * t + 2278) (5184 * t + 1139) (by omega)]
  omega
lemma desc_1831 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1831) < 8192 * t + 1831 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1831) (24576 * t + 5494) (by omega),
    s_val (24576 * t + 5494) (12288 * t + 2747) (by omega),
    s_val (12288 * t + 2747) (36864 * t + 8242) (by omega),
    s_val (36864 * t + 8242) (18432 * t + 4121) (by omega),
    s_val (18432 * t + 4121) (55296 * t + 12364) (by omega),
    s_val (55296 * t + 12364) (27648 * t + 6182) (by omega),
    s_val (27648 * t + 6182) (13824 * t + 3091) (by omega),
    s_val (13824 * t + 3091) (41472 * t + 9274) (by omega),
    s_val (41472 * t + 9274) (20736 * t + 4637) (by omega),
    s_val (20736 * t + 4637) (62208 * t + 13912) (by omega),
    s_val (62208 * t + 13912) (31104 * t + 6956) (by omega),
    s_val (31104 * t + 6956) (15552 * t + 3478) (by omega),
    s_val (15552 * t + 3478) (7776 * t + 1739) (by omega)]
  omega
lemma desc_1927 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1927) < 8192 * t + 1927 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1927) (24576 * t + 5782) (by omega),
    s_val (24576 * t + 5782) (12288 * t + 2891) (by omega),
    s_val (12288 * t + 2891) (36864 * t + 8674) (by omega),
    s_val (36864 * t + 8674) (18432 * t + 4337) (by omega),
    s_val (18432 * t + 4337) (55296 * t + 13012) (by omega),
    s_val (55296 * t + 13012) (27648 * t + 6506) (by omega),
    s_val (27648 * t + 6506) (13824 * t + 3253) (by omega),
    s_val (13824 * t + 3253) (41472 * t + 9760) (by omega),
    s_val (41472 * t + 9760) (20736 * t + 4880) (by omega),
    s_val (20736 * t + 4880) (10368 * t + 2440) (by omega),
    s_val (10368 * t + 2440) (5184 * t + 1220) (by omega)]
  omega
lemma desc_1991 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1991) < 8192 * t + 1991 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1991) (24576 * t + 5974) (by omega),
    s_val (24576 * t + 5974) (12288 * t + 2987) (by omega),
    s_val (12288 * t + 2987) (36864 * t + 8962) (by omega),
    s_val (36864 * t + 8962) (18432 * t + 4481) (by omega),
    s_val (18432 * t + 4481) (55296 * t + 13444) (by omega),
    s_val (55296 * t + 13444) (27648 * t + 6722) (by omega),
    s_val (27648 * t + 6722) (13824 * t + 3361) (by omega),
    s_val (13824 * t + 3361) (41472 * t + 10084) (by omega),
    s_val (41472 * t + 10084) (20736 * t + 5042) (by omega),
    s_val (20736 * t + 5042) (10368 * t + 2521) (by omega),
    s_val (10368 * t + 2521) (31104 * t + 7564) (by omega),
    s_val (31104 * t + 7564) (15552 * t + 3782) (by omega),
    s_val (15552 * t + 3782) (7776 * t + 1891) (by omega)]
  omega
lemma desc_2023 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2023) < 8192 * t + 2023 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2023) (24576 * t + 6070) (by omega),
    s_val (24576 * t + 6070) (12288 * t + 3035) (by omega),
    s_val (12288 * t + 3035) (36864 * t + 9106) (by omega),
    s_val (36864 * t + 9106) (18432 * t + 4553) (by omega),
    s_val (18432 * t + 4553) (55296 * t + 13660) (by omega),
    s_val (55296 * t + 13660) (27648 * t + 6830) (by omega),
    s_val (27648 * t + 6830) (13824 * t + 3415) (by omega),
    s_val (13824 * t + 3415) (41472 * t + 10246) (by omega),
    s_val (41472 * t + 10246) (20736 * t + 5123) (by omega),
    s_val (20736 * t + 5123) (62208 * t + 15370) (by omega),
    s_val (62208 * t + 15370) (31104 * t + 7685) (by omega),
    s_val (31104 * t + 7685) (93312 * t + 23056) (by omega),
    s_val (93312 * t + 23056) (46656 * t + 11528) (by omega),
    s_val (46656 * t + 11528) (23328 * t + 5764) (by omega),
    s_val (23328 * t + 5764) (11664 * t + 2882) (by omega),
    s_val (11664 * t + 2882) (5832 * t + 1441) (by omega)]
  omega
lemma desc_2055 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2055) < 8192 * t + 2055 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2055) (24576 * t + 6166) (by omega),
    s_val (24576 * t + 6166) (12288 * t + 3083) (by omega),
    s_val (12288 * t + 3083) (36864 * t + 9250) (by omega),
    s_val (36864 * t + 9250) (18432 * t + 4625) (by omega),
    s_val (18432 * t + 4625) (55296 * t + 13876) (by omega),
    s_val (55296 * t + 13876) (27648 * t + 6938) (by omega),
    s_val (27648 * t + 6938) (13824 * t + 3469) (by omega),
    s_val (13824 * t + 3469) (41472 * t + 10408) (by omega),
    s_val (41472 * t + 10408) (20736 * t + 5204) (by omega),
    s_val (20736 * t + 5204) (10368 * t + 2602) (by omega),
    s_val (10368 * t + 2602) (5184 * t + 1301) (by omega)]
  omega
lemma desc_2087 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2087) < 8192 * t + 2087 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2087) (24576 * t + 6262) (by omega),
    s_val (24576 * t + 6262) (12288 * t + 3131) (by omega),
    s_val (12288 * t + 3131) (36864 * t + 9394) (by omega),
    s_val (36864 * t + 9394) (18432 * t + 4697) (by omega),
    s_val (18432 * t + 4697) (55296 * t + 14092) (by omega),
    s_val (55296 * t + 14092) (27648 * t + 7046) (by omega),
    s_val (27648 * t + 7046) (13824 * t + 3523) (by omega),
    s_val (13824 * t + 3523) (41472 * t + 10570) (by omega),
    s_val (41472 * t + 10570) (20736 * t + 5285) (by omega),
    s_val (20736 * t + 5285) (62208 * t + 15856) (by omega),
    s_val (62208 * t + 15856) (31104 * t + 7928) (by omega),
    s_val (31104 * t + 7928) (15552 * t + 3964) (by omega),
    s_val (15552 * t + 3964) (7776 * t + 1982) (by omega)]
  omega
lemma desc_2183 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2183) < 8192 * t + 2183 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2183) (24576 * t + 6550) (by omega),
    s_val (24576 * t + 6550) (12288 * t + 3275) (by omega),
    s_val (12288 * t + 3275) (36864 * t + 9826) (by omega),
    s_val (36864 * t + 9826) (18432 * t + 4913) (by omega),
    s_val (18432 * t + 4913) (55296 * t + 14740) (by omega),
    s_val (55296 * t + 14740) (27648 * t + 7370) (by omega),
    s_val (27648 * t + 7370) (13824 * t + 3685) (by omega),
    s_val (13824 * t + 3685) (41472 * t + 11056) (by omega),
    s_val (41472 * t + 11056) (20736 * t + 5528) (by omega),
    s_val (20736 * t + 5528) (10368 * t + 2764) (by omega),
    s_val (10368 * t + 2764) (5184 * t + 1382) (by omega)]
  omega
lemma desc_2247 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2247) < 8192 * t + 2247 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2247) (24576 * t + 6742) (by omega),
    s_val (24576 * t + 6742) (12288 * t + 3371) (by omega),
    s_val (12288 * t + 3371) (36864 * t + 10114) (by omega),
    s_val (36864 * t + 10114) (18432 * t + 5057) (by omega),
    s_val (18432 * t + 5057) (55296 * t + 15172) (by omega),
    s_val (55296 * t + 15172) (27648 * t + 7586) (by omega),
    s_val (27648 * t + 7586) (13824 * t + 3793) (by omega),
    s_val (13824 * t + 3793) (41472 * t + 11380) (by omega),
    s_val (41472 * t + 11380) (20736 * t + 5690) (by omega),
    s_val (20736 * t + 5690) (10368 * t + 2845) (by omega),
    s_val (10368 * t + 2845) (31104 * t + 8536) (by omega),
    s_val (31104 * t + 8536) (15552 * t + 4268) (by omega),
    s_val (15552 * t + 4268) (7776 * t + 2134) (by omega)]
  omega
lemma desc_2311 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2311) < 8192 * t + 2311 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2311) (24576 * t + 6934) (by omega),
    s_val (24576 * t + 6934) (12288 * t + 3467) (by omega),
    s_val (12288 * t + 3467) (36864 * t + 10402) (by omega),
    s_val (36864 * t + 10402) (18432 * t + 5201) (by omega),
    s_val (18432 * t + 5201) (55296 * t + 15604) (by omega),
    s_val (55296 * t + 15604) (27648 * t + 7802) (by omega),
    s_val (27648 * t + 7802) (13824 * t + 3901) (by omega),
    s_val (13824 * t + 3901) (41472 * t + 11704) (by omega),
    s_val (41472 * t + 11704) (20736 * t + 5852) (by omega),
    s_val (20736 * t + 5852) (10368 * t + 2926) (by omega),
    s_val (10368 * t + 2926) (5184 * t + 1463) (by omega)]
  omega
lemma desc_2343 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2343) < 8192 * t + 2343 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2343) (24576 * t + 7030) (by omega),
    s_val (24576 * t + 7030) (12288 * t + 3515) (by omega),
    s_val (12288 * t + 3515) (36864 * t + 10546) (by omega),
    s_val (36864 * t + 10546) (18432 * t + 5273) (by omega),
    s_val (18432 * t + 5273) (55296 * t + 15820) (by omega),
    s_val (55296 * t + 15820) (27648 * t + 7910) (by omega),
    s_val (27648 * t + 7910) (13824 * t + 3955) (by omega),
    s_val (13824 * t + 3955) (41472 * t + 11866) (by omega),
    s_val (41472 * t + 11866) (20736 * t + 5933) (by omega),
    s_val (20736 * t + 5933) (62208 * t + 17800) (by omega),
    s_val (62208 * t + 17800) (31104 * t + 8900) (by omega),
    s_val (31104 * t + 8900) (15552 * t + 4450) (by omega),
    s_val (15552 * t + 4450) (7776 * t + 2225) (by omega)]
  omega
lemma desc_2439 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2439) < 8192 * t + 2439 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2439) (24576 * t + 7318) (by omega),
    s_val (24576 * t + 7318) (12288 * t + 3659) (by omega),
    s_val (12288 * t + 3659) (36864 * t + 10978) (by omega),
    s_val (36864 * t + 10978) (18432 * t + 5489) (by omega),
    s_val (18432 * t + 5489) (55296 * t + 16468) (by omega),
    s_val (55296 * t + 16468) (27648 * t + 8234) (by omega),
    s_val (27648 * t + 8234) (13824 * t + 4117) (by omega),
    s_val (13824 * t + 4117) (41472 * t + 12352) (by omega),
    s_val (41472 * t + 12352) (20736 * t + 6176) (by omega),
    s_val (20736 * t + 6176) (10368 * t + 3088) (by omega),
    s_val (10368 * t + 3088) (5184 * t + 1544) (by omega)]
  omega
lemma desc_2471 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2471) < 8192 * t + 2471 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2471) (24576 * t + 7414) (by omega),
    s_val (24576 * t + 7414) (12288 * t + 3707) (by omega),
    s_val (12288 * t + 3707) (36864 * t + 11122) (by omega),
    s_val (36864 * t + 11122) (18432 * t + 5561) (by omega),
    s_val (18432 * t + 5561) (55296 * t + 16684) (by omega),
    s_val (55296 * t + 16684) (27648 * t + 8342) (by omega),
    s_val (27648 * t + 8342) (13824 * t + 4171) (by omega),
    s_val (13824 * t + 4171) (41472 * t + 12514) (by omega),
    s_val (41472 * t + 12514) (20736 * t + 6257) (by omega),
    s_val (20736 * t + 6257) (62208 * t + 18772) (by omega),
    s_val (62208 * t + 18772) (31104 * t + 9386) (by omega),
    s_val (31104 * t + 9386) (15552 * t + 4693) (by omega),
    s_val (15552 * t + 4693) (46656 * t + 14080) (by omega),
    s_val (46656 * t + 14080) (23328 * t + 7040) (by omega),
    s_val (23328 * t + 7040) (11664 * t + 3520) (by omega),
    s_val (11664 * t + 3520) (5832 * t + 1760) (by omega)]
  omega
lemma desc_2503 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2503) < 8192 * t + 2503 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2503) (24576 * t + 7510) (by omega),
    s_val (24576 * t + 7510) (12288 * t + 3755) (by omega),
    s_val (12288 * t + 3755) (36864 * t + 11266) (by omega),
    s_val (36864 * t + 11266) (18432 * t + 5633) (by omega),
    s_val (18432 * t + 5633) (55296 * t + 16900) (by omega),
    s_val (55296 * t + 16900) (27648 * t + 8450) (by omega),
    s_val (27648 * t + 8450) (13824 * t + 4225) (by omega),
    s_val (13824 * t + 4225) (41472 * t + 12676) (by omega),
    s_val (41472 * t + 12676) (20736 * t + 6338) (by omega),
    s_val (20736 * t + 6338) (10368 * t + 3169) (by omega),
    s_val (10368 * t + 3169) (31104 * t + 9508) (by omega),
    s_val (31104 * t + 9508) (15552 * t + 4754) (by omega),
    s_val (15552 * t + 4754) (7776 * t + 2377) (by omega)]
  omega
lemma desc_2567 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2567) < 8192 * t + 2567 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2567) (24576 * t + 7702) (by omega),
    s_val (24576 * t + 7702) (12288 * t + 3851) (by omega),
    s_val (12288 * t + 3851) (36864 * t + 11554) (by omega),
    s_val (36864 * t + 11554) (18432 * t + 5777) (by omega),
    s_val (18432 * t + 5777) (55296 * t + 17332) (by omega),
    s_val (55296 * t + 17332) (27648 * t + 8666) (by omega),
    s_val (27648 * t + 8666) (13824 * t + 4333) (by omega),
    s_val (13824 * t + 4333) (41472 * t + 13000) (by omega),
    s_val (41472 * t + 13000) (20736 * t + 6500) (by omega),
    s_val (20736 * t + 6500) (10368 * t + 3250) (by omega),
    s_val (10368 * t + 3250) (5184 * t + 1625) (by omega)]
  omega
lemma desc_2599 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2599) < 8192 * t + 2599 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2599) (24576 * t + 7798) (by omega),
    s_val (24576 * t + 7798) (12288 * t + 3899) (by omega),
    s_val (12288 * t + 3899) (36864 * t + 11698) (by omega),
    s_val (36864 * t + 11698) (18432 * t + 5849) (by omega),
    s_val (18432 * t + 5849) (55296 * t + 17548) (by omega),
    s_val (55296 * t + 17548) (27648 * t + 8774) (by omega),
    s_val (27648 * t + 8774) (13824 * t + 4387) (by omega),
    s_val (13824 * t + 4387) (41472 * t + 13162) (by omega),
    s_val (41472 * t + 13162) (20736 * t + 6581) (by omega),
    s_val (20736 * t + 6581) (62208 * t + 19744) (by omega),
    s_val (62208 * t + 19744) (31104 * t + 9872) (by omega),
    s_val (31104 * t + 9872) (15552 * t + 4936) (by omega),
    s_val (15552 * t + 4936) (7776 * t + 2468) (by omega)]
  omega
lemma desc_2631 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2631) < 8192 * t + 2631 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2631) (24576 * t + 7894) (by omega),
    s_val (24576 * t + 7894) (12288 * t + 3947) (by omega),
    s_val (12288 * t + 3947) (36864 * t + 11842) (by omega),
    s_val (36864 * t + 11842) (18432 * t + 5921) (by omega),
    s_val (18432 * t + 5921) (55296 * t + 17764) (by omega),
    s_val (55296 * t + 17764) (27648 * t + 8882) (by omega),
    s_val (27648 * t + 8882) (13824 * t + 4441) (by omega),
    s_val (13824 * t + 4441) (41472 * t + 13324) (by omega),
    s_val (41472 * t + 13324) (20736 * t + 6662) (by omega),
    s_val (20736 * t + 6662) (10368 * t + 3331) (by omega),
    s_val (10368 * t + 3331) (31104 * t + 9994) (by omega),
    s_val (31104 * t + 9994) (15552 * t + 4997) (by omega),
    s_val (15552 * t + 4997) (46656 * t + 14992) (by omega),
    s_val (46656 * t + 14992) (23328 * t + 7496) (by omega),
    s_val (23328 * t + 7496) (11664 * t + 3748) (by omega),
    s_val (11664 * t + 3748) (5832 * t + 1874) (by omega)]
  omega
lemma desc_2663 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2663) < 8192 * t + 2663 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2663) (24576 * t + 7990) (by omega),
    s_val (24576 * t + 7990) (12288 * t + 3995) (by omega),
    s_val (12288 * t + 3995) (36864 * t + 11986) (by omega),
    s_val (36864 * t + 11986) (18432 * t + 5993) (by omega),
    s_val (18432 * t + 5993) (55296 * t + 17980) (by omega),
    s_val (55296 * t + 17980) (27648 * t + 8990) (by omega),
    s_val (27648 * t + 8990) (13824 * t + 4495) (by omega),
    s_val (13824 * t + 4495) (41472 * t + 13486) (by omega),
    s_val (41472 * t + 13486) (20736 * t + 6743) (by omega),
    s_val (20736 * t + 6743) (62208 * t + 20230) (by omega),
    s_val (62208 * t + 20230) (31104 * t + 10115) (by omega),
    s_val (31104 * t + 10115) (93312 * t + 30346) (by omega),
    s_val (93312 * t + 30346) (46656 * t + 15173) (by omega),
    s_val (46656 * t + 15173) (139968 * t + 45520) (by omega),
    s_val (139968 * t + 45520) (69984 * t + 22760) (by omega),
    s_val (69984 * t + 22760) (34992 * t + 11380) (by omega),
    s_val (34992 * t + 11380) (17496 * t + 5690) (by omega),
    s_val (17496 * t + 5690) (8748 * t + 2845) (by omega),
    s_val (8748 * t + 2845) (26244 * t + 8536) (by omega),
    s_val (26244 * t + 8536) (13122 * t + 4268) (by omega),
    s_val (13122 * t + 4268) (6561 * t + 2134) (by omega)]
  omega
lemma desc_2695 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2695) < 8192 * t + 2695 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2695) (24576 * t + 8086) (by omega),
    s_val (24576 * t + 8086) (12288 * t + 4043) (by omega),
    s_val (12288 * t + 4043) (36864 * t + 12130) (by omega),
    s_val (36864 * t + 12130) (18432 * t + 6065) (by omega),
    s_val (18432 * t + 6065) (55296 * t + 18196) (by omega),
    s_val (55296 * t + 18196) (27648 * t + 9098) (by omega),
    s_val (27648 * t + 9098) (13824 * t + 4549) (by omega),
    s_val (13824 * t + 4549) (41472 * t + 13648) (by omega),
    s_val (41472 * t + 13648) (20736 * t + 6824) (by omega),
    s_val (20736 * t + 6824) (10368 * t + 3412) (by omega),
    s_val (10368 * t + 3412) (5184 * t + 1706) (by omega)]
  omega
lemma desc_2759 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2759) < 8192 * t + 2759 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2759) (24576 * t + 8278) (by omega),
    s_val (24576 * t + 8278) (12288 * t + 4139) (by omega),
    s_val (12288 * t + 4139) (36864 * t + 12418) (by omega),
    s_val (36864 * t + 12418) (18432 * t + 6209) (by omega),
    s_val (18432 * t + 6209) (55296 * t + 18628) (by omega),
    s_val (55296 * t + 18628) (27648 * t + 9314) (by omega),
    s_val (27648 * t + 9314) (13824 * t + 4657) (by omega),
    s_val (13824 * t + 4657) (41472 * t + 13972) (by omega),
    s_val (41472 * t + 13972) (20736 * t + 6986) (by omega),
    s_val (20736 * t + 6986) (10368 * t + 3493) (by omega),
    s_val (10368 * t + 3493) (31104 * t + 10480) (by omega),
    s_val (31104 * t + 10480) (15552 * t + 5240) (by omega),
    s_val (15552 * t + 5240) (7776 * t + 2620) (by omega)]
  omega
lemma desc_2823 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2823) < 8192 * t + 2823 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2823) (24576 * t + 8470) (by omega),
    s_val (24576 * t + 8470) (12288 * t + 4235) (by omega),
    s_val (12288 * t + 4235) (36864 * t + 12706) (by omega),
    s_val (36864 * t + 12706) (18432 * t + 6353) (by omega),
    s_val (18432 * t + 6353) (55296 * t + 19060) (by omega),
    s_val (55296 * t + 19060) (27648 * t + 9530) (by omega),
    s_val (27648 * t + 9530) (13824 * t + 4765) (by omega),
    s_val (13824 * t + 4765) (41472 * t + 14296) (by omega),
    s_val (41472 * t + 14296) (20736 * t + 7148) (by omega),
    s_val (20736 * t + 7148) (10368 * t + 3574) (by omega),
    s_val (10368 * t + 3574) (5184 * t + 1787) (by omega)]
  omega
lemma desc_2855 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2855) < 8192 * t + 2855 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2855) (24576 * t + 8566) (by omega),
    s_val (24576 * t + 8566) (12288 * t + 4283) (by omega),
    s_val (12288 * t + 4283) (36864 * t + 12850) (by omega),
    s_val (36864 * t + 12850) (18432 * t + 6425) (by omega),
    s_val (18432 * t + 6425) (55296 * t + 19276) (by omega),
    s_val (55296 * t + 19276) (27648 * t + 9638) (by omega),
    s_val (27648 * t + 9638) (13824 * t + 4819) (by omega),
    s_val (13824 * t + 4819) (41472 * t + 14458) (by omega),
    s_val (41472 * t + 14458) (20736 * t + 7229) (by omega),
    s_val (20736 * t + 7229) (62208 * t + 21688) (by omega),
    s_val (62208 * t + 21688) (31104 * t + 10844) (by omega),
    s_val (31104 * t + 10844) (15552 * t + 5422) (by omega),
    s_val (15552 * t + 5422) (7776 * t + 2711) (by omega)]
  omega
lemma desc_2951 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2951) < 8192 * t + 2951 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2951) (24576 * t + 8854) (by omega),
    s_val (24576 * t + 8854) (12288 * t + 4427) (by omega),
    s_val (12288 * t + 4427) (36864 * t + 13282) (by omega),
    s_val (36864 * t + 13282) (18432 * t + 6641) (by omega),
    s_val (18432 * t + 6641) (55296 * t + 19924) (by omega),
    s_val (55296 * t + 19924) (27648 * t + 9962) (by omega),
    s_val (27648 * t + 9962) (13824 * t + 4981) (by omega),
    s_val (13824 * t + 4981) (41472 * t + 14944) (by omega),
    s_val (41472 * t + 14944) (20736 * t + 7472) (by omega),
    s_val (20736 * t + 7472) (10368 * t + 3736) (by omega),
    s_val (10368 * t + 3736) (5184 * t + 1868) (by omega)]
  omega
lemma desc_3015 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3015) < 8192 * t + 3015 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3015) (24576 * t + 9046) (by omega),
    s_val (24576 * t + 9046) (12288 * t + 4523) (by omega),
    s_val (12288 * t + 4523) (36864 * t + 13570) (by omega),
    s_val (36864 * t + 13570) (18432 * t + 6785) (by omega),
    s_val (18432 * t + 6785) (55296 * t + 20356) (by omega),
    s_val (55296 * t + 20356) (27648 * t + 10178) (by omega),
    s_val (27648 * t + 10178) (13824 * t + 5089) (by omega),
    s_val (13824 * t + 5089) (41472 * t + 15268) (by omega),
    s_val (41472 * t + 15268) (20736 * t + 7634) (by omega),
    s_val (20736 * t + 7634) (10368 * t + 3817) (by omega),
    s_val (10368 * t + 3817) (31104 * t + 11452) (by omega),
    s_val (31104 * t + 11452) (15552 * t + 5726) (by omega),
    s_val (15552 * t + 5726) (7776 * t + 2863) (by omega)]
  omega
lemma desc_3047 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3047) < 8192 * t + 3047 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3047) (24576 * t + 9142) (by omega),
    s_val (24576 * t + 9142) (12288 * t + 4571) (by omega),
    s_val (12288 * t + 4571) (36864 * t + 13714) (by omega),
    s_val (36864 * t + 13714) (18432 * t + 6857) (by omega),
    s_val (18432 * t + 6857) (55296 * t + 20572) (by omega),
    s_val (55296 * t + 20572) (27648 * t + 10286) (by omega),
    s_val (27648 * t + 10286) (13824 * t + 5143) (by omega),
    s_val (13824 * t + 5143) (41472 * t + 15430) (by omega),
    s_val (41472 * t + 15430) (20736 * t + 7715) (by omega),
    s_val (20736 * t + 7715) (62208 * t + 23146) (by omega),
    s_val (62208 * t + 23146) (31104 * t + 11573) (by omega),
    s_val (31104 * t + 11573) (93312 * t + 34720) (by omega),
    s_val (93312 * t + 34720) (46656 * t + 17360) (by omega),
    s_val (46656 * t + 17360) (23328 * t + 8680) (by omega),
    s_val (23328 * t + 8680) (11664 * t + 4340) (by omega),
    s_val (11664 * t + 4340) (5832 * t + 2170) (by omega)]
  omega
lemma desc_3079 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3079) < 8192 * t + 3079 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3079) (24576 * t + 9238) (by omega),
    s_val (24576 * t + 9238) (12288 * t + 4619) (by omega),
    s_val (12288 * t + 4619) (36864 * t + 13858) (by omega),
    s_val (36864 * t + 13858) (18432 * t + 6929) (by omega),
    s_val (18432 * t + 6929) (55296 * t + 20788) (by omega),
    s_val (55296 * t + 20788) (27648 * t + 10394) (by omega),
    s_val (27648 * t + 10394) (13824 * t + 5197) (by omega),
    s_val (13824 * t + 5197) (41472 * t + 15592) (by omega),
    s_val (41472 * t + 15592) (20736 * t + 7796) (by omega),
    s_val (20736 * t + 7796) (10368 * t + 3898) (by omega),
    s_val (10368 * t + 3898) (5184 * t + 1949) (by omega)]
  omega
lemma desc_3111 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3111) < 8192 * t + 3111 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3111) (24576 * t + 9334) (by omega),
    s_val (24576 * t + 9334) (12288 * t + 4667) (by omega),
    s_val (12288 * t + 4667) (36864 * t + 14002) (by omega),
    s_val (36864 * t + 14002) (18432 * t + 7001) (by omega),
    s_val (18432 * t + 7001) (55296 * t + 21004) (by omega),
    s_val (55296 * t + 21004) (27648 * t + 10502) (by omega),
    s_val (27648 * t + 10502) (13824 * t + 5251) (by omega),
    s_val (13824 * t + 5251) (41472 * t + 15754) (by omega),
    s_val (41472 * t + 15754) (20736 * t + 7877) (by omega),
    s_val (20736 * t + 7877) (62208 * t + 23632) (by omega),
    s_val (62208 * t + 23632) (31104 * t + 11816) (by omega),
    s_val (31104 * t + 11816) (15552 * t + 5908) (by omega),
    s_val (15552 * t + 5908) (7776 * t + 2954) (by omega)]
  omega
lemma desc_3143 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3143) < 8192 * t + 3143 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3143) (24576 * t + 9430) (by omega),
    s_val (24576 * t + 9430) (12288 * t + 4715) (by omega),
    s_val (12288 * t + 4715) (36864 * t + 14146) (by omega),
    s_val (36864 * t + 14146) (18432 * t + 7073) (by omega),
    s_val (18432 * t + 7073) (55296 * t + 21220) (by omega),
    s_val (55296 * t + 21220) (27648 * t + 10610) (by omega),
    s_val (27648 * t + 10610) (13824 * t + 5305) (by omega),
    s_val (13824 * t + 5305) (41472 * t + 15916) (by omega),
    s_val (41472 * t + 15916) (20736 * t + 7958) (by omega),
    s_val (20736 * t + 7958) (10368 * t + 3979) (by omega),
    s_val (10368 * t + 3979) (31104 * t + 11938) (by omega),
    s_val (31104 * t + 11938) (15552 * t + 5969) (by omega),
    s_val (15552 * t + 5969) (46656 * t + 17908) (by omega),
    s_val (46656 * t + 17908) (23328 * t + 8954) (by omega),
    s_val (23328 * t + 8954) (11664 * t + 4477) (by omega),
    s_val (11664 * t + 4477) (34992 * t + 13432) (by omega),
    s_val (34992 * t + 13432) (17496 * t + 6716) (by omega),
    s_val (17496 * t + 6716) (8748 * t + 3358) (by omega),
    s_val (8748 * t + 3358) (4374 * t + 1679) (by omega)]
  omega
lemma desc_3207 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3207) < 8192 * t + 3207 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3207) (24576 * t + 9622) (by omega),
    s_val (24576 * t + 9622) (12288 * t + 4811) (by omega),
    s_val (12288 * t + 4811) (36864 * t + 14434) (by omega),
    s_val (36864 * t + 14434) (18432 * t + 7217) (by omega),
    s_val (18432 * t + 7217) (55296 * t + 21652) (by omega),
    s_val (55296 * t + 21652) (27648 * t + 10826) (by omega),
    s_val (27648 * t + 10826) (13824 * t + 5413) (by omega),
    s_val (13824 * t + 5413) (41472 * t + 16240) (by omega),
    s_val (41472 * t + 16240) (20736 * t + 8120) (by omega),
    s_val (20736 * t + 8120) (10368 * t + 4060) (by omega),
    s_val (10368 * t + 4060) (5184 * t + 2030) (by omega)]
  omega
lemma desc_3271 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3271) < 8192 * t + 3271 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3271) (24576 * t + 9814) (by omega),
    s_val (24576 * t + 9814) (12288 * t + 4907) (by omega),
    s_val (12288 * t + 4907) (36864 * t + 14722) (by omega),
    s_val (36864 * t + 14722) (18432 * t + 7361) (by omega),
    s_val (18432 * t + 7361) (55296 * t + 22084) (by omega),
    s_val (55296 * t + 22084) (27648 * t + 11042) (by omega),
    s_val (27648 * t + 11042) (13824 * t + 5521) (by omega),
    s_val (13824 * t + 5521) (41472 * t + 16564) (by omega),
    s_val (41472 * t + 16564) (20736 * t + 8282) (by omega),
    s_val (20736 * t + 8282) (10368 * t + 4141) (by omega),
    s_val (10368 * t + 4141) (31104 * t + 12424) (by omega),
    s_val (31104 * t + 12424) (15552 * t + 6212) (by omega),
    s_val (15552 * t + 6212) (7776 * t + 3106) (by omega)]
  omega
lemma desc_3335 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3335) < 8192 * t + 3335 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3335) (24576 * t + 10006) (by omega),
    s_val (24576 * t + 10006) (12288 * t + 5003) (by omega),
    s_val (12288 * t + 5003) (36864 * t + 15010) (by omega),
    s_val (36864 * t + 15010) (18432 * t + 7505) (by omega),
    s_val (18432 * t + 7505) (55296 * t + 22516) (by omega),
    s_val (55296 * t + 22516) (27648 * t + 11258) (by omega),
    s_val (27648 * t + 11258) (13824 * t + 5629) (by omega),
    s_val (13824 * t + 5629) (41472 * t + 16888) (by omega),
    s_val (41472 * t + 16888) (20736 * t + 8444) (by omega),
    s_val (20736 * t + 8444) (10368 * t + 4222) (by omega),
    s_val (10368 * t + 4222) (5184 * t + 2111) (by omega)]
  omega
lemma desc_3367 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3367) < 8192 * t + 3367 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3367) (24576 * t + 10102) (by omega),
    s_val (24576 * t + 10102) (12288 * t + 5051) (by omega),
    s_val (12288 * t + 5051) (36864 * t + 15154) (by omega),
    s_val (36864 * t + 15154) (18432 * t + 7577) (by omega),
    s_val (18432 * t + 7577) (55296 * t + 22732) (by omega),
    s_val (55296 * t + 22732) (27648 * t + 11366) (by omega),
    s_val (27648 * t + 11366) (13824 * t + 5683) (by omega),
    s_val (13824 * t + 5683) (41472 * t + 17050) (by omega),
    s_val (41472 * t + 17050) (20736 * t + 8525) (by omega),
    s_val (20736 * t + 8525) (62208 * t + 25576) (by omega),
    s_val (62208 * t + 25576) (31104 * t + 12788) (by omega),
    s_val (31104 * t + 12788) (15552 * t + 6394) (by omega),
    s_val (15552 * t + 6394) (7776 * t + 3197) (by omega)]
  omega
lemma desc_3463 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3463) < 8192 * t + 3463 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3463) (24576 * t + 10390) (by omega),
    s_val (24576 * t + 10390) (12288 * t + 5195) (by omega),
    s_val (12288 * t + 5195) (36864 * t + 15586) (by omega),
    s_val (36864 * t + 15586) (18432 * t + 7793) (by omega),
    s_val (18432 * t + 7793) (55296 * t + 23380) (by omega),
    s_val (55296 * t + 23380) (27648 * t + 11690) (by omega),
    s_val (27648 * t + 11690) (13824 * t + 5845) (by omega),
    s_val (13824 * t + 5845) (41472 * t + 17536) (by omega),
    s_val (41472 * t + 17536) (20736 * t + 8768) (by omega),
    s_val (20736 * t + 8768) (10368 * t + 4384) (by omega),
    s_val (10368 * t + 4384) (5184 * t + 2192) (by omega)]
  omega
lemma desc_3495 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3495) < 8192 * t + 3495 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3495) (24576 * t + 10486) (by omega),
    s_val (24576 * t + 10486) (12288 * t + 5243) (by omega),
    s_val (12288 * t + 5243) (36864 * t + 15730) (by omega),
    s_val (36864 * t + 15730) (18432 * t + 7865) (by omega),
    s_val (18432 * t + 7865) (55296 * t + 23596) (by omega),
    s_val (55296 * t + 23596) (27648 * t + 11798) (by omega),
    s_val (27648 * t + 11798) (13824 * t + 5899) (by omega),
    s_val (13824 * t + 5899) (41472 * t + 17698) (by omega),
    s_val (41472 * t + 17698) (20736 * t + 8849) (by omega),
    s_val (20736 * t + 8849) (62208 * t + 26548) (by omega),
    s_val (62208 * t + 26548) (31104 * t + 13274) (by omega),
    s_val (31104 * t + 13274) (15552 * t + 6637) (by omega),
    s_val (15552 * t + 6637) (46656 * t + 19912) (by omega),
    s_val (46656 * t + 19912) (23328 * t + 9956) (by omega),
    s_val (23328 * t + 9956) (11664 * t + 4978) (by omega),
    s_val (11664 * t + 4978) (5832 * t + 2489) (by omega)]
  omega
lemma desc_3527 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3527) < 8192 * t + 3527 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3527) (24576 * t + 10582) (by omega),
    s_val (24576 * t + 10582) (12288 * t + 5291) (by omega),
    s_val (12288 * t + 5291) (36864 * t + 15874) (by omega),
    s_val (36864 * t + 15874) (18432 * t + 7937) (by omega),
    s_val (18432 * t + 7937) (55296 * t + 23812) (by omega),
    s_val (55296 * t + 23812) (27648 * t + 11906) (by omega),
    s_val (27648 * t + 11906) (13824 * t + 5953) (by omega),
    s_val (13824 * t + 5953) (41472 * t + 17860) (by omega),
    s_val (41472 * t + 17860) (20736 * t + 8930) (by omega),
    s_val (20736 * t + 8930) (10368 * t + 4465) (by omega),
    s_val (10368 * t + 4465) (31104 * t + 13396) (by omega),
    s_val (31104 * t + 13396) (15552 * t + 6698) (by omega),
    s_val (15552 * t + 6698) (7776 * t + 3349) (by omega)]
  omega
lemma desc_3559 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3559) < 8192 * t + 3559 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3559) (24576 * t + 10678) (by omega),
    s_val (24576 * t + 10678) (12288 * t + 5339) (by omega),
    s_val (12288 * t + 5339) (36864 * t + 16018) (by omega),
    s_val (36864 * t + 16018) (18432 * t + 8009) (by omega),
    s_val (18432 * t + 8009) (55296 * t + 24028) (by omega),
    s_val (55296 * t + 24028) (27648 * t + 12014) (by omega),
    s_val (27648 * t + 12014) (13824 * t + 6007) (by omega),
    s_val (13824 * t + 6007) (41472 * t + 18022) (by omega),
    s_val (41472 * t + 18022) (20736 * t + 9011) (by omega),
    s_val (20736 * t + 9011) (62208 * t + 27034) (by omega),
    s_val (62208 * t + 27034) (31104 * t + 13517) (by omega),
    s_val (31104 * t + 13517) (93312 * t + 40552) (by omega),
    s_val (93312 * t + 40552) (46656 * t + 20276) (by omega),
    s_val (46656 * t + 20276) (23328 * t + 10138) (by omega),
    s_val (23328 * t + 10138) (11664 * t + 5069) (by omega),
    s_val (11664 * t + 5069) (34992 * t + 15208) (by omega),
    s_val (34992 * t + 15208) (17496 * t + 7604) (by omega),
    s_val (17496 * t + 7604) (8748 * t + 3802) (by omega),
    s_val (8748 * t + 3802) (4374 * t + 1901) (by omega)]
  omega
lemma desc_3591 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3591) < 8192 * t + 3591 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3591) (24576 * t + 10774) (by omega),
    s_val (24576 * t + 10774) (12288 * t + 5387) (by omega),
    s_val (12288 * t + 5387) (36864 * t + 16162) (by omega),
    s_val (36864 * t + 16162) (18432 * t + 8081) (by omega),
    s_val (18432 * t + 8081) (55296 * t + 24244) (by omega),
    s_val (55296 * t + 24244) (27648 * t + 12122) (by omega),
    s_val (27648 * t + 12122) (13824 * t + 6061) (by omega),
    s_val (13824 * t + 6061) (41472 * t + 18184) (by omega),
    s_val (41472 * t + 18184) (20736 * t + 9092) (by omega),
    s_val (20736 * t + 9092) (10368 * t + 4546) (by omega),
    s_val (10368 * t + 4546) (5184 * t + 2273) (by omega)]
  omega
lemma desc_3623 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3623) < 8192 * t + 3623 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3623) (24576 * t + 10870) (by omega),
    s_val (24576 * t + 10870) (12288 * t + 5435) (by omega),
    s_val (12288 * t + 5435) (36864 * t + 16306) (by omega),
    s_val (36864 * t + 16306) (18432 * t + 8153) (by omega),
    s_val (18432 * t + 8153) (55296 * t + 24460) (by omega),
    s_val (55296 * t + 24460) (27648 * t + 12230) (by omega),
    s_val (27648 * t + 12230) (13824 * t + 6115) (by omega),
    s_val (13824 * t + 6115) (41472 * t + 18346) (by omega),
    s_val (41472 * t + 18346) (20736 * t + 9173) (by omega),
    s_val (20736 * t + 9173) (62208 * t + 27520) (by omega),
    s_val (62208 * t + 27520) (31104 * t + 13760) (by omega),
    s_val (31104 * t + 13760) (15552 * t + 6880) (by omega),
    s_val (15552 * t + 6880) (7776 * t + 3440) (by omega)]
  omega
lemma desc_3655 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3655) < 8192 * t + 3655 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3655) (24576 * t + 10966) (by omega),
    s_val (24576 * t + 10966) (12288 * t + 5483) (by omega),
    s_val (12288 * t + 5483) (36864 * t + 16450) (by omega),
    s_val (36864 * t + 16450) (18432 * t + 8225) (by omega),
    s_val (18432 * t + 8225) (55296 * t + 24676) (by omega),
    s_val (55296 * t + 24676) (27648 * t + 12338) (by omega),
    s_val (27648 * t + 12338) (13824 * t + 6169) (by omega),
    s_val (13824 * t + 6169) (41472 * t + 18508) (by omega),
    s_val (41472 * t + 18508) (20736 * t + 9254) (by omega),
    s_val (20736 * t + 9254) (10368 * t + 4627) (by omega),
    s_val (10368 * t + 4627) (31104 * t + 13882) (by omega),
    s_val (31104 * t + 13882) (15552 * t + 6941) (by omega),
    s_val (15552 * t + 6941) (46656 * t + 20824) (by omega),
    s_val (46656 * t + 20824) (23328 * t + 10412) (by omega),
    s_val (23328 * t + 10412) (11664 * t + 5206) (by omega),
    s_val (11664 * t + 5206) (5832 * t + 2603) (by omega)]
  omega
lemma desc_3687 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3687) < 8192 * t + 3687 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3687) (24576 * t + 11062) (by omega),
    s_val (24576 * t + 11062) (12288 * t + 5531) (by omega),
    s_val (12288 * t + 5531) (36864 * t + 16594) (by omega),
    s_val (36864 * t + 16594) (18432 * t + 8297) (by omega),
    s_val (18432 * t + 8297) (55296 * t + 24892) (by omega),
    s_val (55296 * t + 24892) (27648 * t + 12446) (by omega),
    s_val (27648 * t + 12446) (13824 * t + 6223) (by omega),
    s_val (13824 * t + 6223) (41472 * t + 18670) (by omega),
    s_val (41472 * t + 18670) (20736 * t + 9335) (by omega),
    s_val (20736 * t + 9335) (62208 * t + 28006) (by omega),
    s_val (62208 * t + 28006) (31104 * t + 14003) (by omega),
    s_val (31104 * t + 14003) (93312 * t + 42010) (by omega),
    s_val (93312 * t + 42010) (46656 * t + 21005) (by omega),
    s_val (46656 * t + 21005) (139968 * t + 63016) (by omega),
    s_val (139968 * t + 63016) (69984 * t + 31508) (by omega),
    s_val (69984 * t + 31508) (34992 * t + 15754) (by omega),
    s_val (34992 * t + 15754) (17496 * t + 7877) (by omega),
    s_val (17496 * t + 7877) (52488 * t + 23632) (by omega),
    s_val (52488 * t + 23632) (26244 * t + 11816) (by omega),
    s_val (26244 * t + 11816) (13122 * t + 5908) (by omega),
    s_val (13122 * t + 5908) (6561 * t + 2954) (by omega)]
  omega
lemma desc_3719 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3719) < 8192 * t + 3719 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3719) (24576 * t + 11158) (by omega),
    s_val (24576 * t + 11158) (12288 * t + 5579) (by omega),
    s_val (12288 * t + 5579) (36864 * t + 16738) (by omega),
    s_val (36864 * t + 16738) (18432 * t + 8369) (by omega),
    s_val (18432 * t + 8369) (55296 * t + 25108) (by omega),
    s_val (55296 * t + 25108) (27648 * t + 12554) (by omega),
    s_val (27648 * t + 12554) (13824 * t + 6277) (by omega),
    s_val (13824 * t + 6277) (41472 * t + 18832) (by omega),
    s_val (41472 * t + 18832) (20736 * t + 9416) (by omega),
    s_val (20736 * t + 9416) (10368 * t + 4708) (by omega),
    s_val (10368 * t + 4708) (5184 * t + 2354) (by omega)]
  omega
lemma desc_3783 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3783) < 8192 * t + 3783 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3783) (24576 * t + 11350) (by omega),
    s_val (24576 * t + 11350) (12288 * t + 5675) (by omega),
    s_val (12288 * t + 5675) (36864 * t + 17026) (by omega),
    s_val (36864 * t + 17026) (18432 * t + 8513) (by omega),
    s_val (18432 * t + 8513) (55296 * t + 25540) (by omega),
    s_val (55296 * t + 25540) (27648 * t + 12770) (by omega),
    s_val (27648 * t + 12770) (13824 * t + 6385) (by omega),
    s_val (13824 * t + 6385) (41472 * t + 19156) (by omega),
    s_val (41472 * t + 19156) (20736 * t + 9578) (by omega),
    s_val (20736 * t + 9578) (10368 * t + 4789) (by omega),
    s_val (10368 * t + 4789) (31104 * t + 14368) (by omega),
    s_val (31104 * t + 14368) (15552 * t + 7184) (by omega),
    s_val (15552 * t + 7184) (7776 * t + 3592) (by omega)]
  omega
lemma desc_3847 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3847) < 8192 * t + 3847 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3847) (24576 * t + 11542) (by omega),
    s_val (24576 * t + 11542) (12288 * t + 5771) (by omega),
    s_val (12288 * t + 5771) (36864 * t + 17314) (by omega),
    s_val (36864 * t + 17314) (18432 * t + 8657) (by omega),
    s_val (18432 * t + 8657) (55296 * t + 25972) (by omega),
    s_val (55296 * t + 25972) (27648 * t + 12986) (by omega),
    s_val (27648 * t + 12986) (13824 * t + 6493) (by omega),
    s_val (13824 * t + 6493) (41472 * t + 19480) (by omega),
    s_val (41472 * t + 19480) (20736 * t + 9740) (by omega),
    s_val (20736 * t + 9740) (10368 * t + 4870) (by omega),
    s_val (10368 * t + 4870) (5184 * t + 2435) (by omega)]
  omega
lemma desc_3879 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3879) < 8192 * t + 3879 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3879) (24576 * t + 11638) (by omega),
    s_val (24576 * t + 11638) (12288 * t + 5819) (by omega),
    s_val (12288 * t + 5819) (36864 * t + 17458) (by omega),
    s_val (36864 * t + 17458) (18432 * t + 8729) (by omega),
    s_val (18432 * t + 8729) (55296 * t + 26188) (by omega),
    s_val (55296 * t + 26188) (27648 * t + 13094) (by omega),
    s_val (27648 * t + 13094) (13824 * t + 6547) (by omega),
    s_val (13824 * t + 6547) (41472 * t + 19642) (by omega),
    s_val (41472 * t + 19642) (20736 * t + 9821) (by omega),
    s_val (20736 * t + 9821) (62208 * t + 29464) (by omega),
    s_val (62208 * t + 29464) (31104 * t + 14732) (by omega),
    s_val (31104 * t + 14732) (15552 * t + 7366) (by omega),
    s_val (15552 * t + 7366) (7776 * t + 3683) (by omega)]
  omega
lemma desc_3911 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3911) < 8192 * t + 3911 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3911) (24576 * t + 11734) (by omega),
    s_val (24576 * t + 11734) (12288 * t + 5867) (by omega),
    s_val (12288 * t + 5867) (36864 * t + 17602) (by omega),
    s_val (36864 * t + 17602) (18432 * t + 8801) (by omega),
    s_val (18432 * t + 8801) (55296 * t + 26404) (by omega),
    s_val (55296 * t + 26404) (27648 * t + 13202) (by omega),
    s_val (27648 * t + 13202) (13824 * t + 6601) (by omega),
    s_val (13824 * t + 6601) (41472 * t + 19804) (by omega),
    s_val (41472 * t + 19804) (20736 * t + 9902) (by omega),
    s_val (20736 * t + 9902) (10368 * t + 4951) (by omega),
    s_val (10368 * t + 4951) (31104 * t + 14854) (by omega),
    s_val (31104 * t + 14854) (15552 * t + 7427) (by omega),
    s_val (15552 * t + 7427) (46656 * t + 22282) (by omega),
    s_val (46656 * t + 22282) (23328 * t + 11141) (by omega),
    s_val (23328 * t + 11141) (69984 * t + 33424) (by omega),
    s_val (69984 * t + 33424) (34992 * t + 16712) (by omega),
    s_val (34992 * t + 16712) (17496 * t + 8356) (by omega),
    s_val (17496 * t + 8356) (8748 * t + 4178) (by omega),
    s_val (8748 * t + 4178) (4374 * t + 2089) (by omega)]
  omega
lemma desc_3975 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3975) < 8192 * t + 3975 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3975) (24576 * t + 11926) (by omega),
    s_val (24576 * t + 11926) (12288 * t + 5963) (by omega),
    s_val (12288 * t + 5963) (36864 * t + 17890) (by omega),
    s_val (36864 * t + 17890) (18432 * t + 8945) (by omega),
    s_val (18432 * t + 8945) (55296 * t + 26836) (by omega),
    s_val (55296 * t + 26836) (27648 * t + 13418) (by omega),
    s_val (27648 * t + 13418) (13824 * t + 6709) (by omega),
    s_val (13824 * t + 6709) (41472 * t + 20128) (by omega),
    s_val (41472 * t + 20128) (20736 * t + 10064) (by omega),
    s_val (20736 * t + 10064) (10368 * t + 5032) (by omega),
    s_val (10368 * t + 5032) (5184 * t + 2516) (by omega)]
  omega
lemma desc_4039 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4039) < 8192 * t + 4039 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4039) (24576 * t + 12118) (by omega),
    s_val (24576 * t + 12118) (12288 * t + 6059) (by omega),
    s_val (12288 * t + 6059) (36864 * t + 18178) (by omega),
    s_val (36864 * t + 18178) (18432 * t + 9089) (by omega),
    s_val (18432 * t + 9089) (55296 * t + 27268) (by omega),
    s_val (55296 * t + 27268) (27648 * t + 13634) (by omega),
    s_val (27648 * t + 13634) (13824 * t + 6817) (by omega),
    s_val (13824 * t + 6817) (41472 * t + 20452) (by omega),
    s_val (41472 * t + 20452) (20736 * t + 10226) (by omega),
    s_val (20736 * t + 10226) (10368 * t + 5113) (by omega),
    s_val (10368 * t + 5113) (31104 * t + 15340) (by omega),
    s_val (31104 * t + 15340) (15552 * t + 7670) (by omega),
    s_val (15552 * t + 7670) (7776 * t + 3835) (by omega)]
  omega
lemma desc_4071 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4071) < 8192 * t + 4071 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4071) (24576 * t + 12214) (by omega),
    s_val (24576 * t + 12214) (12288 * t + 6107) (by omega),
    s_val (12288 * t + 6107) (36864 * t + 18322) (by omega),
    s_val (36864 * t + 18322) (18432 * t + 9161) (by omega),
    s_val (18432 * t + 9161) (55296 * t + 27484) (by omega),
    s_val (55296 * t + 27484) (27648 * t + 13742) (by omega),
    s_val (27648 * t + 13742) (13824 * t + 6871) (by omega),
    s_val (13824 * t + 6871) (41472 * t + 20614) (by omega),
    s_val (41472 * t + 20614) (20736 * t + 10307) (by omega),
    s_val (20736 * t + 10307) (62208 * t + 30922) (by omega),
    s_val (62208 * t + 30922) (31104 * t + 15461) (by omega),
    s_val (31104 * t + 15461) (93312 * t + 46384) (by omega),
    s_val (93312 * t + 46384) (46656 * t + 23192) (by omega),
    s_val (46656 * t + 23192) (23328 * t + 11596) (by omega),
    s_val (23328 * t + 11596) (11664 * t + 5798) (by omega),
    s_val (11664 * t + 5798) (5832 * t + 2899) (by omega)]
  omega
lemma desc_4103 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4103) < 8192 * t + 4103 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4103) (24576 * t + 12310) (by omega),
    s_val (24576 * t + 12310) (12288 * t + 6155) (by omega),
    s_val (12288 * t + 6155) (36864 * t + 18466) (by omega),
    s_val (36864 * t + 18466) (18432 * t + 9233) (by omega),
    s_val (18432 * t + 9233) (55296 * t + 27700) (by omega),
    s_val (55296 * t + 27700) (27648 * t + 13850) (by omega),
    s_val (27648 * t + 13850) (13824 * t + 6925) (by omega),
    s_val (13824 * t + 6925) (41472 * t + 20776) (by omega),
    s_val (41472 * t + 20776) (20736 * t + 10388) (by omega),
    s_val (20736 * t + 10388) (10368 * t + 5194) (by omega),
    s_val (10368 * t + 5194) (5184 * t + 2597) (by omega)]
  omega
lemma desc_4135 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4135) < 8192 * t + 4135 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4135) (24576 * t + 12406) (by omega),
    s_val (24576 * t + 12406) (12288 * t + 6203) (by omega),
    s_val (12288 * t + 6203) (36864 * t + 18610) (by omega),
    s_val (36864 * t + 18610) (18432 * t + 9305) (by omega),
    s_val (18432 * t + 9305) (55296 * t + 27916) (by omega),
    s_val (55296 * t + 27916) (27648 * t + 13958) (by omega),
    s_val (27648 * t + 13958) (13824 * t + 6979) (by omega),
    s_val (13824 * t + 6979) (41472 * t + 20938) (by omega),
    s_val (41472 * t + 20938) (20736 * t + 10469) (by omega),
    s_val (20736 * t + 10469) (62208 * t + 31408) (by omega),
    s_val (62208 * t + 31408) (31104 * t + 15704) (by omega),
    s_val (31104 * t + 15704) (15552 * t + 7852) (by omega),
    s_val (15552 * t + 7852) (7776 * t + 3926) (by omega)]
  omega
lemma desc_4199 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4199) < 8192 * t + 4199 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4199) (24576 * t + 12598) (by omega),
    s_val (24576 * t + 12598) (12288 * t + 6299) (by omega),
    s_val (12288 * t + 6299) (36864 * t + 18898) (by omega),
    s_val (36864 * t + 18898) (18432 * t + 9449) (by omega),
    s_val (18432 * t + 9449) (55296 * t + 28348) (by omega),
    s_val (55296 * t + 28348) (27648 * t + 14174) (by omega),
    s_val (27648 * t + 14174) (13824 * t + 7087) (by omega),
    s_val (13824 * t + 7087) (41472 * t + 21262) (by omega),
    s_val (41472 * t + 21262) (20736 * t + 10631) (by omega),
    s_val (20736 * t + 10631) (62208 * t + 31894) (by omega),
    s_val (62208 * t + 31894) (31104 * t + 15947) (by omega),
    s_val (31104 * t + 15947) (93312 * t + 47842) (by omega),
    s_val (93312 * t + 47842) (46656 * t + 23921) (by omega),
    s_val (46656 * t + 23921) (139968 * t + 71764) (by omega),
    s_val (139968 * t + 71764) (69984 * t + 35882) (by omega),
    s_val (69984 * t + 35882) (34992 * t + 17941) (by omega),
    s_val (34992 * t + 17941) (104976 * t + 53824) (by omega),
    s_val (104976 * t + 53824) (52488 * t + 26912) (by omega),
    s_val (52488 * t + 26912) (26244 * t + 13456) (by omega),
    s_val (26244 * t + 13456) (13122 * t + 6728) (by omega),
    s_val (13122 * t + 6728) (6561 * t + 3364) (by omega)]
  omega
lemma desc_4231 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4231) < 8192 * t + 4231 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4231) (24576 * t + 12694) (by omega),
    s_val (24576 * t + 12694) (12288 * t + 6347) (by omega),
    s_val (12288 * t + 6347) (36864 * t + 19042) (by omega),
    s_val (36864 * t + 19042) (18432 * t + 9521) (by omega),
    s_val (18432 * t + 9521) (55296 * t + 28564) (by omega),
    s_val (55296 * t + 28564) (27648 * t + 14282) (by omega),
    s_val (27648 * t + 14282) (13824 * t + 7141) (by omega),
    s_val (13824 * t + 7141) (41472 * t + 21424) (by omega),
    s_val (41472 * t + 21424) (20736 * t + 10712) (by omega),
    s_val (20736 * t + 10712) (10368 * t + 5356) (by omega),
    s_val (10368 * t + 5356) (5184 * t + 2678) (by omega)]
  omega
lemma desc_4295 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4295) < 8192 * t + 4295 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4295) (24576 * t + 12886) (by omega),
    s_val (24576 * t + 12886) (12288 * t + 6443) (by omega),
    s_val (12288 * t + 6443) (36864 * t + 19330) (by omega),
    s_val (36864 * t + 19330) (18432 * t + 9665) (by omega),
    s_val (18432 * t + 9665) (55296 * t + 28996) (by omega),
    s_val (55296 * t + 28996) (27648 * t + 14498) (by omega),
    s_val (27648 * t + 14498) (13824 * t + 7249) (by omega),
    s_val (13824 * t + 7249) (41472 * t + 21748) (by omega),
    s_val (41472 * t + 21748) (20736 * t + 10874) (by omega),
    s_val (20736 * t + 10874) (10368 * t + 5437) (by omega),
    s_val (10368 * t + 5437) (31104 * t + 16312) (by omega),
    s_val (31104 * t + 16312) (15552 * t + 8156) (by omega),
    s_val (15552 * t + 8156) (7776 * t + 4078) (by omega)]
  omega
lemma desc_4327 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4327) < 8192 * t + 4327 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4327) (24576 * t + 12982) (by omega),
    s_val (24576 * t + 12982) (12288 * t + 6491) (by omega),
    s_val (12288 * t + 6491) (36864 * t + 19474) (by omega),
    s_val (36864 * t + 19474) (18432 * t + 9737) (by omega),
    s_val (18432 * t + 9737) (55296 * t + 29212) (by omega),
    s_val (55296 * t + 29212) (27648 * t + 14606) (by omega),
    s_val (27648 * t + 14606) (13824 * t + 7303) (by omega),
    s_val (13824 * t + 7303) (41472 * t + 21910) (by omega),
    s_val (41472 * t + 21910) (20736 * t + 10955) (by omega),
    s_val (20736 * t + 10955) (62208 * t + 32866) (by omega),
    s_val (62208 * t + 32866) (31104 * t + 16433) (by omega),
    s_val (31104 * t + 16433) (93312 * t + 49300) (by omega),
    s_val (93312 * t + 49300) (46656 * t + 24650) (by omega),
    s_val (46656 * t + 24650) (23328 * t + 12325) (by omega),
    s_val (23328 * t + 12325) (69984 * t + 36976) (by omega),
    s_val (69984 * t + 36976) (34992 * t + 18488) (by omega),
    s_val (34992 * t + 18488) (17496 * t + 9244) (by omega),
    s_val (17496 * t + 9244) (8748 * t + 4622) (by omega),
    s_val (8748 * t + 4622) (4374 * t + 2311) (by omega)]
  omega
lemma desc_4359 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4359) < 8192 * t + 4359 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4359) (24576 * t + 13078) (by omega),
    s_val (24576 * t + 13078) (12288 * t + 6539) (by omega),
    s_val (12288 * t + 6539) (36864 * t + 19618) (by omega),
    s_val (36864 * t + 19618) (18432 * t + 9809) (by omega),
    s_val (18432 * t + 9809) (55296 * t + 29428) (by omega),
    s_val (55296 * t + 29428) (27648 * t + 14714) (by omega),
    s_val (27648 * t + 14714) (13824 * t + 7357) (by omega),
    s_val (13824 * t + 7357) (41472 * t + 22072) (by omega),
    s_val (41472 * t + 22072) (20736 * t + 11036) (by omega),
    s_val (20736 * t + 11036) (10368 * t + 5518) (by omega),
    s_val (10368 * t + 5518) (5184 * t + 2759) (by omega)]
  omega
lemma desc_4391 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4391) < 8192 * t + 4391 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4391) (24576 * t + 13174) (by omega),
    s_val (24576 * t + 13174) (12288 * t + 6587) (by omega),
    s_val (12288 * t + 6587) (36864 * t + 19762) (by omega),
    s_val (36864 * t + 19762) (18432 * t + 9881) (by omega),
    s_val (18432 * t + 9881) (55296 * t + 29644) (by omega),
    s_val (55296 * t + 29644) (27648 * t + 14822) (by omega),
    s_val (27648 * t + 14822) (13824 * t + 7411) (by omega),
    s_val (13824 * t + 7411) (41472 * t + 22234) (by omega),
    s_val (41472 * t + 22234) (20736 * t + 11117) (by omega),
    s_val (20736 * t + 11117) (62208 * t + 33352) (by omega),
    s_val (62208 * t + 33352) (31104 * t + 16676) (by omega),
    s_val (31104 * t + 16676) (15552 * t + 8338) (by omega),
    s_val (15552 * t + 8338) (7776 * t + 4169) (by omega)]
  omega
lemma desc_4455 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4455) < 8192 * t + 4455 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4455) (24576 * t + 13366) (by omega),
    s_val (24576 * t + 13366) (12288 * t + 6683) (by omega),
    s_val (12288 * t + 6683) (36864 * t + 20050) (by omega),
    s_val (36864 * t + 20050) (18432 * t + 10025) (by omega),
    s_val (18432 * t + 10025) (55296 * t + 30076) (by omega),
    s_val (55296 * t + 30076) (27648 * t + 15038) (by omega),
    s_val (27648 * t + 15038) (13824 * t + 7519) (by omega),
    s_val (13824 * t + 7519) (41472 * t + 22558) (by omega),
    s_val (41472 * t + 22558) (20736 * t + 11279) (by omega),
    s_val (20736 * t + 11279) (62208 * t + 33838) (by omega),
    s_val (62208 * t + 33838) (31104 * t + 16919) (by omega),
    s_val (31104 * t + 16919) (93312 * t + 50758) (by omega),
    s_val (93312 * t + 50758) (46656 * t + 25379) (by omega),
    s_val (46656 * t + 25379) (139968 * t + 76138) (by omega),
    s_val (139968 * t + 76138) (69984 * t + 38069) (by omega),
    s_val (69984 * t + 38069) (209952 * t + 114208) (by omega),
    s_val (209952 * t + 114208) (104976 * t + 57104) (by omega),
    s_val (104976 * t + 57104) (52488 * t + 28552) (by omega),
    s_val (52488 * t + 28552) (26244 * t + 14276) (by omega),
    s_val (26244 * t + 14276) (13122 * t + 7138) (by omega),
    s_val (13122 * t + 7138) (6561 * t + 3569) (by omega)]
  omega
lemma desc_4487 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4487) < 8192 * t + 4487 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4487) (24576 * t + 13462) (by omega),
    s_val (24576 * t + 13462) (12288 * t + 6731) (by omega),
    s_val (12288 * t + 6731) (36864 * t + 20194) (by omega),
    s_val (36864 * t + 20194) (18432 * t + 10097) (by omega),
    s_val (18432 * t + 10097) (55296 * t + 30292) (by omega),
    s_val (55296 * t + 30292) (27648 * t + 15146) (by omega),
    s_val (27648 * t + 15146) (13824 * t + 7573) (by omega),
    s_val (13824 * t + 7573) (41472 * t + 22720) (by omega),
    s_val (41472 * t + 22720) (20736 * t + 11360) (by omega),
    s_val (20736 * t + 11360) (10368 * t + 5680) (by omega),
    s_val (10368 * t + 5680) (5184 * t + 2840) (by omega)]
  omega
lemma desc_4519 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4519) < 8192 * t + 4519 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4519) (24576 * t + 13558) (by omega),
    s_val (24576 * t + 13558) (12288 * t + 6779) (by omega),
    s_val (12288 * t + 6779) (36864 * t + 20338) (by omega),
    s_val (36864 * t + 20338) (18432 * t + 10169) (by omega),
    s_val (18432 * t + 10169) (55296 * t + 30508) (by omega),
    s_val (55296 * t + 30508) (27648 * t + 15254) (by omega),
    s_val (27648 * t + 15254) (13824 * t + 7627) (by omega),
    s_val (13824 * t + 7627) (41472 * t + 22882) (by omega),
    s_val (41472 * t + 22882) (20736 * t + 11441) (by omega),
    s_val (20736 * t + 11441) (62208 * t + 34324) (by omega),
    s_val (62208 * t + 34324) (31104 * t + 17162) (by omega),
    s_val (31104 * t + 17162) (15552 * t + 8581) (by omega),
    s_val (15552 * t + 8581) (46656 * t + 25744) (by omega),
    s_val (46656 * t + 25744) (23328 * t + 12872) (by omega),
    s_val (23328 * t + 12872) (11664 * t + 6436) (by omega),
    s_val (11664 * t + 6436) (5832 * t + 3218) (by omega)]
  omega
lemma desc_4551 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4551) < 8192 * t + 4551 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4551) (24576 * t + 13654) (by omega),
    s_val (24576 * t + 13654) (12288 * t + 6827) (by omega),
    s_val (12288 * t + 6827) (36864 * t + 20482) (by omega),
    s_val (36864 * t + 20482) (18432 * t + 10241) (by omega),
    s_val (18432 * t + 10241) (55296 * t + 30724) (by omega),
    s_val (55296 * t + 30724) (27648 * t + 15362) (by omega),
    s_val (27648 * t + 15362) (13824 * t + 7681) (by omega),
    s_val (13824 * t + 7681) (41472 * t + 23044) (by omega),
    s_val (41472 * t + 23044) (20736 * t + 11522) (by omega),
    s_val (20736 * t + 11522) (10368 * t + 5761) (by omega),
    s_val (10368 * t + 5761) (31104 * t + 17284) (by omega),
    s_val (31104 * t + 17284) (15552 * t + 8642) (by omega),
    s_val (15552 * t + 8642) (7776 * t + 4321) (by omega)]
  omega
lemma desc_4615 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4615) < 8192 * t + 4615 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4615) (24576 * t + 13846) (by omega),
    s_val (24576 * t + 13846) (12288 * t + 6923) (by omega),
    s_val (12288 * t + 6923) (36864 * t + 20770) (by omega),
    s_val (36864 * t + 20770) (18432 * t + 10385) (by omega),
    s_val (18432 * t + 10385) (55296 * t + 31156) (by omega),
    s_val (55296 * t + 31156) (27648 * t + 15578) (by omega),
    s_val (27648 * t + 15578) (13824 * t + 7789) (by omega),
    s_val (13824 * t + 7789) (41472 * t + 23368) (by omega),
    s_val (41472 * t + 23368) (20736 * t + 11684) (by omega),
    s_val (20736 * t + 11684) (10368 * t + 5842) (by omega),
    s_val (10368 * t + 5842) (5184 * t + 2921) (by omega)]
  omega
lemma desc_4647 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4647) < 8192 * t + 4647 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4647) (24576 * t + 13942) (by omega),
    s_val (24576 * t + 13942) (12288 * t + 6971) (by omega),
    s_val (12288 * t + 6971) (36864 * t + 20914) (by omega),
    s_val (36864 * t + 20914) (18432 * t + 10457) (by omega),
    s_val (18432 * t + 10457) (55296 * t + 31372) (by omega),
    s_val (55296 * t + 31372) (27648 * t + 15686) (by omega),
    s_val (27648 * t + 15686) (13824 * t + 7843) (by omega),
    s_val (13824 * t + 7843) (41472 * t + 23530) (by omega),
    s_val (41472 * t + 23530) (20736 * t + 11765) (by omega),
    s_val (20736 * t + 11765) (62208 * t + 35296) (by omega),
    s_val (62208 * t + 35296) (31104 * t + 17648) (by omega),
    s_val (31104 * t + 17648) (15552 * t + 8824) (by omega),
    s_val (15552 * t + 8824) (7776 * t + 4412) (by omega)]
  omega
lemma desc_4679 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4679) < 8192 * t + 4679 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4679) (24576 * t + 14038) (by omega),
    s_val (24576 * t + 14038) (12288 * t + 7019) (by omega),
    s_val (12288 * t + 7019) (36864 * t + 21058) (by omega),
    s_val (36864 * t + 21058) (18432 * t + 10529) (by omega),
    s_val (18432 * t + 10529) (55296 * t + 31588) (by omega),
    s_val (55296 * t + 31588) (27648 * t + 15794) (by omega),
    s_val (27648 * t + 15794) (13824 * t + 7897) (by omega),
    s_val (13824 * t + 7897) (41472 * t + 23692) (by omega),
    s_val (41472 * t + 23692) (20736 * t + 11846) (by omega),
    s_val (20736 * t + 11846) (10368 * t + 5923) (by omega),
    s_val (10368 * t + 5923) (31104 * t + 17770) (by omega),
    s_val (31104 * t + 17770) (15552 * t + 8885) (by omega),
    s_val (15552 * t + 8885) (46656 * t + 26656) (by omega),
    s_val (46656 * t + 26656) (23328 * t + 13328) (by omega),
    s_val (23328 * t + 13328) (11664 * t + 6664) (by omega),
    s_val (11664 * t + 6664) (5832 * t + 3332) (by omega)]
  omega
lemma desc_4711 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4711) < 8192 * t + 4711 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4711) (24576 * t + 14134) (by omega),
    s_val (24576 * t + 14134) (12288 * t + 7067) (by omega),
    s_val (12288 * t + 7067) (36864 * t + 21202) (by omega),
    s_val (36864 * t + 21202) (18432 * t + 10601) (by omega),
    s_val (18432 * t + 10601) (55296 * t + 31804) (by omega),
    s_val (55296 * t + 31804) (27648 * t + 15902) (by omega),
    s_val (27648 * t + 15902) (13824 * t + 7951) (by omega),
    s_val (13824 * t + 7951) (41472 * t + 23854) (by omega),
    s_val (41472 * t + 23854) (20736 * t + 11927) (by omega),
    s_val (20736 * t + 11927) (62208 * t + 35782) (by omega),
    s_val (62208 * t + 35782) (31104 * t + 17891) (by omega),
    s_val (31104 * t + 17891) (93312 * t + 53674) (by omega),
    s_val (93312 * t + 53674) (46656 * t + 26837) (by omega),
    s_val (46656 * t + 26837) (139968 * t + 80512) (by omega),
    s_val (139968 * t + 80512) (69984 * t + 40256) (by omega),
    s_val (69984 * t + 40256) (34992 * t + 20128) (by omega),
    s_val (34992 * t + 20128) (17496 * t + 10064) (by omega),
    s_val (17496 * t + 10064) (8748 * t + 5032) (by omega),
    s_val (8748 * t + 5032) (4374 * t + 2516) (by omega)]
  omega
lemma desc_4743 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4743) < 8192 * t + 4743 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4743) (24576 * t + 14230) (by omega),
    s_val (24576 * t + 14230) (12288 * t + 7115) (by omega),
    s_val (12288 * t + 7115) (36864 * t + 21346) (by omega),
    s_val (36864 * t + 21346) (18432 * t + 10673) (by omega),
    s_val (18432 * t + 10673) (55296 * t + 32020) (by omega),
    s_val (55296 * t + 32020) (27648 * t + 16010) (by omega),
    s_val (27648 * t + 16010) (13824 * t + 8005) (by omega),
    s_val (13824 * t + 8005) (41472 * t + 24016) (by omega),
    s_val (41472 * t + 24016) (20736 * t + 12008) (by omega),
    s_val (20736 * t + 12008) (10368 * t + 6004) (by omega),
    s_val (10368 * t + 6004) (5184 * t + 3002) (by omega)]
  omega
lemma desc_4807 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4807) < 8192 * t + 4807 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4807) (24576 * t + 14422) (by omega),
    s_val (24576 * t + 14422) (12288 * t + 7211) (by omega),
    s_val (12288 * t + 7211) (36864 * t + 21634) (by omega),
    s_val (36864 * t + 21634) (18432 * t + 10817) (by omega),
    s_val (18432 * t + 10817) (55296 * t + 32452) (by omega),
    s_val (55296 * t + 32452) (27648 * t + 16226) (by omega),
    s_val (27648 * t + 16226) (13824 * t + 8113) (by omega),
    s_val (13824 * t + 8113) (41472 * t + 24340) (by omega),
    s_val (41472 * t + 24340) (20736 * t + 12170) (by omega),
    s_val (20736 * t + 12170) (10368 * t + 6085) (by omega),
    s_val (10368 * t + 6085) (31104 * t + 18256) (by omega),
    s_val (31104 * t + 18256) (15552 * t + 9128) (by omega),
    s_val (15552 * t + 9128) (7776 * t + 4564) (by omega)]
  omega
lemma desc_4871 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4871) < 8192 * t + 4871 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4871) (24576 * t + 14614) (by omega),
    s_val (24576 * t + 14614) (12288 * t + 7307) (by omega),
    s_val (12288 * t + 7307) (36864 * t + 21922) (by omega),
    s_val (36864 * t + 21922) (18432 * t + 10961) (by omega),
    s_val (18432 * t + 10961) (55296 * t + 32884) (by omega),
    s_val (55296 * t + 32884) (27648 * t + 16442) (by omega),
    s_val (27648 * t + 16442) (13824 * t + 8221) (by omega),
    s_val (13824 * t + 8221) (41472 * t + 24664) (by omega),
    s_val (41472 * t + 24664) (20736 * t + 12332) (by omega),
    s_val (20736 * t + 12332) (10368 * t + 6166) (by omega),
    s_val (10368 * t + 6166) (5184 * t + 3083) (by omega)]
  omega
lemma desc_4903 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4903) < 8192 * t + 4903 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4903) (24576 * t + 14710) (by omega),
    s_val (24576 * t + 14710) (12288 * t + 7355) (by omega),
    s_val (12288 * t + 7355) (36864 * t + 22066) (by omega),
    s_val (36864 * t + 22066) (18432 * t + 11033) (by omega),
    s_val (18432 * t + 11033) (55296 * t + 33100) (by omega),
    s_val (55296 * t + 33100) (27648 * t + 16550) (by omega),
    s_val (27648 * t + 16550) (13824 * t + 8275) (by omega),
    s_val (13824 * t + 8275) (41472 * t + 24826) (by omega),
    s_val (41472 * t + 24826) (20736 * t + 12413) (by omega),
    s_val (20736 * t + 12413) (62208 * t + 37240) (by omega),
    s_val (62208 * t + 37240) (31104 * t + 18620) (by omega),
    s_val (31104 * t + 18620) (15552 * t + 9310) (by omega),
    s_val (15552 * t + 9310) (7776 * t + 4655) (by omega)]
  omega
lemma desc_4999 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4999) < 8192 * t + 4999 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4999) (24576 * t + 14998) (by omega),
    s_val (24576 * t + 14998) (12288 * t + 7499) (by omega),
    s_val (12288 * t + 7499) (36864 * t + 22498) (by omega),
    s_val (36864 * t + 22498) (18432 * t + 11249) (by omega),
    s_val (18432 * t + 11249) (55296 * t + 33748) (by omega),
    s_val (55296 * t + 33748) (27648 * t + 16874) (by omega),
    s_val (27648 * t + 16874) (13824 * t + 8437) (by omega),
    s_val (13824 * t + 8437) (41472 * t + 25312) (by omega),
    s_val (41472 * t + 25312) (20736 * t + 12656) (by omega),
    s_val (20736 * t + 12656) (10368 * t + 6328) (by omega),
    s_val (10368 * t + 6328) (5184 * t + 3164) (by omega)]
  omega
lemma desc_5031 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5031) < 8192 * t + 5031 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5031) (24576 * t + 15094) (by omega),
    s_val (24576 * t + 15094) (12288 * t + 7547) (by omega),
    s_val (12288 * t + 7547) (36864 * t + 22642) (by omega),
    s_val (36864 * t + 22642) (18432 * t + 11321) (by omega),
    s_val (18432 * t + 11321) (55296 * t + 33964) (by omega),
    s_val (55296 * t + 33964) (27648 * t + 16982) (by omega),
    s_val (27648 * t + 16982) (13824 * t + 8491) (by omega),
    s_val (13824 * t + 8491) (41472 * t + 25474) (by omega),
    s_val (41472 * t + 25474) (20736 * t + 12737) (by omega),
    s_val (20736 * t + 12737) (62208 * t + 38212) (by omega),
    s_val (62208 * t + 38212) (31104 * t + 19106) (by omega),
    s_val (31104 * t + 19106) (15552 * t + 9553) (by omega),
    s_val (15552 * t + 9553) (46656 * t + 28660) (by omega),
    s_val (46656 * t + 28660) (23328 * t + 14330) (by omega),
    s_val (23328 * t + 14330) (11664 * t + 7165) (by omega),
    s_val (11664 * t + 7165) (34992 * t + 21496) (by omega),
    s_val (34992 * t + 21496) (17496 * t + 10748) (by omega),
    s_val (17496 * t + 10748) (8748 * t + 5374) (by omega),
    s_val (8748 * t + 5374) (4374 * t + 2687) (by omega)]
  omega
lemma desc_5063 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5063) < 8192 * t + 5063 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5063) (24576 * t + 15190) (by omega),
    s_val (24576 * t + 15190) (12288 * t + 7595) (by omega),
    s_val (12288 * t + 7595) (36864 * t + 22786) (by omega),
    s_val (36864 * t + 22786) (18432 * t + 11393) (by omega),
    s_val (18432 * t + 11393) (55296 * t + 34180) (by omega),
    s_val (55296 * t + 34180) (27648 * t + 17090) (by omega),
    s_val (27648 * t + 17090) (13824 * t + 8545) (by omega),
    s_val (13824 * t + 8545) (41472 * t + 25636) (by omega),
    s_val (41472 * t + 25636) (20736 * t + 12818) (by omega),
    s_val (20736 * t + 12818) (10368 * t + 6409) (by omega),
    s_val (10368 * t + 6409) (31104 * t + 19228) (by omega),
    s_val (31104 * t + 19228) (15552 * t + 9614) (by omega),
    s_val (15552 * t + 9614) (7776 * t + 4807) (by omega)]
  omega
lemma desc_5095 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5095) < 8192 * t + 5095 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5095) (24576 * t + 15286) (by omega),
    s_val (24576 * t + 15286) (12288 * t + 7643) (by omega),
    s_val (12288 * t + 7643) (36864 * t + 22930) (by omega),
    s_val (36864 * t + 22930) (18432 * t + 11465) (by omega),
    s_val (18432 * t + 11465) (55296 * t + 34396) (by omega),
    s_val (55296 * t + 34396) (27648 * t + 17198) (by omega),
    s_val (27648 * t + 17198) (13824 * t + 8599) (by omega),
    s_val (13824 * t + 8599) (41472 * t + 25798) (by omega),
    s_val (41472 * t + 25798) (20736 * t + 12899) (by omega),
    s_val (20736 * t + 12899) (62208 * t + 38698) (by omega),
    s_val (62208 * t + 38698) (31104 * t + 19349) (by omega),
    s_val (31104 * t + 19349) (93312 * t + 58048) (by omega),
    s_val (93312 * t + 58048) (46656 * t + 29024) (by omega),
    s_val (46656 * t + 29024) (23328 * t + 14512) (by omega),
    s_val (23328 * t + 14512) (11664 * t + 7256) (by omega),
    s_val (11664 * t + 7256) (5832 * t + 3628) (by omega)]
  omega
lemma desc_5127 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5127) < 8192 * t + 5127 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5127) (24576 * t + 15382) (by omega),
    s_val (24576 * t + 15382) (12288 * t + 7691) (by omega),
    s_val (12288 * t + 7691) (36864 * t + 23074) (by omega),
    s_val (36864 * t + 23074) (18432 * t + 11537) (by omega),
    s_val (18432 * t + 11537) (55296 * t + 34612) (by omega),
    s_val (55296 * t + 34612) (27648 * t + 17306) (by omega),
    s_val (27648 * t + 17306) (13824 * t + 8653) (by omega),
    s_val (13824 * t + 8653) (41472 * t + 25960) (by omega),
    s_val (41472 * t + 25960) (20736 * t + 12980) (by omega),
    s_val (20736 * t + 12980) (10368 * t + 6490) (by omega),
    s_val (10368 * t + 6490) (5184 * t + 3245) (by omega)]
  omega
lemma desc_5159 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5159) < 8192 * t + 5159 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5159) (24576 * t + 15478) (by omega),
    s_val (24576 * t + 15478) (12288 * t + 7739) (by omega),
    s_val (12288 * t + 7739) (36864 * t + 23218) (by omega),
    s_val (36864 * t + 23218) (18432 * t + 11609) (by omega),
    s_val (18432 * t + 11609) (55296 * t + 34828) (by omega),
    s_val (55296 * t + 34828) (27648 * t + 17414) (by omega),
    s_val (27648 * t + 17414) (13824 * t + 8707) (by omega),
    s_val (13824 * t + 8707) (41472 * t + 26122) (by omega),
    s_val (41472 * t + 26122) (20736 * t + 13061) (by omega),
    s_val (20736 * t + 13061) (62208 * t + 39184) (by omega),
    s_val (62208 * t + 39184) (31104 * t + 19592) (by omega),
    s_val (31104 * t + 19592) (15552 * t + 9796) (by omega),
    s_val (15552 * t + 9796) (7776 * t + 4898) (by omega)]
  omega
lemma desc_5191 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5191) < 8192 * t + 5191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5191) (24576 * t + 15574) (by omega),
    s_val (24576 * t + 15574) (12288 * t + 7787) (by omega),
    s_val (12288 * t + 7787) (36864 * t + 23362) (by omega),
    s_val (36864 * t + 23362) (18432 * t + 11681) (by omega),
    s_val (18432 * t + 11681) (55296 * t + 35044) (by omega),
    s_val (55296 * t + 35044) (27648 * t + 17522) (by omega),
    s_val (27648 * t + 17522) (13824 * t + 8761) (by omega),
    s_val (13824 * t + 8761) (41472 * t + 26284) (by omega),
    s_val (41472 * t + 26284) (20736 * t + 13142) (by omega),
    s_val (20736 * t + 13142) (10368 * t + 6571) (by omega),
    s_val (10368 * t + 6571) (31104 * t + 19714) (by omega),
    s_val (31104 * t + 19714) (15552 * t + 9857) (by omega),
    s_val (15552 * t + 9857) (46656 * t + 29572) (by omega),
    s_val (46656 * t + 29572) (23328 * t + 14786) (by omega),
    s_val (23328 * t + 14786) (11664 * t + 7393) (by omega),
    s_val (11664 * t + 7393) (34992 * t + 22180) (by omega),
    s_val (34992 * t + 22180) (17496 * t + 11090) (by omega),
    s_val (17496 * t + 11090) (8748 * t + 5545) (by omega),
    s_val (8748 * t + 5545) (26244 * t + 16636) (by omega),
    s_val (26244 * t + 16636) (13122 * t + 8318) (by omega),
    s_val (13122 * t + 8318) (6561 * t + 4159) (by omega)]
  omega
lemma desc_5255 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5255) < 8192 * t + 5255 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5255) (24576 * t + 15766) (by omega),
    s_val (24576 * t + 15766) (12288 * t + 7883) (by omega),
    s_val (12288 * t + 7883) (36864 * t + 23650) (by omega),
    s_val (36864 * t + 23650) (18432 * t + 11825) (by omega),
    s_val (18432 * t + 11825) (55296 * t + 35476) (by omega),
    s_val (55296 * t + 35476) (27648 * t + 17738) (by omega),
    s_val (27648 * t + 17738) (13824 * t + 8869) (by omega),
    s_val (13824 * t + 8869) (41472 * t + 26608) (by omega),
    s_val (41472 * t + 26608) (20736 * t + 13304) (by omega),
    s_val (20736 * t + 13304) (10368 * t + 6652) (by omega),
    s_val (10368 * t + 6652) (5184 * t + 3326) (by omega)]
  omega
lemma desc_5319 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5319) < 8192 * t + 5319 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5319) (24576 * t + 15958) (by omega),
    s_val (24576 * t + 15958) (12288 * t + 7979) (by omega),
    s_val (12288 * t + 7979) (36864 * t + 23938) (by omega),
    s_val (36864 * t + 23938) (18432 * t + 11969) (by omega),
    s_val (18432 * t + 11969) (55296 * t + 35908) (by omega),
    s_val (55296 * t + 35908) (27648 * t + 17954) (by omega),
    s_val (27648 * t + 17954) (13824 * t + 8977) (by omega),
    s_val (13824 * t + 8977) (41472 * t + 26932) (by omega),
    s_val (41472 * t + 26932) (20736 * t + 13466) (by omega),
    s_val (20736 * t + 13466) (10368 * t + 6733) (by omega),
    s_val (10368 * t + 6733) (31104 * t + 20200) (by omega),
    s_val (31104 * t + 20200) (15552 * t + 10100) (by omega),
    s_val (15552 * t + 10100) (7776 * t + 5050) (by omega)]
  omega
lemma desc_5383 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5383) < 8192 * t + 5383 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5383) (24576 * t + 16150) (by omega),
    s_val (24576 * t + 16150) (12288 * t + 8075) (by omega),
    s_val (12288 * t + 8075) (36864 * t + 24226) (by omega),
    s_val (36864 * t + 24226) (18432 * t + 12113) (by omega),
    s_val (18432 * t + 12113) (55296 * t + 36340) (by omega),
    s_val (55296 * t + 36340) (27648 * t + 18170) (by omega),
    s_val (27648 * t + 18170) (13824 * t + 9085) (by omega),
    s_val (13824 * t + 9085) (41472 * t + 27256) (by omega),
    s_val (41472 * t + 27256) (20736 * t + 13628) (by omega),
    s_val (20736 * t + 13628) (10368 * t + 6814) (by omega),
    s_val (10368 * t + 6814) (5184 * t + 3407) (by omega)]
  omega
lemma desc_5415 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5415) < 8192 * t + 5415 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5415) (24576 * t + 16246) (by omega),
    s_val (24576 * t + 16246) (12288 * t + 8123) (by omega),
    s_val (12288 * t + 8123) (36864 * t + 24370) (by omega),
    s_val (36864 * t + 24370) (18432 * t + 12185) (by omega),
    s_val (18432 * t + 12185) (55296 * t + 36556) (by omega),
    s_val (55296 * t + 36556) (27648 * t + 18278) (by omega),
    s_val (27648 * t + 18278) (13824 * t + 9139) (by omega),
    s_val (13824 * t + 9139) (41472 * t + 27418) (by omega),
    s_val (41472 * t + 27418) (20736 * t + 13709) (by omega),
    s_val (20736 * t + 13709) (62208 * t + 41128) (by omega),
    s_val (62208 * t + 41128) (31104 * t + 20564) (by omega),
    s_val (31104 * t + 20564) (15552 * t + 10282) (by omega),
    s_val (15552 * t + 10282) (7776 * t + 5141) (by omega)]
  omega
lemma desc_5511 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5511) < 8192 * t + 5511 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5511) (24576 * t + 16534) (by omega),
    s_val (24576 * t + 16534) (12288 * t + 8267) (by omega),
    s_val (12288 * t + 8267) (36864 * t + 24802) (by omega),
    s_val (36864 * t + 24802) (18432 * t + 12401) (by omega),
    s_val (18432 * t + 12401) (55296 * t + 37204) (by omega),
    s_val (55296 * t + 37204) (27648 * t + 18602) (by omega),
    s_val (27648 * t + 18602) (13824 * t + 9301) (by omega),
    s_val (13824 * t + 9301) (41472 * t + 27904) (by omega),
    s_val (41472 * t + 27904) (20736 * t + 13952) (by omega),
    s_val (20736 * t + 13952) (10368 * t + 6976) (by omega),
    s_val (10368 * t + 6976) (5184 * t + 3488) (by omega)]
  omega
lemma desc_5543 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5543) < 8192 * t + 5543 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5543) (24576 * t + 16630) (by omega),
    s_val (24576 * t + 16630) (12288 * t + 8315) (by omega),
    s_val (12288 * t + 8315) (36864 * t + 24946) (by omega),
    s_val (36864 * t + 24946) (18432 * t + 12473) (by omega),
    s_val (18432 * t + 12473) (55296 * t + 37420) (by omega),
    s_val (55296 * t + 37420) (27648 * t + 18710) (by omega),
    s_val (27648 * t + 18710) (13824 * t + 9355) (by omega),
    s_val (13824 * t + 9355) (41472 * t + 28066) (by omega),
    s_val (41472 * t + 28066) (20736 * t + 14033) (by omega),
    s_val (20736 * t + 14033) (62208 * t + 42100) (by omega),
    s_val (62208 * t + 42100) (31104 * t + 21050) (by omega),
    s_val (31104 * t + 21050) (15552 * t + 10525) (by omega),
    s_val (15552 * t + 10525) (46656 * t + 31576) (by omega),
    s_val (46656 * t + 31576) (23328 * t + 15788) (by omega),
    s_val (23328 * t + 15788) (11664 * t + 7894) (by omega),
    s_val (11664 * t + 7894) (5832 * t + 3947) (by omega)]
  omega
lemma desc_5575 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5575) < 8192 * t + 5575 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5575) (24576 * t + 16726) (by omega),
    s_val (24576 * t + 16726) (12288 * t + 8363) (by omega),
    s_val (12288 * t + 8363) (36864 * t + 25090) (by omega),
    s_val (36864 * t + 25090) (18432 * t + 12545) (by omega),
    s_val (18432 * t + 12545) (55296 * t + 37636) (by omega),
    s_val (55296 * t + 37636) (27648 * t + 18818) (by omega),
    s_val (27648 * t + 18818) (13824 * t + 9409) (by omega),
    s_val (13824 * t + 9409) (41472 * t + 28228) (by omega),
    s_val (41472 * t + 28228) (20736 * t + 14114) (by omega),
    s_val (20736 * t + 14114) (10368 * t + 7057) (by omega),
    s_val (10368 * t + 7057) (31104 * t + 21172) (by omega),
    s_val (31104 * t + 21172) (15552 * t + 10586) (by omega),
    s_val (15552 * t + 10586) (7776 * t + 5293) (by omega)]
  omega
lemma desc_5607 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5607) < 8192 * t + 5607 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5607) (24576 * t + 16822) (by omega),
    s_val (24576 * t + 16822) (12288 * t + 8411) (by omega),
    s_val (12288 * t + 8411) (36864 * t + 25234) (by omega),
    s_val (36864 * t + 25234) (18432 * t + 12617) (by omega),
    s_val (18432 * t + 12617) (55296 * t + 37852) (by omega),
    s_val (55296 * t + 37852) (27648 * t + 18926) (by omega),
    s_val (27648 * t + 18926) (13824 * t + 9463) (by omega),
    s_val (13824 * t + 9463) (41472 * t + 28390) (by omega),
    s_val (41472 * t + 28390) (20736 * t + 14195) (by omega),
    s_val (20736 * t + 14195) (62208 * t + 42586) (by omega),
    s_val (62208 * t + 42586) (31104 * t + 21293) (by omega),
    s_val (31104 * t + 21293) (93312 * t + 63880) (by omega),
    s_val (93312 * t + 63880) (46656 * t + 31940) (by omega),
    s_val (46656 * t + 31940) (23328 * t + 15970) (by omega),
    s_val (23328 * t + 15970) (11664 * t + 7985) (by omega),
    s_val (11664 * t + 7985) (34992 * t + 23956) (by omega),
    s_val (34992 * t + 23956) (17496 * t + 11978) (by omega),
    s_val (17496 * t + 11978) (8748 * t + 5989) (by omega),
    s_val (8748 * t + 5989) (26244 * t + 17968) (by omega),
    s_val (26244 * t + 17968) (13122 * t + 8984) (by omega),
    s_val (13122 * t + 8984) (6561 * t + 4492) (by omega)]
  omega
lemma desc_5639 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5639) < 8192 * t + 5639 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5639) (24576 * t + 16918) (by omega),
    s_val (24576 * t + 16918) (12288 * t + 8459) (by omega),
    s_val (12288 * t + 8459) (36864 * t + 25378) (by omega),
    s_val (36864 * t + 25378) (18432 * t + 12689) (by omega),
    s_val (18432 * t + 12689) (55296 * t + 38068) (by omega),
    s_val (55296 * t + 38068) (27648 * t + 19034) (by omega),
    s_val (27648 * t + 19034) (13824 * t + 9517) (by omega),
    s_val (13824 * t + 9517) (41472 * t + 28552) (by omega),
    s_val (41472 * t + 28552) (20736 * t + 14276) (by omega),
    s_val (20736 * t + 14276) (10368 * t + 7138) (by omega),
    s_val (10368 * t + 7138) (5184 * t + 3569) (by omega)]
  omega
lemma desc_5671 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5671) < 8192 * t + 5671 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5671) (24576 * t + 17014) (by omega),
    s_val (24576 * t + 17014) (12288 * t + 8507) (by omega),
    s_val (12288 * t + 8507) (36864 * t + 25522) (by omega),
    s_val (36864 * t + 25522) (18432 * t + 12761) (by omega),
    s_val (18432 * t + 12761) (55296 * t + 38284) (by omega),
    s_val (55296 * t + 38284) (27648 * t + 19142) (by omega),
    s_val (27648 * t + 19142) (13824 * t + 9571) (by omega),
    s_val (13824 * t + 9571) (41472 * t + 28714) (by omega),
    s_val (41472 * t + 28714) (20736 * t + 14357) (by omega),
    s_val (20736 * t + 14357) (62208 * t + 43072) (by omega),
    s_val (62208 * t + 43072) (31104 * t + 21536) (by omega),
    s_val (31104 * t + 21536) (15552 * t + 10768) (by omega),
    s_val (15552 * t + 10768) (7776 * t + 5384) (by omega)]
  omega
lemma desc_5703 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5703) < 8192 * t + 5703 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5703) (24576 * t + 17110) (by omega),
    s_val (24576 * t + 17110) (12288 * t + 8555) (by omega),
    s_val (12288 * t + 8555) (36864 * t + 25666) (by omega),
    s_val (36864 * t + 25666) (18432 * t + 12833) (by omega),
    s_val (18432 * t + 12833) (55296 * t + 38500) (by omega),
    s_val (55296 * t + 38500) (27648 * t + 19250) (by omega),
    s_val (27648 * t + 19250) (13824 * t + 9625) (by omega),
    s_val (13824 * t + 9625) (41472 * t + 28876) (by omega),
    s_val (41472 * t + 28876) (20736 * t + 14438) (by omega),
    s_val (20736 * t + 14438) (10368 * t + 7219) (by omega),
    s_val (10368 * t + 7219) (31104 * t + 21658) (by omega),
    s_val (31104 * t + 21658) (15552 * t + 10829) (by omega),
    s_val (15552 * t + 10829) (46656 * t + 32488) (by omega),
    s_val (46656 * t + 32488) (23328 * t + 16244) (by omega),
    s_val (23328 * t + 16244) (11664 * t + 8122) (by omega),
    s_val (11664 * t + 8122) (5832 * t + 4061) (by omega)]
  omega
lemma desc_5767 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5767) < 8192 * t + 5767 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5767) (24576 * t + 17302) (by omega),
    s_val (24576 * t + 17302) (12288 * t + 8651) (by omega),
    s_val (12288 * t + 8651) (36864 * t + 25954) (by omega),
    s_val (36864 * t + 25954) (18432 * t + 12977) (by omega),
    s_val (18432 * t + 12977) (55296 * t + 38932) (by omega),
    s_val (55296 * t + 38932) (27648 * t + 19466) (by omega),
    s_val (27648 * t + 19466) (13824 * t + 9733) (by omega),
    s_val (13824 * t + 9733) (41472 * t + 29200) (by omega),
    s_val (41472 * t + 29200) (20736 * t + 14600) (by omega),
    s_val (20736 * t + 14600) (10368 * t + 7300) (by omega),
    s_val (10368 * t + 7300) (5184 * t + 3650) (by omega)]
  omega
lemma desc_5799 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5799) < 8192 * t + 5799 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5799) (24576 * t + 17398) (by omega),
    s_val (24576 * t + 17398) (12288 * t + 8699) (by omega),
    s_val (12288 * t + 8699) (36864 * t + 26098) (by omega),
    s_val (36864 * t + 26098) (18432 * t + 13049) (by omega),
    s_val (18432 * t + 13049) (55296 * t + 39148) (by omega),
    s_val (55296 * t + 39148) (27648 * t + 19574) (by omega),
    s_val (27648 * t + 19574) (13824 * t + 9787) (by omega),
    s_val (13824 * t + 9787) (41472 * t + 29362) (by omega),
    s_val (41472 * t + 29362) (20736 * t + 14681) (by omega),
    s_val (20736 * t + 14681) (62208 * t + 44044) (by omega),
    s_val (62208 * t + 44044) (31104 * t + 22022) (by omega),
    s_val (31104 * t + 22022) (15552 * t + 11011) (by omega),
    s_val (15552 * t + 11011) (46656 * t + 33034) (by omega),
    s_val (46656 * t + 33034) (23328 * t + 16517) (by omega),
    s_val (23328 * t + 16517) (69984 * t + 49552) (by omega),
    s_val (69984 * t + 49552) (34992 * t + 24776) (by omega),
    s_val (34992 * t + 24776) (17496 * t + 12388) (by omega),
    s_val (17496 * t + 12388) (8748 * t + 6194) (by omega),
    s_val (8748 * t + 6194) (4374 * t + 3097) (by omega)]
  omega
lemma desc_5831 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5831) < 8192 * t + 5831 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5831) (24576 * t + 17494) (by omega),
    s_val (24576 * t + 17494) (12288 * t + 8747) (by omega),
    s_val (12288 * t + 8747) (36864 * t + 26242) (by omega),
    s_val (36864 * t + 26242) (18432 * t + 13121) (by omega),
    s_val (18432 * t + 13121) (55296 * t + 39364) (by omega),
    s_val (55296 * t + 39364) (27648 * t + 19682) (by omega),
    s_val (27648 * t + 19682) (13824 * t + 9841) (by omega),
    s_val (13824 * t + 9841) (41472 * t + 29524) (by omega),
    s_val (41472 * t + 29524) (20736 * t + 14762) (by omega),
    s_val (20736 * t + 14762) (10368 * t + 7381) (by omega),
    s_val (10368 * t + 7381) (31104 * t + 22144) (by omega),
    s_val (31104 * t + 22144) (15552 * t + 11072) (by omega),
    s_val (15552 * t + 11072) (7776 * t + 5536) (by omega)]
  omega
lemma desc_5895 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5895) < 8192 * t + 5895 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5895) (24576 * t + 17686) (by omega),
    s_val (24576 * t + 17686) (12288 * t + 8843) (by omega),
    s_val (12288 * t + 8843) (36864 * t + 26530) (by omega),
    s_val (36864 * t + 26530) (18432 * t + 13265) (by omega),
    s_val (18432 * t + 13265) (55296 * t + 39796) (by omega),
    s_val (55296 * t + 39796) (27648 * t + 19898) (by omega),
    s_val (27648 * t + 19898) (13824 * t + 9949) (by omega),
    s_val (13824 * t + 9949) (41472 * t + 29848) (by omega),
    s_val (41472 * t + 29848) (20736 * t + 14924) (by omega),
    s_val (20736 * t + 14924) (10368 * t + 7462) (by omega),
    s_val (10368 * t + 7462) (5184 * t + 3731) (by omega)]
  omega
lemma desc_5927 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5927) < 8192 * t + 5927 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5927) (24576 * t + 17782) (by omega),
    s_val (24576 * t + 17782) (12288 * t + 8891) (by omega),
    s_val (12288 * t + 8891) (36864 * t + 26674) (by omega),
    s_val (36864 * t + 26674) (18432 * t + 13337) (by omega),
    s_val (18432 * t + 13337) (55296 * t + 40012) (by omega),
    s_val (55296 * t + 40012) (27648 * t + 20006) (by omega),
    s_val (27648 * t + 20006) (13824 * t + 10003) (by omega),
    s_val (13824 * t + 10003) (41472 * t + 30010) (by omega),
    s_val (41472 * t + 30010) (20736 * t + 15005) (by omega),
    s_val (20736 * t + 15005) (62208 * t + 45016) (by omega),
    s_val (62208 * t + 45016) (31104 * t + 22508) (by omega),
    s_val (31104 * t + 22508) (15552 * t + 11254) (by omega),
    s_val (15552 * t + 11254) (7776 * t + 5627) (by omega)]
  omega
lemma desc_5959 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5959) < 8192 * t + 5959 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5959) (24576 * t + 17878) (by omega),
    s_val (24576 * t + 17878) (12288 * t + 8939) (by omega),
    s_val (12288 * t + 8939) (36864 * t + 26818) (by omega),
    s_val (36864 * t + 26818) (18432 * t + 13409) (by omega),
    s_val (18432 * t + 13409) (55296 * t + 40228) (by omega),
    s_val (55296 * t + 40228) (27648 * t + 20114) (by omega),
    s_val (27648 * t + 20114) (13824 * t + 10057) (by omega),
    s_val (13824 * t + 10057) (41472 * t + 30172) (by omega),
    s_val (41472 * t + 30172) (20736 * t + 15086) (by omega),
    s_val (20736 * t + 15086) (10368 * t + 7543) (by omega),
    s_val (10368 * t + 7543) (31104 * t + 22630) (by omega),
    s_val (31104 * t + 22630) (15552 * t + 11315) (by omega),
    s_val (15552 * t + 11315) (46656 * t + 33946) (by omega),
    s_val (46656 * t + 33946) (23328 * t + 16973) (by omega),
    s_val (23328 * t + 16973) (69984 * t + 50920) (by omega),
    s_val (69984 * t + 50920) (34992 * t + 25460) (by omega),
    s_val (34992 * t + 25460) (17496 * t + 12730) (by omega),
    s_val (17496 * t + 12730) (8748 * t + 6365) (by omega),
    s_val (8748 * t + 6365) (26244 * t + 19096) (by omega),
    s_val (26244 * t + 19096) (13122 * t + 9548) (by omega),
    s_val (13122 * t + 9548) (6561 * t + 4774) (by omega)]
  omega
lemma desc_6023 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6023) < 8192 * t + 6023 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6023) (24576 * t + 18070) (by omega),
    s_val (24576 * t + 18070) (12288 * t + 9035) (by omega),
    s_val (12288 * t + 9035) (36864 * t + 27106) (by omega),
    s_val (36864 * t + 27106) (18432 * t + 13553) (by omega),
    s_val (18432 * t + 13553) (55296 * t + 40660) (by omega),
    s_val (55296 * t + 40660) (27648 * t + 20330) (by omega),
    s_val (27648 * t + 20330) (13824 * t + 10165) (by omega),
    s_val (13824 * t + 10165) (41472 * t + 30496) (by omega),
    s_val (41472 * t + 30496) (20736 * t + 15248) (by omega),
    s_val (20736 * t + 15248) (10368 * t + 7624) (by omega),
    s_val (10368 * t + 7624) (5184 * t + 3812) (by omega)]
  omega
lemma desc_6087 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6087) < 8192 * t + 6087 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6087) (24576 * t + 18262) (by omega),
    s_val (24576 * t + 18262) (12288 * t + 9131) (by omega),
    s_val (12288 * t + 9131) (36864 * t + 27394) (by omega),
    s_val (36864 * t + 27394) (18432 * t + 13697) (by omega),
    s_val (18432 * t + 13697) (55296 * t + 41092) (by omega),
    s_val (55296 * t + 41092) (27648 * t + 20546) (by omega),
    s_val (27648 * t + 20546) (13824 * t + 10273) (by omega),
    s_val (13824 * t + 10273) (41472 * t + 30820) (by omega),
    s_val (41472 * t + 30820) (20736 * t + 15410) (by omega),
    s_val (20736 * t + 15410) (10368 * t + 7705) (by omega),
    s_val (10368 * t + 7705) (31104 * t + 23116) (by omega),
    s_val (31104 * t + 23116) (15552 * t + 11558) (by omega),
    s_val (15552 * t + 11558) (7776 * t + 5779) (by omega)]
  omega
lemma desc_6119 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6119) < 8192 * t + 6119 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6119) (24576 * t + 18358) (by omega),
    s_val (24576 * t + 18358) (12288 * t + 9179) (by omega),
    s_val (12288 * t + 9179) (36864 * t + 27538) (by omega),
    s_val (36864 * t + 27538) (18432 * t + 13769) (by omega),
    s_val (18432 * t + 13769) (55296 * t + 41308) (by omega),
    s_val (55296 * t + 41308) (27648 * t + 20654) (by omega),
    s_val (27648 * t + 20654) (13824 * t + 10327) (by omega),
    s_val (13824 * t + 10327) (41472 * t + 30982) (by omega),
    s_val (41472 * t + 30982) (20736 * t + 15491) (by omega),
    s_val (20736 * t + 15491) (62208 * t + 46474) (by omega),
    s_val (62208 * t + 46474) (31104 * t + 23237) (by omega),
    s_val (31104 * t + 23237) (93312 * t + 69712) (by omega),
    s_val (93312 * t + 69712) (46656 * t + 34856) (by omega),
    s_val (46656 * t + 34856) (23328 * t + 17428) (by omega),
    s_val (23328 * t + 17428) (11664 * t + 8714) (by omega),
    s_val (11664 * t + 8714) (5832 * t + 4357) (by omega)]
  omega
lemma desc_6151 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6151) < 8192 * t + 6151 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6151) (24576 * t + 18454) (by omega),
    s_val (24576 * t + 18454) (12288 * t + 9227) (by omega),
    s_val (12288 * t + 9227) (36864 * t + 27682) (by omega),
    s_val (36864 * t + 27682) (18432 * t + 13841) (by omega),
    s_val (18432 * t + 13841) (55296 * t + 41524) (by omega),
    s_val (55296 * t + 41524) (27648 * t + 20762) (by omega),
    s_val (27648 * t + 20762) (13824 * t + 10381) (by omega),
    s_val (13824 * t + 10381) (41472 * t + 31144) (by omega),
    s_val (41472 * t + 31144) (20736 * t + 15572) (by omega),
    s_val (20736 * t + 15572) (10368 * t + 7786) (by omega),
    s_val (10368 * t + 7786) (5184 * t + 3893) (by omega)]
  omega
lemma desc_6183 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6183) < 8192 * t + 6183 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6183) (24576 * t + 18550) (by omega),
    s_val (24576 * t + 18550) (12288 * t + 9275) (by omega),
    s_val (12288 * t + 9275) (36864 * t + 27826) (by omega),
    s_val (36864 * t + 27826) (18432 * t + 13913) (by omega),
    s_val (18432 * t + 13913) (55296 * t + 41740) (by omega),
    s_val (55296 * t + 41740) (27648 * t + 20870) (by omega),
    s_val (27648 * t + 20870) (13824 * t + 10435) (by omega),
    s_val (13824 * t + 10435) (41472 * t + 31306) (by omega),
    s_val (41472 * t + 31306) (20736 * t + 15653) (by omega),
    s_val (20736 * t + 15653) (62208 * t + 46960) (by omega),
    s_val (62208 * t + 46960) (31104 * t + 23480) (by omega),
    s_val (31104 * t + 23480) (15552 * t + 11740) (by omega),
    s_val (15552 * t + 11740) (7776 * t + 5870) (by omega)]
  omega
lemma desc_6215 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6215) < 8192 * t + 6215 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6215) (24576 * t + 18646) (by omega),
    s_val (24576 * t + 18646) (12288 * t + 9323) (by omega),
    s_val (12288 * t + 9323) (36864 * t + 27970) (by omega),
    s_val (36864 * t + 27970) (18432 * t + 13985) (by omega),
    s_val (18432 * t + 13985) (55296 * t + 41956) (by omega),
    s_val (55296 * t + 41956) (27648 * t + 20978) (by omega),
    s_val (27648 * t + 20978) (13824 * t + 10489) (by omega),
    s_val (13824 * t + 10489) (41472 * t + 31468) (by omega),
    s_val (41472 * t + 31468) (20736 * t + 15734) (by omega),
    s_val (20736 * t + 15734) (10368 * t + 7867) (by omega),
    s_val (10368 * t + 7867) (31104 * t + 23602) (by omega),
    s_val (31104 * t + 23602) (15552 * t + 11801) (by omega),
    s_val (15552 * t + 11801) (46656 * t + 35404) (by omega),
    s_val (46656 * t + 35404) (23328 * t + 17702) (by omega),
    s_val (23328 * t + 17702) (11664 * t + 8851) (by omega),
    s_val (11664 * t + 8851) (34992 * t + 26554) (by omega),
    s_val (34992 * t + 26554) (17496 * t + 13277) (by omega),
    s_val (17496 * t + 13277) (52488 * t + 39832) (by omega),
    s_val (52488 * t + 39832) (26244 * t + 19916) (by omega),
    s_val (26244 * t + 19916) (13122 * t + 9958) (by omega),
    s_val (13122 * t + 9958) (6561 * t + 4979) (by omega)]
  omega
lemma desc_6279 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6279) < 8192 * t + 6279 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6279) (24576 * t + 18838) (by omega),
    s_val (24576 * t + 18838) (12288 * t + 9419) (by omega),
    s_val (12288 * t + 9419) (36864 * t + 28258) (by omega),
    s_val (36864 * t + 28258) (18432 * t + 14129) (by omega),
    s_val (18432 * t + 14129) (55296 * t + 42388) (by omega),
    s_val (55296 * t + 42388) (27648 * t + 21194) (by omega),
    s_val (27648 * t + 21194) (13824 * t + 10597) (by omega),
    s_val (13824 * t + 10597) (41472 * t + 31792) (by omega),
    s_val (41472 * t + 31792) (20736 * t + 15896) (by omega),
    s_val (20736 * t + 15896) (10368 * t + 7948) (by omega),
    s_val (10368 * t + 7948) (5184 * t + 3974) (by omega)]
  omega
lemma desc_6343 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6343) < 8192 * t + 6343 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6343) (24576 * t + 19030) (by omega),
    s_val (24576 * t + 19030) (12288 * t + 9515) (by omega),
    s_val (12288 * t + 9515) (36864 * t + 28546) (by omega),
    s_val (36864 * t + 28546) (18432 * t + 14273) (by omega),
    s_val (18432 * t + 14273) (55296 * t + 42820) (by omega),
    s_val (55296 * t + 42820) (27648 * t + 21410) (by omega),
    s_val (27648 * t + 21410) (13824 * t + 10705) (by omega),
    s_val (13824 * t + 10705) (41472 * t + 32116) (by omega),
    s_val (41472 * t + 32116) (20736 * t + 16058) (by omega),
    s_val (20736 * t + 16058) (10368 * t + 8029) (by omega),
    s_val (10368 * t + 8029) (31104 * t + 24088) (by omega),
    s_val (31104 * t + 24088) (15552 * t + 12044) (by omega),
    s_val (15552 * t + 12044) (7776 * t + 6022) (by omega)]
  omega
lemma desc_6375 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6375) < 8192 * t + 6375 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6375) (24576 * t + 19126) (by omega),
    s_val (24576 * t + 19126) (12288 * t + 9563) (by omega),
    s_val (12288 * t + 9563) (36864 * t + 28690) (by omega),
    s_val (36864 * t + 28690) (18432 * t + 14345) (by omega),
    s_val (18432 * t + 14345) (55296 * t + 43036) (by omega),
    s_val (55296 * t + 43036) (27648 * t + 21518) (by omega),
    s_val (27648 * t + 21518) (13824 * t + 10759) (by omega),
    s_val (13824 * t + 10759) (41472 * t + 32278) (by omega),
    s_val (41472 * t + 32278) (20736 * t + 16139) (by omega),
    s_val (20736 * t + 16139) (62208 * t + 48418) (by omega),
    s_val (62208 * t + 48418) (31104 * t + 24209) (by omega),
    s_val (31104 * t + 24209) (93312 * t + 72628) (by omega),
    s_val (93312 * t + 72628) (46656 * t + 36314) (by omega),
    s_val (46656 * t + 36314) (23328 * t + 18157) (by omega),
    s_val (23328 * t + 18157) (69984 * t + 54472) (by omega),
    s_val (69984 * t + 54472) (34992 * t + 27236) (by omega),
    s_val (34992 * t + 27236) (17496 * t + 13618) (by omega),
    s_val (17496 * t + 13618) (8748 * t + 6809) (by omega),
    s_val (8748 * t + 6809) (26244 * t + 20428) (by omega),
    s_val (26244 * t + 20428) (13122 * t + 10214) (by omega),
    s_val (13122 * t + 10214) (6561 * t + 5107) (by omega)]
  omega
lemma desc_6407 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6407) < 8192 * t + 6407 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6407) (24576 * t + 19222) (by omega),
    s_val (24576 * t + 19222) (12288 * t + 9611) (by omega),
    s_val (12288 * t + 9611) (36864 * t + 28834) (by omega),
    s_val (36864 * t + 28834) (18432 * t + 14417) (by omega),
    s_val (18432 * t + 14417) (55296 * t + 43252) (by omega),
    s_val (55296 * t + 43252) (27648 * t + 21626) (by omega),
    s_val (27648 * t + 21626) (13824 * t + 10813) (by omega),
    s_val (13824 * t + 10813) (41472 * t + 32440) (by omega),
    s_val (41472 * t + 32440) (20736 * t + 16220) (by omega),
    s_val (20736 * t + 16220) (10368 * t + 8110) (by omega),
    s_val (10368 * t + 8110) (5184 * t + 4055) (by omega)]
  omega
lemma desc_6439 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6439) < 8192 * t + 6439 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6439) (24576 * t + 19318) (by omega),
    s_val (24576 * t + 19318) (12288 * t + 9659) (by omega),
    s_val (12288 * t + 9659) (36864 * t + 28978) (by omega),
    s_val (36864 * t + 28978) (18432 * t + 14489) (by omega),
    s_val (18432 * t + 14489) (55296 * t + 43468) (by omega),
    s_val (55296 * t + 43468) (27648 * t + 21734) (by omega),
    s_val (27648 * t + 21734) (13824 * t + 10867) (by omega),
    s_val (13824 * t + 10867) (41472 * t + 32602) (by omega),
    s_val (41472 * t + 32602) (20736 * t + 16301) (by omega),
    s_val (20736 * t + 16301) (62208 * t + 48904) (by omega),
    s_val (62208 * t + 48904) (31104 * t + 24452) (by omega),
    s_val (31104 * t + 24452) (15552 * t + 12226) (by omega),
    s_val (15552 * t + 12226) (7776 * t + 6113) (by omega)]
  omega
lemma desc_6535 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6535) < 8192 * t + 6535 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6535) (24576 * t + 19606) (by omega),
    s_val (24576 * t + 19606) (12288 * t + 9803) (by omega),
    s_val (12288 * t + 9803) (36864 * t + 29410) (by omega),
    s_val (36864 * t + 29410) (18432 * t + 14705) (by omega),
    s_val (18432 * t + 14705) (55296 * t + 44116) (by omega),
    s_val (55296 * t + 44116) (27648 * t + 22058) (by omega),
    s_val (27648 * t + 22058) (13824 * t + 11029) (by omega),
    s_val (13824 * t + 11029) (41472 * t + 33088) (by omega),
    s_val (41472 * t + 33088) (20736 * t + 16544) (by omega),
    s_val (20736 * t + 16544) (10368 * t + 8272) (by omega),
    s_val (10368 * t + 8272) (5184 * t + 4136) (by omega)]
  omega
lemma desc_6567 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6567) < 8192 * t + 6567 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6567) (24576 * t + 19702) (by omega),
    s_val (24576 * t + 19702) (12288 * t + 9851) (by omega),
    s_val (12288 * t + 9851) (36864 * t + 29554) (by omega),
    s_val (36864 * t + 29554) (18432 * t + 14777) (by omega),
    s_val (18432 * t + 14777) (55296 * t + 44332) (by omega),
    s_val (55296 * t + 44332) (27648 * t + 22166) (by omega),
    s_val (27648 * t + 22166) (13824 * t + 11083) (by omega),
    s_val (13824 * t + 11083) (41472 * t + 33250) (by omega),
    s_val (41472 * t + 33250) (20736 * t + 16625) (by omega),
    s_val (20736 * t + 16625) (62208 * t + 49876) (by omega),
    s_val (62208 * t + 49876) (31104 * t + 24938) (by omega),
    s_val (31104 * t + 24938) (15552 * t + 12469) (by omega),
    s_val (15552 * t + 12469) (46656 * t + 37408) (by omega),
    s_val (46656 * t + 37408) (23328 * t + 18704) (by omega),
    s_val (23328 * t + 18704) (11664 * t + 9352) (by omega),
    s_val (11664 * t + 9352) (5832 * t + 4676) (by omega)]
  omega
lemma desc_6599 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6599) < 8192 * t + 6599 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6599) (24576 * t + 19798) (by omega),
    s_val (24576 * t + 19798) (12288 * t + 9899) (by omega),
    s_val (12288 * t + 9899) (36864 * t + 29698) (by omega),
    s_val (36864 * t + 29698) (18432 * t + 14849) (by omega),
    s_val (18432 * t + 14849) (55296 * t + 44548) (by omega),
    s_val (55296 * t + 44548) (27648 * t + 22274) (by omega),
    s_val (27648 * t + 22274) (13824 * t + 11137) (by omega),
    s_val (13824 * t + 11137) (41472 * t + 33412) (by omega),
    s_val (41472 * t + 33412) (20736 * t + 16706) (by omega),
    s_val (20736 * t + 16706) (10368 * t + 8353) (by omega),
    s_val (10368 * t + 8353) (31104 * t + 25060) (by omega),
    s_val (31104 * t + 25060) (15552 * t + 12530) (by omega),
    s_val (15552 * t + 12530) (7776 * t + 6265) (by omega)]
  omega
lemma desc_6631 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6631) < 8192 * t + 6631 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6631) (24576 * t + 19894) (by omega),
    s_val (24576 * t + 19894) (12288 * t + 9947) (by omega),
    s_val (12288 * t + 9947) (36864 * t + 29842) (by omega),
    s_val (36864 * t + 29842) (18432 * t + 14921) (by omega),
    s_val (18432 * t + 14921) (55296 * t + 44764) (by omega),
    s_val (55296 * t + 44764) (27648 * t + 22382) (by omega),
    s_val (27648 * t + 22382) (13824 * t + 11191) (by omega),
    s_val (13824 * t + 11191) (41472 * t + 33574) (by omega),
    s_val (41472 * t + 33574) (20736 * t + 16787) (by omega),
    s_val (20736 * t + 16787) (62208 * t + 50362) (by omega),
    s_val (62208 * t + 50362) (31104 * t + 25181) (by omega),
    s_val (31104 * t + 25181) (93312 * t + 75544) (by omega),
    s_val (93312 * t + 75544) (46656 * t + 37772) (by omega),
    s_val (46656 * t + 37772) (23328 * t + 18886) (by omega),
    s_val (23328 * t + 18886) (11664 * t + 9443) (by omega),
    s_val (11664 * t + 9443) (34992 * t + 28330) (by omega),
    s_val (34992 * t + 28330) (17496 * t + 14165) (by omega),
    s_val (17496 * t + 14165) (52488 * t + 42496) (by omega),
    s_val (52488 * t + 42496) (26244 * t + 21248) (by omega),
    s_val (26244 * t + 21248) (13122 * t + 10624) (by omega),
    s_val (13122 * t + 10624) (6561 * t + 5312) (by omega)]
  omega
lemma desc_6663 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6663) < 8192 * t + 6663 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6663) (24576 * t + 19990) (by omega),
    s_val (24576 * t + 19990) (12288 * t + 9995) (by omega),
    s_val (12288 * t + 9995) (36864 * t + 29986) (by omega),
    s_val (36864 * t + 29986) (18432 * t + 14993) (by omega),
    s_val (18432 * t + 14993) (55296 * t + 44980) (by omega),
    s_val (55296 * t + 44980) (27648 * t + 22490) (by omega),
    s_val (27648 * t + 22490) (13824 * t + 11245) (by omega),
    s_val (13824 * t + 11245) (41472 * t + 33736) (by omega),
    s_val (41472 * t + 33736) (20736 * t + 16868) (by omega),
    s_val (20736 * t + 16868) (10368 * t + 8434) (by omega),
    s_val (10368 * t + 8434) (5184 * t + 4217) (by omega)]
  omega
lemma desc_6695 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6695) < 8192 * t + 6695 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6695) (24576 * t + 20086) (by omega),
    s_val (24576 * t + 20086) (12288 * t + 10043) (by omega),
    s_val (12288 * t + 10043) (36864 * t + 30130) (by omega),
    s_val (36864 * t + 30130) (18432 * t + 15065) (by omega),
    s_val (18432 * t + 15065) (55296 * t + 45196) (by omega),
    s_val (55296 * t + 45196) (27648 * t + 22598) (by omega),
    s_val (27648 * t + 22598) (13824 * t + 11299) (by omega),
    s_val (13824 * t + 11299) (41472 * t + 33898) (by omega),
    s_val (41472 * t + 33898) (20736 * t + 16949) (by omega),
    s_val (20736 * t + 16949) (62208 * t + 50848) (by omega),
    s_val (62208 * t + 50848) (31104 * t + 25424) (by omega),
    s_val (31104 * t + 25424) (15552 * t + 12712) (by omega),
    s_val (15552 * t + 12712) (7776 * t + 6356) (by omega)]
  omega
lemma desc_6727 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6727) < 8192 * t + 6727 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6727) (24576 * t + 20182) (by omega),
    s_val (24576 * t + 20182) (12288 * t + 10091) (by omega),
    s_val (12288 * t + 10091) (36864 * t + 30274) (by omega),
    s_val (36864 * t + 30274) (18432 * t + 15137) (by omega),
    s_val (18432 * t + 15137) (55296 * t + 45412) (by omega),
    s_val (55296 * t + 45412) (27648 * t + 22706) (by omega),
    s_val (27648 * t + 22706) (13824 * t + 11353) (by omega),
    s_val (13824 * t + 11353) (41472 * t + 34060) (by omega),
    s_val (41472 * t + 34060) (20736 * t + 17030) (by omega),
    s_val (20736 * t + 17030) (10368 * t + 8515) (by omega),
    s_val (10368 * t + 8515) (31104 * t + 25546) (by omega),
    s_val (31104 * t + 25546) (15552 * t + 12773) (by omega),
    s_val (15552 * t + 12773) (46656 * t + 38320) (by omega),
    s_val (46656 * t + 38320) (23328 * t + 19160) (by omega),
    s_val (23328 * t + 19160) (11664 * t + 9580) (by omega),
    s_val (11664 * t + 9580) (5832 * t + 4790) (by omega)]
  omega
lemma desc_6791 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6791) < 8192 * t + 6791 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6791) (24576 * t + 20374) (by omega),
    s_val (24576 * t + 20374) (12288 * t + 10187) (by omega),
    s_val (12288 * t + 10187) (36864 * t + 30562) (by omega),
    s_val (36864 * t + 30562) (18432 * t + 15281) (by omega),
    s_val (18432 * t + 15281) (55296 * t + 45844) (by omega),
    s_val (55296 * t + 45844) (27648 * t + 22922) (by omega),
    s_val (27648 * t + 22922) (13824 * t + 11461) (by omega),
    s_val (13824 * t + 11461) (41472 * t + 34384) (by omega),
    s_val (41472 * t + 34384) (20736 * t + 17192) (by omega),
    s_val (20736 * t + 17192) (10368 * t + 8596) (by omega),
    s_val (10368 * t + 8596) (5184 * t + 4298) (by omega)]
  omega
lemma desc_6855 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6855) < 8192 * t + 6855 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6855) (24576 * t + 20566) (by omega),
    s_val (24576 * t + 20566) (12288 * t + 10283) (by omega),
    s_val (12288 * t + 10283) (36864 * t + 30850) (by omega),
    s_val (36864 * t + 30850) (18432 * t + 15425) (by omega),
    s_val (18432 * t + 15425) (55296 * t + 46276) (by omega),
    s_val (55296 * t + 46276) (27648 * t + 23138) (by omega),
    s_val (27648 * t + 23138) (13824 * t + 11569) (by omega),
    s_val (13824 * t + 11569) (41472 * t + 34708) (by omega),
    s_val (41472 * t + 34708) (20736 * t + 17354) (by omega),
    s_val (20736 * t + 17354) (10368 * t + 8677) (by omega),
    s_val (10368 * t + 8677) (31104 * t + 26032) (by omega),
    s_val (31104 * t + 26032) (15552 * t + 13016) (by omega),
    s_val (15552 * t + 13016) (7776 * t + 6508) (by omega)]
  omega
lemma desc_6919 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6919) < 8192 * t + 6919 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6919) (24576 * t + 20758) (by omega),
    s_val (24576 * t + 20758) (12288 * t + 10379) (by omega),
    s_val (12288 * t + 10379) (36864 * t + 31138) (by omega),
    s_val (36864 * t + 31138) (18432 * t + 15569) (by omega),
    s_val (18432 * t + 15569) (55296 * t + 46708) (by omega),
    s_val (55296 * t + 46708) (27648 * t + 23354) (by omega),
    s_val (27648 * t + 23354) (13824 * t + 11677) (by omega),
    s_val (13824 * t + 11677) (41472 * t + 35032) (by omega),
    s_val (41472 * t + 35032) (20736 * t + 17516) (by omega),
    s_val (20736 * t + 17516) (10368 * t + 8758) (by omega),
    s_val (10368 * t + 8758) (5184 * t + 4379) (by omega)]
  omega
lemma desc_6951 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6951) < 8192 * t + 6951 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6951) (24576 * t + 20854) (by omega),
    s_val (24576 * t + 20854) (12288 * t + 10427) (by omega),
    s_val (12288 * t + 10427) (36864 * t + 31282) (by omega),
    s_val (36864 * t + 31282) (18432 * t + 15641) (by omega),
    s_val (18432 * t + 15641) (55296 * t + 46924) (by omega),
    s_val (55296 * t + 46924) (27648 * t + 23462) (by omega),
    s_val (27648 * t + 23462) (13824 * t + 11731) (by omega),
    s_val (13824 * t + 11731) (41472 * t + 35194) (by omega),
    s_val (41472 * t + 35194) (20736 * t + 17597) (by omega),
    s_val (20736 * t + 17597) (62208 * t + 52792) (by omega),
    s_val (62208 * t + 52792) (31104 * t + 26396) (by omega),
    s_val (31104 * t + 26396) (15552 * t + 13198) (by omega),
    s_val (15552 * t + 13198) (7776 * t + 6599) (by omega)]
  omega
lemma desc_6983 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6983) < 8192 * t + 6983 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6983) (24576 * t + 20950) (by omega),
    s_val (24576 * t + 20950) (12288 * t + 10475) (by omega),
    s_val (12288 * t + 10475) (36864 * t + 31426) (by omega),
    s_val (36864 * t + 31426) (18432 * t + 15713) (by omega),
    s_val (18432 * t + 15713) (55296 * t + 47140) (by omega),
    s_val (55296 * t + 47140) (27648 * t + 23570) (by omega),
    s_val (27648 * t + 23570) (13824 * t + 11785) (by omega),
    s_val (13824 * t + 11785) (41472 * t + 35356) (by omega),
    s_val (41472 * t + 35356) (20736 * t + 17678) (by omega),
    s_val (20736 * t + 17678) (10368 * t + 8839) (by omega),
    s_val (10368 * t + 8839) (31104 * t + 26518) (by omega),
    s_val (31104 * t + 26518) (15552 * t + 13259) (by omega),
    s_val (15552 * t + 13259) (46656 * t + 39778) (by omega),
    s_val (46656 * t + 39778) (23328 * t + 19889) (by omega),
    s_val (23328 * t + 19889) (69984 * t + 59668) (by omega),
    s_val (69984 * t + 59668) (34992 * t + 29834) (by omega),
    s_val (34992 * t + 29834) (17496 * t + 14917) (by omega),
    s_val (17496 * t + 14917) (52488 * t + 44752) (by omega),
    s_val (52488 * t + 44752) (26244 * t + 22376) (by omega),
    s_val (26244 * t + 22376) (13122 * t + 11188) (by omega),
    s_val (13122 * t + 11188) (6561 * t + 5594) (by omega)]
  omega
lemma desc_7047 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7047) < 8192 * t + 7047 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7047) (24576 * t + 21142) (by omega),
    s_val (24576 * t + 21142) (12288 * t + 10571) (by omega),
    s_val (12288 * t + 10571) (36864 * t + 31714) (by omega),
    s_val (36864 * t + 31714) (18432 * t + 15857) (by omega),
    s_val (18432 * t + 15857) (55296 * t + 47572) (by omega),
    s_val (55296 * t + 47572) (27648 * t + 23786) (by omega),
    s_val (27648 * t + 23786) (13824 * t + 11893) (by omega),
    s_val (13824 * t + 11893) (41472 * t + 35680) (by omega),
    s_val (41472 * t + 35680) (20736 * t + 17840) (by omega),
    s_val (20736 * t + 17840) (10368 * t + 8920) (by omega),
    s_val (10368 * t + 8920) (5184 * t + 4460) (by omega)]
  omega
lemma desc_7079 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7079) < 8192 * t + 7079 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7079) (24576 * t + 21238) (by omega),
    s_val (24576 * t + 21238) (12288 * t + 10619) (by omega),
    s_val (12288 * t + 10619) (36864 * t + 31858) (by omega),
    s_val (36864 * t + 31858) (18432 * t + 15929) (by omega),
    s_val (18432 * t + 15929) (55296 * t + 47788) (by omega),
    s_val (55296 * t + 47788) (27648 * t + 23894) (by omega),
    s_val (27648 * t + 23894) (13824 * t + 11947) (by omega),
    s_val (13824 * t + 11947) (41472 * t + 35842) (by omega),
    s_val (41472 * t + 35842) (20736 * t + 17921) (by omega),
    s_val (20736 * t + 17921) (62208 * t + 53764) (by omega),
    s_val (62208 * t + 53764) (31104 * t + 26882) (by omega),
    s_val (31104 * t + 26882) (15552 * t + 13441) (by omega),
    s_val (15552 * t + 13441) (46656 * t + 40324) (by omega),
    s_val (46656 * t + 40324) (23328 * t + 20162) (by omega),
    s_val (23328 * t + 20162) (11664 * t + 10081) (by omega),
    s_val (11664 * t + 10081) (34992 * t + 30244) (by omega),
    s_val (34992 * t + 30244) (17496 * t + 15122) (by omega),
    s_val (17496 * t + 15122) (8748 * t + 7561) (by omega),
    s_val (8748 * t + 7561) (26244 * t + 22684) (by omega),
    s_val (26244 * t + 22684) (13122 * t + 11342) (by omega),
    s_val (13122 * t + 11342) (6561 * t + 5671) (by omega)]
  omega
lemma desc_7111 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7111) < 8192 * t + 7111 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7111) (24576 * t + 21334) (by omega),
    s_val (24576 * t + 21334) (12288 * t + 10667) (by omega),
    s_val (12288 * t + 10667) (36864 * t + 32002) (by omega),
    s_val (36864 * t + 32002) (18432 * t + 16001) (by omega),
    s_val (18432 * t + 16001) (55296 * t + 48004) (by omega),
    s_val (55296 * t + 48004) (27648 * t + 24002) (by omega),
    s_val (27648 * t + 24002) (13824 * t + 12001) (by omega),
    s_val (13824 * t + 12001) (41472 * t + 36004) (by omega),
    s_val (41472 * t + 36004) (20736 * t + 18002) (by omega),
    s_val (20736 * t + 18002) (10368 * t + 9001) (by omega),
    s_val (10368 * t + 9001) (31104 * t + 27004) (by omega),
    s_val (31104 * t + 27004) (15552 * t + 13502) (by omega),
    s_val (15552 * t + 13502) (7776 * t + 6751) (by omega)]
  omega
lemma desc_7143 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7143) < 8192 * t + 7143 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7143) (24576 * t + 21430) (by omega),
    s_val (24576 * t + 21430) (12288 * t + 10715) (by omega),
    s_val (12288 * t + 10715) (36864 * t + 32146) (by omega),
    s_val (36864 * t + 32146) (18432 * t + 16073) (by omega),
    s_val (18432 * t + 16073) (55296 * t + 48220) (by omega),
    s_val (55296 * t + 48220) (27648 * t + 24110) (by omega),
    s_val (27648 * t + 24110) (13824 * t + 12055) (by omega),
    s_val (13824 * t + 12055) (41472 * t + 36166) (by omega),
    s_val (41472 * t + 36166) (20736 * t + 18083) (by omega),
    s_val (20736 * t + 18083) (62208 * t + 54250) (by omega),
    s_val (62208 * t + 54250) (31104 * t + 27125) (by omega),
    s_val (31104 * t + 27125) (93312 * t + 81376) (by omega),
    s_val (93312 * t + 81376) (46656 * t + 40688) (by omega),
    s_val (46656 * t + 40688) (23328 * t + 20344) (by omega),
    s_val (23328 * t + 20344) (11664 * t + 10172) (by omega),
    s_val (11664 * t + 10172) (5832 * t + 5086) (by omega)]
  omega
lemma desc_7175 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7175) < 8192 * t + 7175 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7175) (24576 * t + 21526) (by omega),
    s_val (24576 * t + 21526) (12288 * t + 10763) (by omega),
    s_val (12288 * t + 10763) (36864 * t + 32290) (by omega),
    s_val (36864 * t + 32290) (18432 * t + 16145) (by omega),
    s_val (18432 * t + 16145) (55296 * t + 48436) (by omega),
    s_val (55296 * t + 48436) (27648 * t + 24218) (by omega),
    s_val (27648 * t + 24218) (13824 * t + 12109) (by omega),
    s_val (13824 * t + 12109) (41472 * t + 36328) (by omega),
    s_val (41472 * t + 36328) (20736 * t + 18164) (by omega),
    s_val (20736 * t + 18164) (10368 * t + 9082) (by omega),
    s_val (10368 * t + 9082) (5184 * t + 4541) (by omega)]
  omega
lemma desc_7207 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7207) < 8192 * t + 7207 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7207) (24576 * t + 21622) (by omega),
    s_val (24576 * t + 21622) (12288 * t + 10811) (by omega),
    s_val (12288 * t + 10811) (36864 * t + 32434) (by omega),
    s_val (36864 * t + 32434) (18432 * t + 16217) (by omega),
    s_val (18432 * t + 16217) (55296 * t + 48652) (by omega),
    s_val (55296 * t + 48652) (27648 * t + 24326) (by omega),
    s_val (27648 * t + 24326) (13824 * t + 12163) (by omega),
    s_val (13824 * t + 12163) (41472 * t + 36490) (by omega),
    s_val (41472 * t + 36490) (20736 * t + 18245) (by omega),
    s_val (20736 * t + 18245) (62208 * t + 54736) (by omega),
    s_val (62208 * t + 54736) (31104 * t + 27368) (by omega),
    s_val (31104 * t + 27368) (15552 * t + 13684) (by omega),
    s_val (15552 * t + 13684) (7776 * t + 6842) (by omega)]
  omega
lemma desc_7239 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7239) < 8192 * t + 7239 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7239) (24576 * t + 21718) (by omega),
    s_val (24576 * t + 21718) (12288 * t + 10859) (by omega),
    s_val (12288 * t + 10859) (36864 * t + 32578) (by omega),
    s_val (36864 * t + 32578) (18432 * t + 16289) (by omega),
    s_val (18432 * t + 16289) (55296 * t + 48868) (by omega),
    s_val (55296 * t + 48868) (27648 * t + 24434) (by omega),
    s_val (27648 * t + 24434) (13824 * t + 12217) (by omega),
    s_val (13824 * t + 12217) (41472 * t + 36652) (by omega),
    s_val (41472 * t + 36652) (20736 * t + 18326) (by omega),
    s_val (20736 * t + 18326) (10368 * t + 9163) (by omega),
    s_val (10368 * t + 9163) (31104 * t + 27490) (by omega),
    s_val (31104 * t + 27490) (15552 * t + 13745) (by omega),
    s_val (15552 * t + 13745) (46656 * t + 41236) (by omega),
    s_val (46656 * t + 41236) (23328 * t + 20618) (by omega),
    s_val (23328 * t + 20618) (11664 * t + 10309) (by omega),
    s_val (11664 * t + 10309) (34992 * t + 30928) (by omega),
    s_val (34992 * t + 30928) (17496 * t + 15464) (by omega),
    s_val (17496 * t + 15464) (8748 * t + 7732) (by omega),
    s_val (8748 * t + 7732) (4374 * t + 3866) (by omega)]
  omega
lemma desc_7303 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7303) < 8192 * t + 7303 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7303) (24576 * t + 21910) (by omega),
    s_val (24576 * t + 21910) (12288 * t + 10955) (by omega),
    s_val (12288 * t + 10955) (36864 * t + 32866) (by omega),
    s_val (36864 * t + 32866) (18432 * t + 16433) (by omega),
    s_val (18432 * t + 16433) (55296 * t + 49300) (by omega),
    s_val (55296 * t + 49300) (27648 * t + 24650) (by omega),
    s_val (27648 * t + 24650) (13824 * t + 12325) (by omega),
    s_val (13824 * t + 12325) (41472 * t + 36976) (by omega),
    s_val (41472 * t + 36976) (20736 * t + 18488) (by omega),
    s_val (20736 * t + 18488) (10368 * t + 9244) (by omega),
    s_val (10368 * t + 9244) (5184 * t + 4622) (by omega)]
  omega
lemma desc_7367 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7367) < 8192 * t + 7367 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7367) (24576 * t + 22102) (by omega),
    s_val (24576 * t + 22102) (12288 * t + 11051) (by omega),
    s_val (12288 * t + 11051) (36864 * t + 33154) (by omega),
    s_val (36864 * t + 33154) (18432 * t + 16577) (by omega),
    s_val (18432 * t + 16577) (55296 * t + 49732) (by omega),
    s_val (55296 * t + 49732) (27648 * t + 24866) (by omega),
    s_val (27648 * t + 24866) (13824 * t + 12433) (by omega),
    s_val (13824 * t + 12433) (41472 * t + 37300) (by omega),
    s_val (41472 * t + 37300) (20736 * t + 18650) (by omega),
    s_val (20736 * t + 18650) (10368 * t + 9325) (by omega),
    s_val (10368 * t + 9325) (31104 * t + 27976) (by omega),
    s_val (31104 * t + 27976) (15552 * t + 13988) (by omega),
    s_val (15552 * t + 13988) (7776 * t + 6994) (by omega)]
  omega
lemma desc_7399 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7399) < 8192 * t + 7399 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7399) (24576 * t + 22198) (by omega),
    s_val (24576 * t + 22198) (12288 * t + 11099) (by omega),
    s_val (12288 * t + 11099) (36864 * t + 33298) (by omega),
    s_val (36864 * t + 33298) (18432 * t + 16649) (by omega),
    s_val (18432 * t + 16649) (55296 * t + 49948) (by omega),
    s_val (55296 * t + 49948) (27648 * t + 24974) (by omega),
    s_val (27648 * t + 24974) (13824 * t + 12487) (by omega),
    s_val (13824 * t + 12487) (41472 * t + 37462) (by omega),
    s_val (41472 * t + 37462) (20736 * t + 18731) (by omega),
    s_val (20736 * t + 18731) (62208 * t + 56194) (by omega),
    s_val (62208 * t + 56194) (31104 * t + 28097) (by omega),
    s_val (31104 * t + 28097) (93312 * t + 84292) (by omega),
    s_val (93312 * t + 84292) (46656 * t + 42146) (by omega),
    s_val (46656 * t + 42146) (23328 * t + 21073) (by omega),
    s_val (23328 * t + 21073) (69984 * t + 63220) (by omega),
    s_val (69984 * t + 63220) (34992 * t + 31610) (by omega),
    s_val (34992 * t + 31610) (17496 * t + 15805) (by omega),
    s_val (17496 * t + 15805) (52488 * t + 47416) (by omega),
    s_val (52488 * t + 47416) (26244 * t + 23708) (by omega),
    s_val (26244 * t + 23708) (13122 * t + 11854) (by omega),
    s_val (13122 * t + 11854) (6561 * t + 5927) (by omega)]
  omega
lemma desc_7431 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7431) < 8192 * t + 7431 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7431) (24576 * t + 22294) (by omega),
    s_val (24576 * t + 22294) (12288 * t + 11147) (by omega),
    s_val (12288 * t + 11147) (36864 * t + 33442) (by omega),
    s_val (36864 * t + 33442) (18432 * t + 16721) (by omega),
    s_val (18432 * t + 16721) (55296 * t + 50164) (by omega),
    s_val (55296 * t + 50164) (27648 * t + 25082) (by omega),
    s_val (27648 * t + 25082) (13824 * t + 12541) (by omega),
    s_val (13824 * t + 12541) (41472 * t + 37624) (by omega),
    s_val (41472 * t + 37624) (20736 * t + 18812) (by omega),
    s_val (20736 * t + 18812) (10368 * t + 9406) (by omega),
    s_val (10368 * t + 9406) (5184 * t + 4703) (by omega)]
  omega
lemma desc_7463 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7463) < 8192 * t + 7463 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7463) (24576 * t + 22390) (by omega),
    s_val (24576 * t + 22390) (12288 * t + 11195) (by omega),
    s_val (12288 * t + 11195) (36864 * t + 33586) (by omega),
    s_val (36864 * t + 33586) (18432 * t + 16793) (by omega),
    s_val (18432 * t + 16793) (55296 * t + 50380) (by omega),
    s_val (55296 * t + 50380) (27648 * t + 25190) (by omega),
    s_val (27648 * t + 25190) (13824 * t + 12595) (by omega),
    s_val (13824 * t + 12595) (41472 * t + 37786) (by omega),
    s_val (41472 * t + 37786) (20736 * t + 18893) (by omega),
    s_val (20736 * t + 18893) (62208 * t + 56680) (by omega),
    s_val (62208 * t + 56680) (31104 * t + 28340) (by omega),
    s_val (31104 * t + 28340) (15552 * t + 14170) (by omega),
    s_val (15552 * t + 14170) (7776 * t + 7085) (by omega)]
  omega
lemma desc_7495 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7495) < 8192 * t + 7495 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7495) (24576 * t + 22486) (by omega),
    s_val (24576 * t + 22486) (12288 * t + 11243) (by omega),
    s_val (12288 * t + 11243) (36864 * t + 33730) (by omega),
    s_val (36864 * t + 33730) (18432 * t + 16865) (by omega),
    s_val (18432 * t + 16865) (55296 * t + 50596) (by omega),
    s_val (55296 * t + 50596) (27648 * t + 25298) (by omega),
    s_val (27648 * t + 25298) (13824 * t + 12649) (by omega),
    s_val (13824 * t + 12649) (41472 * t + 37948) (by omega),
    s_val (41472 * t + 37948) (20736 * t + 18974) (by omega),
    s_val (20736 * t + 18974) (10368 * t + 9487) (by omega),
    s_val (10368 * t + 9487) (31104 * t + 28462) (by omega),
    s_val (31104 * t + 28462) (15552 * t + 14231) (by omega),
    s_val (15552 * t + 14231) (46656 * t + 42694) (by omega),
    s_val (46656 * t + 42694) (23328 * t + 21347) (by omega),
    s_val (23328 * t + 21347) (69984 * t + 64042) (by omega),
    s_val (69984 * t + 64042) (34992 * t + 32021) (by omega),
    s_val (34992 * t + 32021) (104976 * t + 96064) (by omega),
    s_val (104976 * t + 96064) (52488 * t + 48032) (by omega),
    s_val (52488 * t + 48032) (26244 * t + 24016) (by omega),
    s_val (26244 * t + 24016) (13122 * t + 12008) (by omega),
    s_val (13122 * t + 12008) (6561 * t + 6004) (by omega)]
  omega
lemma desc_7559 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7559) < 8192 * t + 7559 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7559) (24576 * t + 22678) (by omega),
    s_val (24576 * t + 22678) (12288 * t + 11339) (by omega),
    s_val (12288 * t + 11339) (36864 * t + 34018) (by omega),
    s_val (36864 * t + 34018) (18432 * t + 17009) (by omega),
    s_val (18432 * t + 17009) (55296 * t + 51028) (by omega),
    s_val (55296 * t + 51028) (27648 * t + 25514) (by omega),
    s_val (27648 * t + 25514) (13824 * t + 12757) (by omega),
    s_val (13824 * t + 12757) (41472 * t + 38272) (by omega),
    s_val (41472 * t + 38272) (20736 * t + 19136) (by omega),
    s_val (20736 * t + 19136) (10368 * t + 9568) (by omega),
    s_val (10368 * t + 9568) (5184 * t + 4784) (by omega)]
  omega
lemma desc_7591 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7591) < 8192 * t + 7591 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7591) (24576 * t + 22774) (by omega),
    s_val (24576 * t + 22774) (12288 * t + 11387) (by omega),
    s_val (12288 * t + 11387) (36864 * t + 34162) (by omega),
    s_val (36864 * t + 34162) (18432 * t + 17081) (by omega),
    s_val (18432 * t + 17081) (55296 * t + 51244) (by omega),
    s_val (55296 * t + 51244) (27648 * t + 25622) (by omega),
    s_val (27648 * t + 25622) (13824 * t + 12811) (by omega),
    s_val (13824 * t + 12811) (41472 * t + 38434) (by omega),
    s_val (41472 * t + 38434) (20736 * t + 19217) (by omega),
    s_val (20736 * t + 19217) (62208 * t + 57652) (by omega),
    s_val (62208 * t + 57652) (31104 * t + 28826) (by omega),
    s_val (31104 * t + 28826) (15552 * t + 14413) (by omega),
    s_val (15552 * t + 14413) (46656 * t + 43240) (by omega),
    s_val (46656 * t + 43240) (23328 * t + 21620) (by omega),
    s_val (23328 * t + 21620) (11664 * t + 10810) (by omega),
    s_val (11664 * t + 10810) (5832 * t + 5405) (by omega)]
  omega
lemma desc_7623 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7623) < 8192 * t + 7623 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7623) (24576 * t + 22870) (by omega),
    s_val (24576 * t + 22870) (12288 * t + 11435) (by omega),
    s_val (12288 * t + 11435) (36864 * t + 34306) (by omega),
    s_val (36864 * t + 34306) (18432 * t + 17153) (by omega),
    s_val (18432 * t + 17153) (55296 * t + 51460) (by omega),
    s_val (55296 * t + 51460) (27648 * t + 25730) (by omega),
    s_val (27648 * t + 25730) (13824 * t + 12865) (by omega),
    s_val (13824 * t + 12865) (41472 * t + 38596) (by omega),
    s_val (41472 * t + 38596) (20736 * t + 19298) (by omega),
    s_val (20736 * t + 19298) (10368 * t + 9649) (by omega),
    s_val (10368 * t + 9649) (31104 * t + 28948) (by omega),
    s_val (31104 * t + 28948) (15552 * t + 14474) (by omega),
    s_val (15552 * t + 14474) (7776 * t + 7237) (by omega)]
  omega
lemma desc_7655 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7655) < 8192 * t + 7655 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7655) (24576 * t + 22966) (by omega),
    s_val (24576 * t + 22966) (12288 * t + 11483) (by omega),
    s_val (12288 * t + 11483) (36864 * t + 34450) (by omega),
    s_val (36864 * t + 34450) (18432 * t + 17225) (by omega),
    s_val (18432 * t + 17225) (55296 * t + 51676) (by omega),
    s_val (55296 * t + 51676) (27648 * t + 25838) (by omega),
    s_val (27648 * t + 25838) (13824 * t + 12919) (by omega),
    s_val (13824 * t + 12919) (41472 * t + 38758) (by omega),
    s_val (41472 * t + 38758) (20736 * t + 19379) (by omega),
    s_val (20736 * t + 19379) (62208 * t + 58138) (by omega),
    s_val (62208 * t + 58138) (31104 * t + 29069) (by omega),
    s_val (31104 * t + 29069) (93312 * t + 87208) (by omega),
    s_val (93312 * t + 87208) (46656 * t + 43604) (by omega),
    s_val (46656 * t + 43604) (23328 * t + 21802) (by omega),
    s_val (23328 * t + 21802) (11664 * t + 10901) (by omega),
    s_val (11664 * t + 10901) (34992 * t + 32704) (by omega),
    s_val (34992 * t + 32704) (17496 * t + 16352) (by omega),
    s_val (17496 * t + 16352) (8748 * t + 8176) (by omega),
    s_val (8748 * t + 8176) (4374 * t + 4088) (by omega)]
  omega
lemma desc_7687 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7687) < 8192 * t + 7687 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7687) (24576 * t + 23062) (by omega),
    s_val (24576 * t + 23062) (12288 * t + 11531) (by omega),
    s_val (12288 * t + 11531) (36864 * t + 34594) (by omega),
    s_val (36864 * t + 34594) (18432 * t + 17297) (by omega),
    s_val (18432 * t + 17297) (55296 * t + 51892) (by omega),
    s_val (55296 * t + 51892) (27648 * t + 25946) (by omega),
    s_val (27648 * t + 25946) (13824 * t + 12973) (by omega),
    s_val (13824 * t + 12973) (41472 * t + 38920) (by omega),
    s_val (41472 * t + 38920) (20736 * t + 19460) (by omega),
    s_val (20736 * t + 19460) (10368 * t + 9730) (by omega),
    s_val (10368 * t + 9730) (5184 * t + 4865) (by omega)]
  omega
lemma desc_7719 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7719) < 8192 * t + 7719 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7719) (24576 * t + 23158) (by omega),
    s_val (24576 * t + 23158) (12288 * t + 11579) (by omega),
    s_val (12288 * t + 11579) (36864 * t + 34738) (by omega),
    s_val (36864 * t + 34738) (18432 * t + 17369) (by omega),
    s_val (18432 * t + 17369) (55296 * t + 52108) (by omega),
    s_val (55296 * t + 52108) (27648 * t + 26054) (by omega),
    s_val (27648 * t + 26054) (13824 * t + 13027) (by omega),
    s_val (13824 * t + 13027) (41472 * t + 39082) (by omega),
    s_val (41472 * t + 39082) (20736 * t + 19541) (by omega),
    s_val (20736 * t + 19541) (62208 * t + 58624) (by omega),
    s_val (62208 * t + 58624) (31104 * t + 29312) (by omega),
    s_val (31104 * t + 29312) (15552 * t + 14656) (by omega),
    s_val (15552 * t + 14656) (7776 * t + 7328) (by omega)]
  omega
lemma desc_7751 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7751) < 8192 * t + 7751 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7751) (24576 * t + 23254) (by omega),
    s_val (24576 * t + 23254) (12288 * t + 11627) (by omega),
    s_val (12288 * t + 11627) (36864 * t + 34882) (by omega),
    s_val (36864 * t + 34882) (18432 * t + 17441) (by omega),
    s_val (18432 * t + 17441) (55296 * t + 52324) (by omega),
    s_val (55296 * t + 52324) (27648 * t + 26162) (by omega),
    s_val (27648 * t + 26162) (13824 * t + 13081) (by omega),
    s_val (13824 * t + 13081) (41472 * t + 39244) (by omega),
    s_val (41472 * t + 39244) (20736 * t + 19622) (by omega),
    s_val (20736 * t + 19622) (10368 * t + 9811) (by omega),
    s_val (10368 * t + 9811) (31104 * t + 29434) (by omega),
    s_val (31104 * t + 29434) (15552 * t + 14717) (by omega),
    s_val (15552 * t + 14717) (46656 * t + 44152) (by omega),
    s_val (46656 * t + 44152) (23328 * t + 22076) (by omega),
    s_val (23328 * t + 22076) (11664 * t + 11038) (by omega),
    s_val (11664 * t + 11038) (5832 * t + 5519) (by omega)]
  omega
lemma desc_7815 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7815) < 8192 * t + 7815 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7815) (24576 * t + 23446) (by omega),
    s_val (24576 * t + 23446) (12288 * t + 11723) (by omega),
    s_val (12288 * t + 11723) (36864 * t + 35170) (by omega),
    s_val (36864 * t + 35170) (18432 * t + 17585) (by omega),
    s_val (18432 * t + 17585) (55296 * t + 52756) (by omega),
    s_val (55296 * t + 52756) (27648 * t + 26378) (by omega),
    s_val (27648 * t + 26378) (13824 * t + 13189) (by omega),
    s_val (13824 * t + 13189) (41472 * t + 39568) (by omega),
    s_val (41472 * t + 39568) (20736 * t + 19784) (by omega),
    s_val (20736 * t + 19784) (10368 * t + 9892) (by omega),
    s_val (10368 * t + 9892) (5184 * t + 4946) (by omega)]
  omega
lemma desc_7847 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7847) < 8192 * t + 7847 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7847) (24576 * t + 23542) (by omega),
    s_val (24576 * t + 23542) (12288 * t + 11771) (by omega),
    s_val (12288 * t + 11771) (36864 * t + 35314) (by omega),
    s_val (36864 * t + 35314) (18432 * t + 17657) (by omega),
    s_val (18432 * t + 17657) (55296 * t + 52972) (by omega),
    s_val (55296 * t + 52972) (27648 * t + 26486) (by omega),
    s_val (27648 * t + 26486) (13824 * t + 13243) (by omega),
    s_val (13824 * t + 13243) (41472 * t + 39730) (by omega),
    s_val (41472 * t + 39730) (20736 * t + 19865) (by omega),
    s_val (20736 * t + 19865) (62208 * t + 59596) (by omega),
    s_val (62208 * t + 59596) (31104 * t + 29798) (by omega),
    s_val (31104 * t + 29798) (15552 * t + 14899) (by omega),
    s_val (15552 * t + 14899) (46656 * t + 44698) (by omega),
    s_val (46656 * t + 44698) (23328 * t + 22349) (by omega),
    s_val (23328 * t + 22349) (69984 * t + 67048) (by omega),
    s_val (69984 * t + 67048) (34992 * t + 33524) (by omega),
    s_val (34992 * t + 33524) (17496 * t + 16762) (by omega),
    s_val (17496 * t + 16762) (8748 * t + 8381) (by omega),
    s_val (8748 * t + 8381) (26244 * t + 25144) (by omega),
    s_val (26244 * t + 25144) (13122 * t + 12572) (by omega),
    s_val (13122 * t + 12572) (6561 * t + 6286) (by omega)]
  omega
lemma desc_7879 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7879) < 8192 * t + 7879 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7879) (24576 * t + 23638) (by omega),
    s_val (24576 * t + 23638) (12288 * t + 11819) (by omega),
    s_val (12288 * t + 11819) (36864 * t + 35458) (by omega),
    s_val (36864 * t + 35458) (18432 * t + 17729) (by omega),
    s_val (18432 * t + 17729) (55296 * t + 53188) (by omega),
    s_val (55296 * t + 53188) (27648 * t + 26594) (by omega),
    s_val (27648 * t + 26594) (13824 * t + 13297) (by omega),
    s_val (13824 * t + 13297) (41472 * t + 39892) (by omega),
    s_val (41472 * t + 39892) (20736 * t + 19946) (by omega),
    s_val (20736 * t + 19946) (10368 * t + 9973) (by omega),
    s_val (10368 * t + 9973) (31104 * t + 29920) (by omega),
    s_val (31104 * t + 29920) (15552 * t + 14960) (by omega),
    s_val (15552 * t + 14960) (7776 * t + 7480) (by omega)]
  omega
lemma desc_7911 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7911) < 8192 * t + 7911 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7911) (24576 * t + 23734) (by omega),
    s_val (24576 * t + 23734) (12288 * t + 11867) (by omega),
    s_val (12288 * t + 11867) (36864 * t + 35602) (by omega),
    s_val (36864 * t + 35602) (18432 * t + 17801) (by omega),
    s_val (18432 * t + 17801) (55296 * t + 53404) (by omega),
    s_val (55296 * t + 53404) (27648 * t + 26702) (by omega),
    s_val (27648 * t + 26702) (13824 * t + 13351) (by omega),
    s_val (13824 * t + 13351) (41472 * t + 40054) (by omega),
    s_val (41472 * t + 40054) (20736 * t + 20027) (by omega),
    s_val (20736 * t + 20027) (62208 * t + 60082) (by omega),
    s_val (62208 * t + 60082) (31104 * t + 30041) (by omega),
    s_val (31104 * t + 30041) (93312 * t + 90124) (by omega),
    s_val (93312 * t + 90124) (46656 * t + 45062) (by omega),
    s_val (46656 * t + 45062) (23328 * t + 22531) (by omega),
    s_val (23328 * t + 22531) (69984 * t + 67594) (by omega),
    s_val (69984 * t + 67594) (34992 * t + 33797) (by omega),
    s_val (34992 * t + 33797) (104976 * t + 101392) (by omega),
    s_val (104976 * t + 101392) (52488 * t + 50696) (by omega),
    s_val (52488 * t + 50696) (26244 * t + 25348) (by omega),
    s_val (26244 * t + 25348) (13122 * t + 12674) (by omega),
    s_val (13122 * t + 12674) (6561 * t + 6337) (by omega)]
  omega
lemma desc_7943 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7943) < 8192 * t + 7943 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7943) (24576 * t + 23830) (by omega),
    s_val (24576 * t + 23830) (12288 * t + 11915) (by omega),
    s_val (12288 * t + 11915) (36864 * t + 35746) (by omega),
    s_val (36864 * t + 35746) (18432 * t + 17873) (by omega),
    s_val (18432 * t + 17873) (55296 * t + 53620) (by omega),
    s_val (55296 * t + 53620) (27648 * t + 26810) (by omega),
    s_val (27648 * t + 26810) (13824 * t + 13405) (by omega),
    s_val (13824 * t + 13405) (41472 * t + 40216) (by omega),
    s_val (41472 * t + 40216) (20736 * t + 20108) (by omega),
    s_val (20736 * t + 20108) (10368 * t + 10054) (by omega),
    s_val (10368 * t + 10054) (5184 * t + 5027) (by omega)]
  omega
lemma desc_7975 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7975) < 8192 * t + 7975 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7975) (24576 * t + 23926) (by omega),
    s_val (24576 * t + 23926) (12288 * t + 11963) (by omega),
    s_val (12288 * t + 11963) (36864 * t + 35890) (by omega),
    s_val (36864 * t + 35890) (18432 * t + 17945) (by omega),
    s_val (18432 * t + 17945) (55296 * t + 53836) (by omega),
    s_val (55296 * t + 53836) (27648 * t + 26918) (by omega),
    s_val (27648 * t + 26918) (13824 * t + 13459) (by omega),
    s_val (13824 * t + 13459) (41472 * t + 40378) (by omega),
    s_val (41472 * t + 40378) (20736 * t + 20189) (by omega),
    s_val (20736 * t + 20189) (62208 * t + 60568) (by omega),
    s_val (62208 * t + 60568) (31104 * t + 30284) (by omega),
    s_val (31104 * t + 30284) (15552 * t + 15142) (by omega),
    s_val (15552 * t + 15142) (7776 * t + 7571) (by omega)]
  omega
lemma desc_8007 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8007) < 8192 * t + 8007 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8007) (24576 * t + 24022) (by omega),
    s_val (24576 * t + 24022) (12288 * t + 12011) (by omega),
    s_val (12288 * t + 12011) (36864 * t + 36034) (by omega),
    s_val (36864 * t + 36034) (18432 * t + 18017) (by omega),
    s_val (18432 * t + 18017) (55296 * t + 54052) (by omega),
    s_val (55296 * t + 54052) (27648 * t + 27026) (by omega),
    s_val (27648 * t + 27026) (13824 * t + 13513) (by omega),
    s_val (13824 * t + 13513) (41472 * t + 40540) (by omega),
    s_val (41472 * t + 40540) (20736 * t + 20270) (by omega),
    s_val (20736 * t + 20270) (10368 * t + 10135) (by omega),
    s_val (10368 * t + 10135) (31104 * t + 30406) (by omega),
    s_val (31104 * t + 30406) (15552 * t + 15203) (by omega),
    s_val (15552 * t + 15203) (46656 * t + 45610) (by omega),
    s_val (46656 * t + 45610) (23328 * t + 22805) (by omega),
    s_val (23328 * t + 22805) (69984 * t + 68416) (by omega),
    s_val (69984 * t + 68416) (34992 * t + 34208) (by omega),
    s_val (34992 * t + 34208) (17496 * t + 17104) (by omega),
    s_val (17496 * t + 17104) (8748 * t + 8552) (by omega),
    s_val (8748 * t + 8552) (4374 * t + 4276) (by omega)]
  omega
lemma desc_8071 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8071) < 8192 * t + 8071 := by
  refine ⟨11, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8071) (24576 * t + 24214) (by omega),
    s_val (24576 * t + 24214) (12288 * t + 12107) (by omega),
    s_val (12288 * t + 12107) (36864 * t + 36322) (by omega),
    s_val (36864 * t + 36322) (18432 * t + 18161) (by omega),
    s_val (18432 * t + 18161) (55296 * t + 54484) (by omega),
    s_val (55296 * t + 54484) (27648 * t + 27242) (by omega),
    s_val (27648 * t + 27242) (13824 * t + 13621) (by omega),
    s_val (13824 * t + 13621) (41472 * t + 40864) (by omega),
    s_val (41472 * t + 40864) (20736 * t + 20432) (by omega),
    s_val (20736 * t + 20432) (10368 * t + 10216) (by omega),
    s_val (10368 * t + 10216) (5184 * t + 5108) (by omega)]
  omega
lemma desc_8103 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8103) < 8192 * t + 8103 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8103) (24576 * t + 24310) (by omega),
    s_val (24576 * t + 24310) (12288 * t + 12155) (by omega),
    s_val (12288 * t + 12155) (36864 * t + 36466) (by omega),
    s_val (36864 * t + 36466) (18432 * t + 18233) (by omega),
    s_val (18432 * t + 18233) (55296 * t + 54700) (by omega),
    s_val (55296 * t + 54700) (27648 * t + 27350) (by omega),
    s_val (27648 * t + 27350) (13824 * t + 13675) (by omega),
    s_val (13824 * t + 13675) (41472 * t + 41026) (by omega),
    s_val (41472 * t + 41026) (20736 * t + 20513) (by omega),
    s_val (20736 * t + 20513) (62208 * t + 61540) (by omega),
    s_val (62208 * t + 61540) (31104 * t + 30770) (by omega),
    s_val (31104 * t + 30770) (15552 * t + 15385) (by omega),
    s_val (15552 * t + 15385) (46656 * t + 46156) (by omega),
    s_val (46656 * t + 46156) (23328 * t + 23078) (by omega),
    s_val (23328 * t + 23078) (11664 * t + 11539) (by omega),
    s_val (11664 * t + 11539) (34992 * t + 34618) (by omega),
    s_val (34992 * t + 34618) (17496 * t + 17309) (by omega),
    s_val (17496 * t + 17309) (52488 * t + 51928) (by omega),
    s_val (52488 * t + 51928) (26244 * t + 25964) (by omega),
    s_val (26244 * t + 25964) (13122 * t + 12982) (by omega),
    s_val (13122 * t + 12982) (6561 * t + 6491) (by omega)]
  omega
lemma desc_8135 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8135) < 8192 * t + 8135 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8135) (24576 * t + 24406) (by omega),
    s_val (24576 * t + 24406) (12288 * t + 12203) (by omega),
    s_val (12288 * t + 12203) (36864 * t + 36610) (by omega),
    s_val (36864 * t + 36610) (18432 * t + 18305) (by omega),
    s_val (18432 * t + 18305) (55296 * t + 54916) (by omega),
    s_val (55296 * t + 54916) (27648 * t + 27458) (by omega),
    s_val (27648 * t + 27458) (13824 * t + 13729) (by omega),
    s_val (13824 * t + 13729) (41472 * t + 41188) (by omega),
    s_val (41472 * t + 41188) (20736 * t + 20594) (by omega),
    s_val (20736 * t + 20594) (10368 * t + 10297) (by omega),
    s_val (10368 * t + 10297) (31104 * t + 30892) (by omega),
    s_val (31104 * t + 30892) (15552 * t + 15446) (by omega),
    s_val (15552 * t + 15446) (7776 * t + 7723) (by omega)]
  omega
lemma desc_8167 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8167) < 8192 * t + 8167 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8167) (24576 * t + 24502) (by omega),
    s_val (24576 * t + 24502) (12288 * t + 12251) (by omega),
    s_val (12288 * t + 12251) (36864 * t + 36754) (by omega),
    s_val (36864 * t + 36754) (18432 * t + 18377) (by omega),
    s_val (18432 * t + 18377) (55296 * t + 55132) (by omega),
    s_val (55296 * t + 55132) (27648 * t + 27566) (by omega),
    s_val (27648 * t + 27566) (13824 * t + 13783) (by omega),
    s_val (13824 * t + 13783) (41472 * t + 41350) (by omega),
    s_val (41472 * t + 41350) (20736 * t + 20675) (by omega),
    s_val (20736 * t + 20675) (62208 * t + 62026) (by omega),
    s_val (62208 * t + 62026) (31104 * t + 31013) (by omega),
    s_val (31104 * t + 31013) (93312 * t + 93040) (by omega),
    s_val (93312 * t + 93040) (46656 * t + 46520) (by omega),
    s_val (46656 * t + 46520) (23328 * t + 23260) (by omega),
    s_val (23328 * t + 23260) (11664 * t + 11630) (by omega),
    s_val (11664 * t + 11630) (5832 * t + 5815) (by omega)]
  omega

set_option maxRecDepth 20000 in
lemma mem_to_or {n : ℕ}
    (h : n % 8192 ∈ ([7, 39, 135, 199, 231, 263, 295, 391, 423, 455, 519, 551, 583, 615, 647, 679, 711, 775, 807, 903, 935, 967, 999, 1031, 1063, 1159, 1191, 1223, 1287, 1319, 1415, 1447, 1479, 1543, 1575, 1607, 1671, 1703, 1735, 1799, 1831, 1927, 1991, 2023, 2055, 2087, 2183, 2247, 2311, 2343, 2439, 2471, 2503, 2567, 2599, 2631, 2663, 2695, 2759, 2823, 2855, 2951, 3015, 3047, 3079, 3111, 3143, 3207, 3271, 3335, 3367, 3463, 3495, 3527, 3559, 3591, 3623, 3655, 3687, 3719, 3783, 3847, 3879, 3911, 3975, 4039, 4071, 4103, 4135, 4199, 4231, 4295, 4327, 4359, 4391, 4455, 4487, 4519, 4551, 4615, 4647, 4679, 4711, 4743, 4807, 4871, 4903, 4999, 5031, 5063, 5095, 5127, 5159, 5191, 5255, 5319, 5383, 5415, 5511, 5543, 5575, 5607, 5639, 5671, 5703, 5767, 5799, 5831, 5895, 5927, 5959, 6023, 6087, 6119, 6151, 6183, 6215, 6279, 6343, 6375, 6407, 6439, 6535, 6567, 6599, 6631, 6663, 6695, 6727, 6791, 6855, 6919, 6951, 6983, 7047, 7079, 7111, 7143, 7175, 7207, 7239, 7303, 7367, 7399, 7431, 7463, 7495, 7559, 7591, 7623, 7655, 7687, 7719, 7751, 7815, 7847, 7879, 7911, 7943, 7975, 8007, 8071, 8103, 8135, 8167] : List ℕ)) :
    n % 8192 = 7 ∨ n % 8192 = 39 ∨ n % 8192 = 135 ∨ n % 8192 = 199 ∨ n % 8192 = 231 ∨ n % 8192 = 263 ∨ n % 8192 = 295 ∨ n % 8192 = 391 ∨ n % 8192 = 423 ∨ n % 8192 = 455 ∨ n % 8192 = 519 ∨ n % 8192 = 551 ∨ n % 8192 = 583 ∨ n % 8192 = 615 ∨ n % 8192 = 647 ∨ n % 8192 = 679 ∨ n % 8192 = 711 ∨ n % 8192 = 775 ∨ n % 8192 = 807 ∨ n % 8192 = 903 ∨ n % 8192 = 935 ∨ n % 8192 = 967 ∨ n % 8192 = 999 ∨ n % 8192 = 1031 ∨ n % 8192 = 1063 ∨ n % 8192 = 1159 ∨ n % 8192 = 1191 ∨ n % 8192 = 1223 ∨ n % 8192 = 1287 ∨ n % 8192 = 1319 ∨ n % 8192 = 1415 ∨ n % 8192 = 1447 ∨ n % 8192 = 1479 ∨ n % 8192 = 1543 ∨ n % 8192 = 1575 ∨ n % 8192 = 1607 ∨ n % 8192 = 1671 ∨ n % 8192 = 1703 ∨ n % 8192 = 1735 ∨ n % 8192 = 1799 ∨ n % 8192 = 1831 ∨ n % 8192 = 1927 ∨ n % 8192 = 1991 ∨ n % 8192 = 2023 ∨ n % 8192 = 2055 ∨ n % 8192 = 2087 ∨ n % 8192 = 2183 ∨ n % 8192 = 2247 ∨ n % 8192 = 2311 ∨ n % 8192 = 2343 ∨ n % 8192 = 2439 ∨ n % 8192 = 2471 ∨ n % 8192 = 2503 ∨ n % 8192 = 2567 ∨ n % 8192 = 2599 ∨ n % 8192 = 2631 ∨ n % 8192 = 2663 ∨ n % 8192 = 2695 ∨ n % 8192 = 2759 ∨ n % 8192 = 2823 ∨ n % 8192 = 2855 ∨ n % 8192 = 2951 ∨ n % 8192 = 3015 ∨ n % 8192 = 3047 ∨ n % 8192 = 3079 ∨ n % 8192 = 3111 ∨ n % 8192 = 3143 ∨ n % 8192 = 3207 ∨ n % 8192 = 3271 ∨ n % 8192 = 3335 ∨ n % 8192 = 3367 ∨ n % 8192 = 3463 ∨ n % 8192 = 3495 ∨ n % 8192 = 3527 ∨ n % 8192 = 3559 ∨ n % 8192 = 3591 ∨ n % 8192 = 3623 ∨ n % 8192 = 3655 ∨ n % 8192 = 3687 ∨ n % 8192 = 3719 ∨ n % 8192 = 3783 ∨ n % 8192 = 3847 ∨ n % 8192 = 3879 ∨ n % 8192 = 3911 ∨ n % 8192 = 3975 ∨ n % 8192 = 4039 ∨ n % 8192 = 4071 ∨ n % 8192 = 4103 ∨ n % 8192 = 4135 ∨ n % 8192 = 4199 ∨ n % 8192 = 4231 ∨ n % 8192 = 4295 ∨ n % 8192 = 4327 ∨ n % 8192 = 4359 ∨ n % 8192 = 4391 ∨ n % 8192 = 4455 ∨ n % 8192 = 4487 ∨ n % 8192 = 4519 ∨ n % 8192 = 4551 ∨ n % 8192 = 4615 ∨ n % 8192 = 4647 ∨ n % 8192 = 4679 ∨ n % 8192 = 4711 ∨ n % 8192 = 4743 ∨ n % 8192 = 4807 ∨ n % 8192 = 4871 ∨ n % 8192 = 4903 ∨ n % 8192 = 4999 ∨ n % 8192 = 5031 ∨ n % 8192 = 5063 ∨ n % 8192 = 5095 ∨ n % 8192 = 5127 ∨ n % 8192 = 5159 ∨ n % 8192 = 5191 ∨ n % 8192 = 5255 ∨ n % 8192 = 5319 ∨ n % 8192 = 5383 ∨ n % 8192 = 5415 ∨ n % 8192 = 5511 ∨ n % 8192 = 5543 ∨ n % 8192 = 5575 ∨ n % 8192 = 5607 ∨ n % 8192 = 5639 ∨ n % 8192 = 5671 ∨ n % 8192 = 5703 ∨ n % 8192 = 5767 ∨ n % 8192 = 5799 ∨ n % 8192 = 5831 ∨ n % 8192 = 5895 ∨ n % 8192 = 5927 ∨ n % 8192 = 5959 ∨ n % 8192 = 6023 ∨ n % 8192 = 6087 ∨ n % 8192 = 6119 ∨ n % 8192 = 6151 ∨ n % 8192 = 6183 ∨ n % 8192 = 6215 ∨ n % 8192 = 6279 ∨ n % 8192 = 6343 ∨ n % 8192 = 6375 ∨ n % 8192 = 6407 ∨ n % 8192 = 6439 ∨ n % 8192 = 6535 ∨ n % 8192 = 6567 ∨ n % 8192 = 6599 ∨ n % 8192 = 6631 ∨ n % 8192 = 6663 ∨ n % 8192 = 6695 ∨ n % 8192 = 6727 ∨ n % 8192 = 6791 ∨ n % 8192 = 6855 ∨ n % 8192 = 6919 ∨ n % 8192 = 6951 ∨ n % 8192 = 6983 ∨ n % 8192 = 7047 ∨ n % 8192 = 7079 ∨ n % 8192 = 7111 ∨ n % 8192 = 7143 ∨ n % 8192 = 7175 ∨ n % 8192 = 7207 ∨ n % 8192 = 7239 ∨ n % 8192 = 7303 ∨ n % 8192 = 7367 ∨ n % 8192 = 7399 ∨ n % 8192 = 7431 ∨ n % 8192 = 7463 ∨ n % 8192 = 7495 ∨ n % 8192 = 7559 ∨ n % 8192 = 7591 ∨ n % 8192 = 7623 ∨ n % 8192 = 7655 ∨ n % 8192 = 7687 ∨ n % 8192 = 7719 ∨ n % 8192 = 7751 ∨ n % 8192 = 7815 ∨ n % 8192 = 7847 ∨ n % 8192 = 7879 ∨ n % 8192 = 7911 ∨ n % 8192 = 7943 ∨ n % 8192 = 7975 ∨ n % 8192 = 8007 ∨ n % 8192 = 8071 ∨ n % 8192 = 8103 ∨ n % 8192 = 8135 ∨ n % 8192 = 8167 := by
  simpa [List.mem_cons, List.mem_singleton] using h

theorem main_proof : OMA.R_oeis_a006370_R1_H1_R1.H1 := by
  intro n h32 hlist
  have hor := mem_to_or hlist
  rcases hor with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ht : n = 8192 * (n / 8192) + 7 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 39 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_39 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 135 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_135 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 199 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_199 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 231 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_231 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 263 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_263 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 295 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_295 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 391 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_391 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 423 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_423 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 455 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_455 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 519 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_519 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 551 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_551 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 583 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_583 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 615 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_615 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 647 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_647 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 679 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_679 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 711 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_711 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 775 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_775 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 807 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_807 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 903 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_903 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 935 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_935 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 967 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_967 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 999 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_999 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1031 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1031 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1063 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1063 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1159 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1159 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1191 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1191 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1223 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1223 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1287 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1287 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1319 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1319 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1415 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1415 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1447 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1447 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1479 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1479 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1543 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1543 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1575 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1575 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1607 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1607 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1671 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1671 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1703 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1703 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1735 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1735 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1799 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1799 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1831 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1831 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1927 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1927 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1991 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1991 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2023 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2023 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2055 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2055 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2087 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2087 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2183 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2183 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2247 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2247 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2311 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2311 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2343 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2343 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2439 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2439 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2471 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2471 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2503 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2503 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2567 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2567 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2599 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2599 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2631 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2631 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2663 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2663 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2695 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2695 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2759 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2759 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2823 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2823 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2855 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2855 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2951 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2951 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3015 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3015 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3047 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3047 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3079 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3079 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3111 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3111 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3143 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3143 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3207 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3207 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3271 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3271 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3335 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3335 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3367 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3367 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3463 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3463 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3495 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3495 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3527 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3527 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3559 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3559 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3591 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3591 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3623 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3623 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3655 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3655 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3687 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3687 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3719 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3719 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3783 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3783 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3847 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3847 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3879 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3879 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3911 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3911 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3975 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3975 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4039 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4039 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4071 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4071 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4103 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4103 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4135 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4135 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4199 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4199 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4231 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4231 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4295 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4295 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4327 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4327 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4359 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4359 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4391 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4391 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4455 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4455 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4487 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4487 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4519 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4519 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4551 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4551 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4615 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4615 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4647 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4647 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4679 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4679 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4711 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4711 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4743 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4743 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4807 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4807 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4871 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4871 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4903 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4903 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4999 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4999 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5031 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5031 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5063 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5063 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5095 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5095 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5127 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5127 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5159 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5159 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5191 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5191 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5255 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5255 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5319 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5319 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5383 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5383 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5415 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5415 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5511 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5511 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5543 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5543 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5575 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5575 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5607 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5607 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5639 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5639 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5671 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5671 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5703 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5703 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5767 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5767 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5799 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5799 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5831 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5831 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5895 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5895 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5927 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5927 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5959 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5959 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6023 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6023 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6087 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6087 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6119 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6119 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6151 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6151 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6183 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6183 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6215 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6215 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6279 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6279 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6343 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6343 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6375 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6375 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6407 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6407 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6439 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6439 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6535 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6535 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6567 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6567 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6599 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6599 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6631 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6631 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6663 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6663 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6695 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6695 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6727 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6727 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6791 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6791 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6855 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6855 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6919 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6919 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6951 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6951 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6983 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6983 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7047 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7047 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7079 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7079 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7111 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7111 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7143 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7143 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7175 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7175 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7207 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7207 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7239 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7239 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7303 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7303 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7367 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7367 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7399 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7399 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7431 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7431 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7463 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7463 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7495 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7495 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7559 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7559 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7591 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7591 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7623 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7623 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7655 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7655 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7687 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7687 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7719 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7719 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7751 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7751 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7815 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7815 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7847 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7847 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7879 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7879 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7911 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7911 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7943 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7943 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7975 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7975 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8007 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8007 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8071 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8071 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8103 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8103 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8135 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8135 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8167 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8167 (n / 8192)

end OMA.Step_oeis_a006370_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a006370_R1_H1_R1.H1 :=
  OMA.Step_oeis_a006370_R1_H1_R1_H1.main_proof
