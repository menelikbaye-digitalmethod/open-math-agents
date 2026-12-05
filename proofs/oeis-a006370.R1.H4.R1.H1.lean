import OMAReductions.R_oeis_a006370_R1_H4_R1
import Mathlib

-- Step oeis-a006370.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a006370.R1.H4.R1
-- Credit: @EtienneLefranc

/-!
Uniform Collatz descent on the 102 residue classes modulo 8192 isolated by the
reduction as having a stopping time short enough for a symbolic certificate.
Each lemma tracks n = 8192 * t + r through a fixed chain of 3n+1 and n/2 steps,
as in reductions/oeis-a006370.R1.lean, until the coefficient of t is smaller than 8192.
-/

namespace OMA.Step_oeis_a006370_R1_H4_R1_H1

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

lemma desc_95 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 95) < 8192 * t + 95 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 95) (24576 * t + 286) (by omega),
    s_val (24576 * t + 286) (12288 * t + 143) (by omega),
    s_val (12288 * t + 143) (36864 * t + 430) (by omega),
    s_val (36864 * t + 430) (18432 * t + 215) (by omega),
    s_val (18432 * t + 215) (55296 * t + 646) (by omega),
    s_val (55296 * t + 646) (27648 * t + 323) (by omega),
    s_val (27648 * t + 323) (82944 * t + 970) (by omega),
    s_val (82944 * t + 970) (41472 * t + 485) (by omega),
    s_val (41472 * t + 485) (124416 * t + 1456) (by omega),
    s_val (124416 * t + 1456) (62208 * t + 728) (by omega),
    s_val (62208 * t + 728) (31104 * t + 364) (by omega),
    s_val (31104 * t + 364) (15552 * t + 182) (by omega),
    s_val (15552 * t + 182) (7776 * t + 91) (by omega)]
  omega

lemma desc_191 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 191) < 8192 * t + 191 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 191) (24576 * t + 574) (by omega),
    s_val (24576 * t + 574) (12288 * t + 287) (by omega),
    s_val (12288 * t + 287) (36864 * t + 862) (by omega),
    s_val (36864 * t + 862) (18432 * t + 431) (by omega),
    s_val (18432 * t + 431) (55296 * t + 1294) (by omega),
    s_val (55296 * t + 1294) (27648 * t + 647) (by omega),
    s_val (27648 * t + 647) (82944 * t + 1942) (by omega),
    s_val (82944 * t + 1942) (41472 * t + 971) (by omega),
    s_val (41472 * t + 971) (124416 * t + 2914) (by omega),
    s_val (124416 * t + 2914) (62208 * t + 1457) (by omega),
    s_val (62208 * t + 1457) (186624 * t + 4372) (by omega),
    s_val (186624 * t + 4372) (93312 * t + 2186) (by omega),
    s_val (93312 * t + 2186) (46656 * t + 1093) (by omega),
    s_val (46656 * t + 1093) (139968 * t + 3280) (by omega),
    s_val (139968 * t + 3280) (69984 * t + 1640) (by omega),
    s_val (69984 * t + 1640) (34992 * t + 820) (by omega),
    s_val (34992 * t + 820) (17496 * t + 410) (by omega),
    s_val (17496 * t + 410) (8748 * t + 205) (by omega),
    s_val (8748 * t + 205) (26244 * t + 616) (by omega),
    s_val (26244 * t + 616) (13122 * t + 308) (by omega),
    s_val (13122 * t + 308) (6561 * t + 154) (by omega)]
  omega

lemma desc_255 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 255) < 8192 * t + 255 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 255) (24576 * t + 766) (by omega),
    s_val (24576 * t + 766) (12288 * t + 383) (by omega),
    s_val (12288 * t + 383) (36864 * t + 1150) (by omega),
    s_val (36864 * t + 1150) (18432 * t + 575) (by omega),
    s_val (18432 * t + 575) (55296 * t + 1726) (by omega),
    s_val (55296 * t + 1726) (27648 * t + 863) (by omega),
    s_val (27648 * t + 863) (82944 * t + 2590) (by omega),
    s_val (82944 * t + 2590) (41472 * t + 1295) (by omega),
    s_val (41472 * t + 1295) (124416 * t + 3886) (by omega),
    s_val (124416 * t + 3886) (62208 * t + 1943) (by omega),
    s_val (62208 * t + 1943) (186624 * t + 5830) (by omega),
    s_val (186624 * t + 5830) (93312 * t + 2915) (by omega),
    s_val (93312 * t + 2915) (279936 * t + 8746) (by omega),
    s_val (279936 * t + 8746) (139968 * t + 4373) (by omega),
    s_val (139968 * t + 4373) (419904 * t + 13120) (by omega),
    s_val (419904 * t + 13120) (209952 * t + 6560) (by omega),
    s_val (209952 * t + 6560) (104976 * t + 3280) (by omega),
    s_val (104976 * t + 3280) (52488 * t + 1640) (by omega),
    s_val (52488 * t + 1640) (26244 * t + 820) (by omega),
    s_val (26244 * t + 820) (13122 * t + 410) (by omega),
    s_val (13122 * t + 410) (6561 * t + 205) (by omega)]
  omega

lemma desc_287 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 287) < 8192 * t + 287 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 287) (24576 * t + 862) (by omega),
    s_val (24576 * t + 862) (12288 * t + 431) (by omega),
    s_val (12288 * t + 431) (36864 * t + 1294) (by omega),
    s_val (36864 * t + 1294) (18432 * t + 647) (by omega),
    s_val (18432 * t + 647) (55296 * t + 1942) (by omega),
    s_val (55296 * t + 1942) (27648 * t + 971) (by omega),
    s_val (27648 * t + 971) (82944 * t + 2914) (by omega),
    s_val (82944 * t + 2914) (41472 * t + 1457) (by omega),
    s_val (41472 * t + 1457) (124416 * t + 4372) (by omega),
    s_val (124416 * t + 4372) (62208 * t + 2186) (by omega),
    s_val (62208 * t + 2186) (31104 * t + 1093) (by omega),
    s_val (31104 * t + 1093) (93312 * t + 3280) (by omega),
    s_val (93312 * t + 3280) (46656 * t + 1640) (by omega),
    s_val (46656 * t + 1640) (23328 * t + 820) (by omega),
    s_val (23328 * t + 820) (11664 * t + 410) (by omega),
    s_val (11664 * t + 410) (5832 * t + 205) (by omega)]
  omega

lemma desc_351 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 351) < 8192 * t + 351 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 351) (24576 * t + 1054) (by omega),
    s_val (24576 * t + 1054) (12288 * t + 527) (by omega),
    s_val (12288 * t + 527) (36864 * t + 1582) (by omega),
    s_val (36864 * t + 1582) (18432 * t + 791) (by omega),
    s_val (18432 * t + 791) (55296 * t + 2374) (by omega),
    s_val (55296 * t + 2374) (27648 * t + 1187) (by omega),
    s_val (27648 * t + 1187) (82944 * t + 3562) (by omega),
    s_val (82944 * t + 3562) (41472 * t + 1781) (by omega),
    s_val (41472 * t + 1781) (124416 * t + 5344) (by omega),
    s_val (124416 * t + 5344) (62208 * t + 2672) (by omega),
    s_val (62208 * t + 2672) (31104 * t + 1336) (by omega),
    s_val (31104 * t + 1336) (15552 * t + 668) (by omega),
    s_val (15552 * t + 668) (7776 * t + 334) (by omega)]
  omega

lemma desc_383 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 383) < 8192 * t + 383 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 383) (24576 * t + 1150) (by omega),
    s_val (24576 * t + 1150) (12288 * t + 575) (by omega),
    s_val (12288 * t + 575) (36864 * t + 1726) (by omega),
    s_val (36864 * t + 1726) (18432 * t + 863) (by omega),
    s_val (18432 * t + 863) (55296 * t + 2590) (by omega),
    s_val (55296 * t + 2590) (27648 * t + 1295) (by omega),
    s_val (27648 * t + 1295) (82944 * t + 3886) (by omega),
    s_val (82944 * t + 3886) (41472 * t + 1943) (by omega),
    s_val (41472 * t + 1943) (124416 * t + 5830) (by omega),
    s_val (124416 * t + 5830) (62208 * t + 2915) (by omega),
    s_val (62208 * t + 2915) (186624 * t + 8746) (by omega),
    s_val (186624 * t + 8746) (93312 * t + 4373) (by omega),
    s_val (93312 * t + 4373) (279936 * t + 13120) (by omega),
    s_val (279936 * t + 13120) (139968 * t + 6560) (by omega),
    s_val (139968 * t + 6560) (69984 * t + 3280) (by omega),
    s_val (69984 * t + 3280) (34992 * t + 1640) (by omega),
    s_val (34992 * t + 1640) (17496 * t + 820) (by omega),
    s_val (17496 * t + 820) (8748 * t + 410) (by omega),
    s_val (8748 * t + 410) (4374 * t + 205) (by omega)]
  omega

lemma desc_543 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 543) < 8192 * t + 543 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 543) (24576 * t + 1630) (by omega),
    s_val (24576 * t + 1630) (12288 * t + 815) (by omega),
    s_val (12288 * t + 815) (36864 * t + 2446) (by omega),
    s_val (36864 * t + 2446) (18432 * t + 1223) (by omega),
    s_val (18432 * t + 1223) (55296 * t + 3670) (by omega),
    s_val (55296 * t + 3670) (27648 * t + 1835) (by omega),
    s_val (27648 * t + 1835) (82944 * t + 5506) (by omega),
    s_val (82944 * t + 5506) (41472 * t + 2753) (by omega),
    s_val (41472 * t + 2753) (124416 * t + 8260) (by omega),
    s_val (124416 * t + 8260) (62208 * t + 4130) (by omega),
    s_val (62208 * t + 4130) (31104 * t + 2065) (by omega),
    s_val (31104 * t + 2065) (93312 * t + 6196) (by omega),
    s_val (93312 * t + 6196) (46656 * t + 3098) (by omega),
    s_val (46656 * t + 3098) (23328 * t + 1549) (by omega),
    s_val (23328 * t + 1549) (69984 * t + 4648) (by omega),
    s_val (69984 * t + 4648) (34992 * t + 2324) (by omega),
    s_val (34992 * t + 2324) (17496 * t + 1162) (by omega),
    s_val (17496 * t + 1162) (8748 * t + 581) (by omega),
    s_val (8748 * t + 581) (26244 * t + 1744) (by omega),
    s_val (26244 * t + 1744) (13122 * t + 872) (by omega),
    s_val (13122 * t + 872) (6561 * t + 436) (by omega)]
  omega

lemma desc_575 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 575) < 8192 * t + 575 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 575) (24576 * t + 1726) (by omega),
    s_val (24576 * t + 1726) (12288 * t + 863) (by omega),
    s_val (12288 * t + 863) (36864 * t + 2590) (by omega),
    s_val (36864 * t + 2590) (18432 * t + 1295) (by omega),
    s_val (18432 * t + 1295) (55296 * t + 3886) (by omega),
    s_val (55296 * t + 3886) (27648 * t + 1943) (by omega),
    s_val (27648 * t + 1943) (82944 * t + 5830) (by omega),
    s_val (82944 * t + 5830) (41472 * t + 2915) (by omega),
    s_val (41472 * t + 2915) (124416 * t + 8746) (by omega),
    s_val (124416 * t + 8746) (62208 * t + 4373) (by omega),
    s_val (62208 * t + 4373) (186624 * t + 13120) (by omega),
    s_val (186624 * t + 13120) (93312 * t + 6560) (by omega),
    s_val (93312 * t + 6560) (46656 * t + 3280) (by omega),
    s_val (46656 * t + 3280) (23328 * t + 1640) (by omega),
    s_val (23328 * t + 1640) (11664 * t + 820) (by omega),
    s_val (11664 * t + 820) (5832 * t + 410) (by omega)]
  omega

lemma desc_607 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 607) < 8192 * t + 607 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 607) (24576 * t + 1822) (by omega),
    s_val (24576 * t + 1822) (12288 * t + 911) (by omega),
    s_val (12288 * t + 911) (36864 * t + 2734) (by omega),
    s_val (36864 * t + 2734) (18432 * t + 1367) (by omega),
    s_val (18432 * t + 1367) (55296 * t + 4102) (by omega),
    s_val (55296 * t + 4102) (27648 * t + 2051) (by omega),
    s_val (27648 * t + 2051) (82944 * t + 6154) (by omega),
    s_val (82944 * t + 6154) (41472 * t + 3077) (by omega),
    s_val (41472 * t + 3077) (124416 * t + 9232) (by omega),
    s_val (124416 * t + 9232) (62208 * t + 4616) (by omega),
    s_val (62208 * t + 4616) (31104 * t + 2308) (by omega),
    s_val (31104 * t + 2308) (15552 * t + 1154) (by omega),
    s_val (15552 * t + 1154) (7776 * t + 577) (by omega)]
  omega

lemma desc_735 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 735) < 8192 * t + 735 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 735) (24576 * t + 2206) (by omega),
    s_val (24576 * t + 2206) (12288 * t + 1103) (by omega),
    s_val (12288 * t + 1103) (36864 * t + 3310) (by omega),
    s_val (36864 * t + 3310) (18432 * t + 1655) (by omega),
    s_val (18432 * t + 1655) (55296 * t + 4966) (by omega),
    s_val (55296 * t + 4966) (27648 * t + 2483) (by omega),
    s_val (27648 * t + 2483) (82944 * t + 7450) (by omega),
    s_val (82944 * t + 7450) (41472 * t + 3725) (by omega),
    s_val (41472 * t + 3725) (124416 * t + 11176) (by omega),
    s_val (124416 * t + 11176) (62208 * t + 5588) (by omega),
    s_val (62208 * t + 5588) (31104 * t + 2794) (by omega),
    s_val (31104 * t + 2794) (15552 * t + 1397) (by omega),
    s_val (15552 * t + 1397) (46656 * t + 4192) (by omega),
    s_val (46656 * t + 4192) (23328 * t + 2096) (by omega),
    s_val (23328 * t + 2096) (11664 * t + 1048) (by omega),
    s_val (11664 * t + 1048) (5832 * t + 524) (by omega)]
  omega

lemma desc_799 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 799) < 8192 * t + 799 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 799) (24576 * t + 2398) (by omega),
    s_val (24576 * t + 2398) (12288 * t + 1199) (by omega),
    s_val (12288 * t + 1199) (36864 * t + 3598) (by omega),
    s_val (36864 * t + 3598) (18432 * t + 1799) (by omega),
    s_val (18432 * t + 1799) (55296 * t + 5398) (by omega),
    s_val (55296 * t + 5398) (27648 * t + 2699) (by omega),
    s_val (27648 * t + 2699) (82944 * t + 8098) (by omega),
    s_val (82944 * t + 8098) (41472 * t + 4049) (by omega),
    s_val (41472 * t + 4049) (124416 * t + 12148) (by omega),
    s_val (124416 * t + 12148) (62208 * t + 6074) (by omega),
    s_val (62208 * t + 6074) (31104 * t + 3037) (by omega),
    s_val (31104 * t + 3037) (93312 * t + 9112) (by omega),
    s_val (93312 * t + 9112) (46656 * t + 4556) (by omega),
    s_val (46656 * t + 4556) (23328 * t + 2278) (by omega),
    s_val (23328 * t + 2278) (11664 * t + 1139) (by omega),
    s_val (11664 * t + 1139) (34992 * t + 3418) (by omega),
    s_val (34992 * t + 3418) (17496 * t + 1709) (by omega),
    s_val (17496 * t + 1709) (52488 * t + 5128) (by omega),
    s_val (52488 * t + 5128) (26244 * t + 2564) (by omega),
    s_val (26244 * t + 2564) (13122 * t + 1282) (by omega),
    s_val (13122 * t + 1282) (6561 * t + 641) (by omega)]
  omega

lemma desc_863 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 863) < 8192 * t + 863 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 863) (24576 * t + 2590) (by omega),
    s_val (24576 * t + 2590) (12288 * t + 1295) (by omega),
    s_val (12288 * t + 1295) (36864 * t + 3886) (by omega),
    s_val (36864 * t + 3886) (18432 * t + 1943) (by omega),
    s_val (18432 * t + 1943) (55296 * t + 5830) (by omega),
    s_val (55296 * t + 5830) (27648 * t + 2915) (by omega),
    s_val (27648 * t + 2915) (82944 * t + 8746) (by omega),
    s_val (82944 * t + 8746) (41472 * t + 4373) (by omega),
    s_val (41472 * t + 4373) (124416 * t + 13120) (by omega),
    s_val (124416 * t + 13120) (62208 * t + 6560) (by omega),
    s_val (62208 * t + 6560) (31104 * t + 3280) (by omega),
    s_val (31104 * t + 3280) (15552 * t + 1640) (by omega),
    s_val (15552 * t + 1640) (7776 * t + 820) (by omega)]
  omega

lemma desc_1087 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1087) < 8192 * t + 1087 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1087) (24576 * t + 3262) (by omega),
    s_val (24576 * t + 3262) (12288 * t + 1631) (by omega),
    s_val (12288 * t + 1631) (36864 * t + 4894) (by omega),
    s_val (36864 * t + 4894) (18432 * t + 2447) (by omega),
    s_val (18432 * t + 2447) (55296 * t + 7342) (by omega),
    s_val (55296 * t + 7342) (27648 * t + 3671) (by omega),
    s_val (27648 * t + 3671) (82944 * t + 11014) (by omega),
    s_val (82944 * t + 11014) (41472 * t + 5507) (by omega),
    s_val (41472 * t + 5507) (124416 * t + 16522) (by omega),
    s_val (124416 * t + 16522) (62208 * t + 8261) (by omega),
    s_val (62208 * t + 8261) (186624 * t + 24784) (by omega),
    s_val (186624 * t + 24784) (93312 * t + 12392) (by omega),
    s_val (93312 * t + 12392) (46656 * t + 6196) (by omega),
    s_val (46656 * t + 6196) (23328 * t + 3098) (by omega),
    s_val (23328 * t + 3098) (11664 * t + 1549) (by omega),
    s_val (11664 * t + 1549) (34992 * t + 4648) (by omega),
    s_val (34992 * t + 4648) (17496 * t + 2324) (by omega),
    s_val (17496 * t + 2324) (8748 * t + 1162) (by omega),
    s_val (8748 * t + 1162) (4374 * t + 581) (by omega)]
  omega

lemma desc_1119 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1119) < 8192 * t + 1119 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1119) (24576 * t + 3358) (by omega),
    s_val (24576 * t + 3358) (12288 * t + 1679) (by omega),
    s_val (12288 * t + 1679) (36864 * t + 5038) (by omega),
    s_val (36864 * t + 5038) (18432 * t + 2519) (by omega),
    s_val (18432 * t + 2519) (55296 * t + 7558) (by omega),
    s_val (55296 * t + 7558) (27648 * t + 3779) (by omega),
    s_val (27648 * t + 3779) (82944 * t + 11338) (by omega),
    s_val (82944 * t + 11338) (41472 * t + 5669) (by omega),
    s_val (41472 * t + 5669) (124416 * t + 17008) (by omega),
    s_val (124416 * t + 17008) (62208 * t + 8504) (by omega),
    s_val (62208 * t + 8504) (31104 * t + 4252) (by omega),
    s_val (31104 * t + 4252) (15552 * t + 2126) (by omega),
    s_val (15552 * t + 2126) (7776 * t + 1063) (by omega)]
  omega

lemma desc_1215 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1215) < 8192 * t + 1215 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1215) (24576 * t + 3646) (by omega),
    s_val (24576 * t + 3646) (12288 * t + 1823) (by omega),
    s_val (12288 * t + 1823) (36864 * t + 5470) (by omega),
    s_val (36864 * t + 5470) (18432 * t + 2735) (by omega),
    s_val (18432 * t + 2735) (55296 * t + 8206) (by omega),
    s_val (55296 * t + 8206) (27648 * t + 4103) (by omega),
    s_val (27648 * t + 4103) (82944 * t + 12310) (by omega),
    s_val (82944 * t + 12310) (41472 * t + 6155) (by omega),
    s_val (41472 * t + 6155) (124416 * t + 18466) (by omega),
    s_val (124416 * t + 18466) (62208 * t + 9233) (by omega),
    s_val (62208 * t + 9233) (186624 * t + 27700) (by omega),
    s_val (186624 * t + 27700) (93312 * t + 13850) (by omega),
    s_val (93312 * t + 13850) (46656 * t + 6925) (by omega),
    s_val (46656 * t + 6925) (139968 * t + 20776) (by omega),
    s_val (139968 * t + 20776) (69984 * t + 10388) (by omega),
    s_val (69984 * t + 10388) (34992 * t + 5194) (by omega),
    s_val (34992 * t + 5194) (17496 * t + 2597) (by omega),
    s_val (17496 * t + 2597) (52488 * t + 7792) (by omega),
    s_val (52488 * t + 7792) (26244 * t + 3896) (by omega),
    s_val (26244 * t + 3896) (13122 * t + 1948) (by omega),
    s_val (13122 * t + 1948) (6561 * t + 974) (by omega)]
  omega

lemma desc_1247 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1247) < 8192 * t + 1247 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1247) (24576 * t + 3742) (by omega),
    s_val (24576 * t + 3742) (12288 * t + 1871) (by omega),
    s_val (12288 * t + 1871) (36864 * t + 5614) (by omega),
    s_val (36864 * t + 5614) (18432 * t + 2807) (by omega),
    s_val (18432 * t + 2807) (55296 * t + 8422) (by omega),
    s_val (55296 * t + 8422) (27648 * t + 4211) (by omega),
    s_val (27648 * t + 4211) (82944 * t + 12634) (by omega),
    s_val (82944 * t + 12634) (41472 * t + 6317) (by omega),
    s_val (41472 * t + 6317) (124416 * t + 18952) (by omega),
    s_val (124416 * t + 18952) (62208 * t + 9476) (by omega),
    s_val (62208 * t + 9476) (31104 * t + 4738) (by omega),
    s_val (31104 * t + 4738) (15552 * t + 2369) (by omega),
    s_val (15552 * t + 2369) (46656 * t + 7108) (by omega),
    s_val (46656 * t + 7108) (23328 * t + 3554) (by omega),
    s_val (23328 * t + 3554) (11664 * t + 1777) (by omega),
    s_val (11664 * t + 1777) (34992 * t + 5332) (by omega),
    s_val (34992 * t + 5332) (17496 * t + 2666) (by omega),
    s_val (17496 * t + 2666) (8748 * t + 1333) (by omega),
    s_val (8748 * t + 1333) (26244 * t + 4000) (by omega),
    s_val (26244 * t + 4000) (13122 * t + 2000) (by omega),
    s_val (13122 * t + 2000) (6561 * t + 1000) (by omega)]
  omega

lemma desc_1311 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1311) < 8192 * t + 1311 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1311) (24576 * t + 3934) (by omega),
    s_val (24576 * t + 3934) (12288 * t + 1967) (by omega),
    s_val (12288 * t + 1967) (36864 * t + 5902) (by omega),
    s_val (36864 * t + 5902) (18432 * t + 2951) (by omega),
    s_val (18432 * t + 2951) (55296 * t + 8854) (by omega),
    s_val (55296 * t + 8854) (27648 * t + 4427) (by omega),
    s_val (27648 * t + 4427) (82944 * t + 13282) (by omega),
    s_val (82944 * t + 13282) (41472 * t + 6641) (by omega),
    s_val (41472 * t + 6641) (124416 * t + 19924) (by omega),
    s_val (124416 * t + 19924) (62208 * t + 9962) (by omega),
    s_val (62208 * t + 9962) (31104 * t + 4981) (by omega),
    s_val (31104 * t + 4981) (93312 * t + 14944) (by omega),
    s_val (93312 * t + 14944) (46656 * t + 7472) (by omega),
    s_val (46656 * t + 7472) (23328 * t + 3736) (by omega),
    s_val (23328 * t + 3736) (11664 * t + 1868) (by omega),
    s_val (11664 * t + 1868) (5832 * t + 934) (by omega)]
  omega

lemma desc_1375 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1375) < 8192 * t + 1375 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1375) (24576 * t + 4126) (by omega),
    s_val (24576 * t + 4126) (12288 * t + 2063) (by omega),
    s_val (12288 * t + 2063) (36864 * t + 6190) (by omega),
    s_val (36864 * t + 6190) (18432 * t + 3095) (by omega),
    s_val (18432 * t + 3095) (55296 * t + 9286) (by omega),
    s_val (55296 * t + 9286) (27648 * t + 4643) (by omega),
    s_val (27648 * t + 4643) (82944 * t + 13930) (by omega),
    s_val (82944 * t + 13930) (41472 * t + 6965) (by omega),
    s_val (41472 * t + 6965) (124416 * t + 20896) (by omega),
    s_val (124416 * t + 20896) (62208 * t + 10448) (by omega),
    s_val (62208 * t + 10448) (31104 * t + 5224) (by omega),
    s_val (31104 * t + 5224) (15552 * t + 2612) (by omega),
    s_val (15552 * t + 2612) (7776 * t + 1306) (by omega)]
  omega

lemma desc_1567 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1567) < 8192 * t + 1567 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1567) (24576 * t + 4702) (by omega),
    s_val (24576 * t + 4702) (12288 * t + 2351) (by omega),
    s_val (12288 * t + 2351) (36864 * t + 7054) (by omega),
    s_val (36864 * t + 7054) (18432 * t + 3527) (by omega),
    s_val (18432 * t + 3527) (55296 * t + 10582) (by omega),
    s_val (55296 * t + 10582) (27648 * t + 5291) (by omega),
    s_val (27648 * t + 5291) (82944 * t + 15874) (by omega),
    s_val (82944 * t + 15874) (41472 * t + 7937) (by omega),
    s_val (41472 * t + 7937) (124416 * t + 23812) (by omega),
    s_val (124416 * t + 23812) (62208 * t + 11906) (by omega),
    s_val (62208 * t + 11906) (31104 * t + 5953) (by omega),
    s_val (31104 * t + 5953) (93312 * t + 17860) (by omega),
    s_val (93312 * t + 17860) (46656 * t + 8930) (by omega),
    s_val (46656 * t + 8930) (23328 * t + 4465) (by omega),
    s_val (23328 * t + 4465) (69984 * t + 13396) (by omega),
    s_val (69984 * t + 13396) (34992 * t + 6698) (by omega),
    s_val (34992 * t + 6698) (17496 * t + 3349) (by omega),
    s_val (17496 * t + 3349) (52488 * t + 10048) (by omega),
    s_val (52488 * t + 10048) (26244 * t + 5024) (by omega),
    s_val (26244 * t + 5024) (13122 * t + 2512) (by omega),
    s_val (13122 * t + 2512) (6561 * t + 1256) (by omega)]
  omega

lemma desc_1599 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1599) < 8192 * t + 1599 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1599) (24576 * t + 4798) (by omega),
    s_val (24576 * t + 4798) (12288 * t + 2399) (by omega),
    s_val (12288 * t + 2399) (36864 * t + 7198) (by omega),
    s_val (36864 * t + 7198) (18432 * t + 3599) (by omega),
    s_val (18432 * t + 3599) (55296 * t + 10798) (by omega),
    s_val (55296 * t + 10798) (27648 * t + 5399) (by omega),
    s_val (27648 * t + 5399) (82944 * t + 16198) (by omega),
    s_val (82944 * t + 16198) (41472 * t + 8099) (by omega),
    s_val (41472 * t + 8099) (124416 * t + 24298) (by omega),
    s_val (124416 * t + 24298) (62208 * t + 12149) (by omega),
    s_val (62208 * t + 12149) (186624 * t + 36448) (by omega),
    s_val (186624 * t + 36448) (93312 * t + 18224) (by omega),
    s_val (93312 * t + 18224) (46656 * t + 9112) (by omega),
    s_val (46656 * t + 9112) (23328 * t + 4556) (by omega),
    s_val (23328 * t + 4556) (11664 * t + 2278) (by omega),
    s_val (11664 * t + 2278) (5832 * t + 1139) (by omega)]
  omega

lemma desc_1631 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1631) < 8192 * t + 1631 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1631) (24576 * t + 4894) (by omega),
    s_val (24576 * t + 4894) (12288 * t + 2447) (by omega),
    s_val (12288 * t + 2447) (36864 * t + 7342) (by omega),
    s_val (36864 * t + 7342) (18432 * t + 3671) (by omega),
    s_val (18432 * t + 3671) (55296 * t + 11014) (by omega),
    s_val (55296 * t + 11014) (27648 * t + 5507) (by omega),
    s_val (27648 * t + 5507) (82944 * t + 16522) (by omega),
    s_val (82944 * t + 16522) (41472 * t + 8261) (by omega),
    s_val (41472 * t + 8261) (124416 * t + 24784) (by omega),
    s_val (124416 * t + 24784) (62208 * t + 12392) (by omega),
    s_val (62208 * t + 12392) (31104 * t + 6196) (by omega),
    s_val (31104 * t + 6196) (15552 * t + 3098) (by omega),
    s_val (15552 * t + 3098) (7776 * t + 1549) (by omega)]
  omega

lemma desc_1727 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1727) < 8192 * t + 1727 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1727) (24576 * t + 5182) (by omega),
    s_val (24576 * t + 5182) (12288 * t + 2591) (by omega),
    s_val (12288 * t + 2591) (36864 * t + 7774) (by omega),
    s_val (36864 * t + 7774) (18432 * t + 3887) (by omega),
    s_val (18432 * t + 3887) (55296 * t + 11662) (by omega),
    s_val (55296 * t + 11662) (27648 * t + 5831) (by omega),
    s_val (27648 * t + 5831) (82944 * t + 17494) (by omega),
    s_val (82944 * t + 17494) (41472 * t + 8747) (by omega),
    s_val (41472 * t + 8747) (124416 * t + 26242) (by omega),
    s_val (124416 * t + 26242) (62208 * t + 13121) (by omega),
    s_val (62208 * t + 13121) (186624 * t + 39364) (by omega),
    s_val (186624 * t + 39364) (93312 * t + 19682) (by omega),
    s_val (93312 * t + 19682) (46656 * t + 9841) (by omega),
    s_val (46656 * t + 9841) (139968 * t + 29524) (by omega),
    s_val (139968 * t + 29524) (69984 * t + 14762) (by omega),
    s_val (69984 * t + 14762) (34992 * t + 7381) (by omega),
    s_val (34992 * t + 7381) (104976 * t + 22144) (by omega),
    s_val (104976 * t + 22144) (52488 * t + 11072) (by omega),
    s_val (52488 * t + 11072) (26244 * t + 5536) (by omega),
    s_val (26244 * t + 5536) (13122 * t + 2768) (by omega),
    s_val (13122 * t + 2768) (6561 * t + 1384) (by omega)]
  omega

lemma desc_1759 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1759) < 8192 * t + 1759 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1759) (24576 * t + 5278) (by omega),
    s_val (24576 * t + 5278) (12288 * t + 2639) (by omega),
    s_val (12288 * t + 2639) (36864 * t + 7918) (by omega),
    s_val (36864 * t + 7918) (18432 * t + 3959) (by omega),
    s_val (18432 * t + 3959) (55296 * t + 11878) (by omega),
    s_val (55296 * t + 11878) (27648 * t + 5939) (by omega),
    s_val (27648 * t + 5939) (82944 * t + 17818) (by omega),
    s_val (82944 * t + 17818) (41472 * t + 8909) (by omega),
    s_val (41472 * t + 8909) (124416 * t + 26728) (by omega),
    s_val (124416 * t + 26728) (62208 * t + 13364) (by omega),
    s_val (62208 * t + 13364) (31104 * t + 6682) (by omega),
    s_val (31104 * t + 6682) (15552 * t + 3341) (by omega),
    s_val (15552 * t + 3341) (46656 * t + 10024) (by omega),
    s_val (46656 * t + 10024) (23328 * t + 5012) (by omega),
    s_val (23328 * t + 5012) (11664 * t + 2506) (by omega),
    s_val (11664 * t + 2506) (5832 * t + 1253) (by omega)]
  omega

lemma desc_1823 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1823) < 8192 * t + 1823 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1823) (24576 * t + 5470) (by omega),
    s_val (24576 * t + 5470) (12288 * t + 2735) (by omega),
    s_val (12288 * t + 2735) (36864 * t + 8206) (by omega),
    s_val (36864 * t + 8206) (18432 * t + 4103) (by omega),
    s_val (18432 * t + 4103) (55296 * t + 12310) (by omega),
    s_val (55296 * t + 12310) (27648 * t + 6155) (by omega),
    s_val (27648 * t + 6155) (82944 * t + 18466) (by omega),
    s_val (82944 * t + 18466) (41472 * t + 9233) (by omega),
    s_val (41472 * t + 9233) (124416 * t + 27700) (by omega),
    s_val (124416 * t + 27700) (62208 * t + 13850) (by omega),
    s_val (62208 * t + 13850) (31104 * t + 6925) (by omega),
    s_val (31104 * t + 6925) (93312 * t + 20776) (by omega),
    s_val (93312 * t + 20776) (46656 * t + 10388) (by omega),
    s_val (46656 * t + 10388) (23328 * t + 5194) (by omega),
    s_val (23328 * t + 5194) (11664 * t + 2597) (by omega),
    s_val (11664 * t + 2597) (34992 * t + 7792) (by omega),
    s_val (34992 * t + 7792) (17496 * t + 3896) (by omega),
    s_val (17496 * t + 3896) (8748 * t + 1948) (by omega),
    s_val (8748 * t + 1948) (4374 * t + 974) (by omega)]
  omega

lemma desc_1855 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1855) < 8192 * t + 1855 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1855) (24576 * t + 5566) (by omega),
    s_val (24576 * t + 5566) (12288 * t + 2783) (by omega),
    s_val (12288 * t + 2783) (36864 * t + 8350) (by omega),
    s_val (36864 * t + 8350) (18432 * t + 4175) (by omega),
    s_val (18432 * t + 4175) (55296 * t + 12526) (by omega),
    s_val (55296 * t + 12526) (27648 * t + 6263) (by omega),
    s_val (27648 * t + 6263) (82944 * t + 18790) (by omega),
    s_val (82944 * t + 18790) (41472 * t + 9395) (by omega),
    s_val (41472 * t + 9395) (124416 * t + 28186) (by omega),
    s_val (124416 * t + 28186) (62208 * t + 14093) (by omega),
    s_val (62208 * t + 14093) (186624 * t + 42280) (by omega),
    s_val (186624 * t + 42280) (93312 * t + 21140) (by omega),
    s_val (93312 * t + 21140) (46656 * t + 10570) (by omega),
    s_val (46656 * t + 10570) (23328 * t + 5285) (by omega),
    s_val (23328 * t + 5285) (69984 * t + 15856) (by omega),
    s_val (69984 * t + 15856) (34992 * t + 7928) (by omega),
    s_val (34992 * t + 7928) (17496 * t + 3964) (by omega),
    s_val (17496 * t + 3964) (8748 * t + 1982) (by omega),
    s_val (8748 * t + 1982) (4374 * t + 991) (by omega)]
  omega

lemma desc_1887 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1887) < 8192 * t + 1887 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1887) (24576 * t + 5662) (by omega),
    s_val (24576 * t + 5662) (12288 * t + 2831) (by omega),
    s_val (12288 * t + 2831) (36864 * t + 8494) (by omega),
    s_val (36864 * t + 8494) (18432 * t + 4247) (by omega),
    s_val (18432 * t + 4247) (55296 * t + 12742) (by omega),
    s_val (55296 * t + 12742) (27648 * t + 6371) (by omega),
    s_val (27648 * t + 6371) (82944 * t + 19114) (by omega),
    s_val (82944 * t + 19114) (41472 * t + 9557) (by omega),
    s_val (41472 * t + 9557) (124416 * t + 28672) (by omega),
    s_val (124416 * t + 28672) (62208 * t + 14336) (by omega),
    s_val (62208 * t + 14336) (31104 * t + 7168) (by omega),
    s_val (31104 * t + 7168) (15552 * t + 3584) (by omega),
    s_val (15552 * t + 3584) (7776 * t + 1792) (by omega)]
  omega

lemma desc_1983 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 1983) < 8192 * t + 1983 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 1983) (24576 * t + 5950) (by omega),
    s_val (24576 * t + 5950) (12288 * t + 2975) (by omega),
    s_val (12288 * t + 2975) (36864 * t + 8926) (by omega),
    s_val (36864 * t + 8926) (18432 * t + 4463) (by omega),
    s_val (18432 * t + 4463) (55296 * t + 13390) (by omega),
    s_val (55296 * t + 13390) (27648 * t + 6695) (by omega),
    s_val (27648 * t + 6695) (82944 * t + 20086) (by omega),
    s_val (82944 * t + 20086) (41472 * t + 10043) (by omega),
    s_val (41472 * t + 10043) (124416 * t + 30130) (by omega),
    s_val (124416 * t + 30130) (62208 * t + 15065) (by omega),
    s_val (62208 * t + 15065) (186624 * t + 45196) (by omega),
    s_val (186624 * t + 45196) (93312 * t + 22598) (by omega),
    s_val (93312 * t + 22598) (46656 * t + 11299) (by omega),
    s_val (46656 * t + 11299) (139968 * t + 33898) (by omega),
    s_val (139968 * t + 33898) (69984 * t + 16949) (by omega),
    s_val (69984 * t + 16949) (209952 * t + 50848) (by omega),
    s_val (209952 * t + 50848) (104976 * t + 25424) (by omega),
    s_val (104976 * t + 25424) (52488 * t + 12712) (by omega),
    s_val (52488 * t + 12712) (26244 * t + 6356) (by omega),
    s_val (26244 * t + 6356) (13122 * t + 3178) (by omega),
    s_val (13122 * t + 3178) (6561 * t + 1589) (by omega)]
  omega

lemma desc_2015 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2015) < 8192 * t + 2015 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2015) (24576 * t + 6046) (by omega),
    s_val (24576 * t + 6046) (12288 * t + 3023) (by omega),
    s_val (12288 * t + 3023) (36864 * t + 9070) (by omega),
    s_val (36864 * t + 9070) (18432 * t + 4535) (by omega),
    s_val (18432 * t + 4535) (55296 * t + 13606) (by omega),
    s_val (55296 * t + 13606) (27648 * t + 6803) (by omega),
    s_val (27648 * t + 6803) (82944 * t + 20410) (by omega),
    s_val (82944 * t + 20410) (41472 * t + 10205) (by omega),
    s_val (41472 * t + 10205) (124416 * t + 30616) (by omega),
    s_val (124416 * t + 30616) (62208 * t + 15308) (by omega),
    s_val (62208 * t + 15308) (31104 * t + 7654) (by omega),
    s_val (31104 * t + 7654) (15552 * t + 3827) (by omega),
    s_val (15552 * t + 3827) (46656 * t + 11482) (by omega),
    s_val (46656 * t + 11482) (23328 * t + 5741) (by omega),
    s_val (23328 * t + 5741) (69984 * t + 17224) (by omega),
    s_val (69984 * t + 17224) (34992 * t + 8612) (by omega),
    s_val (34992 * t + 8612) (17496 * t + 4306) (by omega),
    s_val (17496 * t + 4306) (8748 * t + 2153) (by omega),
    s_val (8748 * t + 2153) (26244 * t + 6460) (by omega),
    s_val (26244 * t + 6460) (13122 * t + 3230) (by omega),
    s_val (13122 * t + 3230) (6561 * t + 1615) (by omega)]
  omega

lemma desc_2079 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2079) < 8192 * t + 2079 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2079) (24576 * t + 6238) (by omega),
    s_val (24576 * t + 6238) (12288 * t + 3119) (by omega),
    s_val (12288 * t + 3119) (36864 * t + 9358) (by omega),
    s_val (36864 * t + 9358) (18432 * t + 4679) (by omega),
    s_val (18432 * t + 4679) (55296 * t + 14038) (by omega),
    s_val (55296 * t + 14038) (27648 * t + 7019) (by omega),
    s_val (27648 * t + 7019) (82944 * t + 21058) (by omega),
    s_val (82944 * t + 21058) (41472 * t + 10529) (by omega),
    s_val (41472 * t + 10529) (124416 * t + 31588) (by omega),
    s_val (124416 * t + 31588) (62208 * t + 15794) (by omega),
    s_val (62208 * t + 15794) (31104 * t + 7897) (by omega),
    s_val (31104 * t + 7897) (93312 * t + 23692) (by omega),
    s_val (93312 * t + 23692) (46656 * t + 11846) (by omega),
    s_val (46656 * t + 11846) (23328 * t + 5923) (by omega),
    s_val (23328 * t + 5923) (69984 * t + 17770) (by omega),
    s_val (69984 * t + 17770) (34992 * t + 8885) (by omega),
    s_val (34992 * t + 8885) (104976 * t + 26656) (by omega),
    s_val (104976 * t + 26656) (52488 * t + 13328) (by omega),
    s_val (52488 * t + 13328) (26244 * t + 6664) (by omega),
    s_val (26244 * t + 6664) (13122 * t + 3332) (by omega),
    s_val (13122 * t + 3332) (6561 * t + 1666) (by omega)]
  omega

lemma desc_2143 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2143) < 8192 * t + 2143 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2143) (24576 * t + 6430) (by omega),
    s_val (24576 * t + 6430) (12288 * t + 3215) (by omega),
    s_val (12288 * t + 3215) (36864 * t + 9646) (by omega),
    s_val (36864 * t + 9646) (18432 * t + 4823) (by omega),
    s_val (18432 * t + 4823) (55296 * t + 14470) (by omega),
    s_val (55296 * t + 14470) (27648 * t + 7235) (by omega),
    s_val (27648 * t + 7235) (82944 * t + 21706) (by omega),
    s_val (82944 * t + 21706) (41472 * t + 10853) (by omega),
    s_val (41472 * t + 10853) (124416 * t + 32560) (by omega),
    s_val (124416 * t + 32560) (62208 * t + 16280) (by omega),
    s_val (62208 * t + 16280) (31104 * t + 8140) (by omega),
    s_val (31104 * t + 8140) (15552 * t + 4070) (by omega),
    s_val (15552 * t + 4070) (7776 * t + 2035) (by omega)]
  omega

lemma desc_2239 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2239) < 8192 * t + 2239 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2239) (24576 * t + 6718) (by omega),
    s_val (24576 * t + 6718) (12288 * t + 3359) (by omega),
    s_val (12288 * t + 3359) (36864 * t + 10078) (by omega),
    s_val (36864 * t + 10078) (18432 * t + 5039) (by omega),
    s_val (18432 * t + 5039) (55296 * t + 15118) (by omega),
    s_val (55296 * t + 15118) (27648 * t + 7559) (by omega),
    s_val (27648 * t + 7559) (82944 * t + 22678) (by omega),
    s_val (82944 * t + 22678) (41472 * t + 11339) (by omega),
    s_val (41472 * t + 11339) (124416 * t + 34018) (by omega),
    s_val (124416 * t + 34018) (62208 * t + 17009) (by omega),
    s_val (62208 * t + 17009) (186624 * t + 51028) (by omega),
    s_val (186624 * t + 51028) (93312 * t + 25514) (by omega),
    s_val (93312 * t + 25514) (46656 * t + 12757) (by omega),
    s_val (46656 * t + 12757) (139968 * t + 38272) (by omega),
    s_val (139968 * t + 38272) (69984 * t + 19136) (by omega),
    s_val (69984 * t + 19136) (34992 * t + 9568) (by omega),
    s_val (34992 * t + 9568) (17496 * t + 4784) (by omega),
    s_val (17496 * t + 4784) (8748 * t + 2392) (by omega),
    s_val (8748 * t + 2392) (4374 * t + 1196) (by omega)]
  omega

lemma desc_2271 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2271) < 8192 * t + 2271 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2271) (24576 * t + 6814) (by omega),
    s_val (24576 * t + 6814) (12288 * t + 3407) (by omega),
    s_val (12288 * t + 3407) (36864 * t + 10222) (by omega),
    s_val (36864 * t + 10222) (18432 * t + 5111) (by omega),
    s_val (18432 * t + 5111) (55296 * t + 15334) (by omega),
    s_val (55296 * t + 15334) (27648 * t + 7667) (by omega),
    s_val (27648 * t + 7667) (82944 * t + 23002) (by omega),
    s_val (82944 * t + 23002) (41472 * t + 11501) (by omega),
    s_val (41472 * t + 11501) (124416 * t + 34504) (by omega),
    s_val (124416 * t + 34504) (62208 * t + 17252) (by omega),
    s_val (62208 * t + 17252) (31104 * t + 8626) (by omega),
    s_val (31104 * t + 8626) (15552 * t + 4313) (by omega),
    s_val (15552 * t + 4313) (46656 * t + 12940) (by omega),
    s_val (46656 * t + 12940) (23328 * t + 6470) (by omega),
    s_val (23328 * t + 6470) (11664 * t + 3235) (by omega),
    s_val (11664 * t + 3235) (34992 * t + 9706) (by omega),
    s_val (34992 * t + 9706) (17496 * t + 4853) (by omega),
    s_val (17496 * t + 4853) (52488 * t + 14560) (by omega),
    s_val (52488 * t + 14560) (26244 * t + 7280) (by omega),
    s_val (26244 * t + 7280) (13122 * t + 3640) (by omega),
    s_val (13122 * t + 3640) (6561 * t + 1820) (by omega)]
  omega

lemma desc_2335 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2335) < 8192 * t + 2335 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2335) (24576 * t + 7006) (by omega),
    s_val (24576 * t + 7006) (12288 * t + 3503) (by omega),
    s_val (12288 * t + 3503) (36864 * t + 10510) (by omega),
    s_val (36864 * t + 10510) (18432 * t + 5255) (by omega),
    s_val (18432 * t + 5255) (55296 * t + 15766) (by omega),
    s_val (55296 * t + 15766) (27648 * t + 7883) (by omega),
    s_val (27648 * t + 7883) (82944 * t + 23650) (by omega),
    s_val (82944 * t + 23650) (41472 * t + 11825) (by omega),
    s_val (41472 * t + 11825) (124416 * t + 35476) (by omega),
    s_val (124416 * t + 35476) (62208 * t + 17738) (by omega),
    s_val (62208 * t + 17738) (31104 * t + 8869) (by omega),
    s_val (31104 * t + 8869) (93312 * t + 26608) (by omega),
    s_val (93312 * t + 26608) (46656 * t + 13304) (by omega),
    s_val (46656 * t + 13304) (23328 * t + 6652) (by omega),
    s_val (23328 * t + 6652) (11664 * t + 3326) (by omega),
    s_val (11664 * t + 3326) (5832 * t + 1663) (by omega)]
  omega

lemma desc_2399 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2399) < 8192 * t + 2399 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2399) (24576 * t + 7198) (by omega),
    s_val (24576 * t + 7198) (12288 * t + 3599) (by omega),
    s_val (12288 * t + 3599) (36864 * t + 10798) (by omega),
    s_val (36864 * t + 10798) (18432 * t + 5399) (by omega),
    s_val (18432 * t + 5399) (55296 * t + 16198) (by omega),
    s_val (55296 * t + 16198) (27648 * t + 8099) (by omega),
    s_val (27648 * t + 8099) (82944 * t + 24298) (by omega),
    s_val (82944 * t + 24298) (41472 * t + 12149) (by omega),
    s_val (41472 * t + 12149) (124416 * t + 36448) (by omega),
    s_val (124416 * t + 36448) (62208 * t + 18224) (by omega),
    s_val (62208 * t + 18224) (31104 * t + 9112) (by omega),
    s_val (31104 * t + 9112) (15552 * t + 4556) (by omega),
    s_val (15552 * t + 4556) (7776 * t + 2278) (by omega)]
  omega

lemma desc_2431 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2431) < 8192 * t + 2431 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2431) (24576 * t + 7294) (by omega),
    s_val (24576 * t + 7294) (12288 * t + 3647) (by omega),
    s_val (12288 * t + 3647) (36864 * t + 10942) (by omega),
    s_val (36864 * t + 10942) (18432 * t + 5471) (by omega),
    s_val (18432 * t + 5471) (55296 * t + 16414) (by omega),
    s_val (55296 * t + 16414) (27648 * t + 8207) (by omega),
    s_val (27648 * t + 8207) (82944 * t + 24622) (by omega),
    s_val (82944 * t + 24622) (41472 * t + 12311) (by omega),
    s_val (41472 * t + 12311) (124416 * t + 36934) (by omega),
    s_val (124416 * t + 36934) (62208 * t + 18467) (by omega),
    s_val (62208 * t + 18467) (186624 * t + 55402) (by omega),
    s_val (186624 * t + 55402) (93312 * t + 27701) (by omega),
    s_val (93312 * t + 27701) (279936 * t + 83104) (by omega),
    s_val (279936 * t + 83104) (139968 * t + 41552) (by omega),
    s_val (139968 * t + 41552) (69984 * t + 20776) (by omega),
    s_val (69984 * t + 20776) (34992 * t + 10388) (by omega),
    s_val (34992 * t + 10388) (17496 * t + 5194) (by omega),
    s_val (17496 * t + 5194) (8748 * t + 2597) (by omega),
    s_val (8748 * t + 2597) (26244 * t + 7792) (by omega),
    s_val (26244 * t + 7792) (13122 * t + 3896) (by omega),
    s_val (13122 * t + 3896) (6561 * t + 1948) (by omega)]
  omega

lemma desc_2591 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2591) < 8192 * t + 2591 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2591) (24576 * t + 7774) (by omega),
    s_val (24576 * t + 7774) (12288 * t + 3887) (by omega),
    s_val (12288 * t + 3887) (36864 * t + 11662) (by omega),
    s_val (36864 * t + 11662) (18432 * t + 5831) (by omega),
    s_val (18432 * t + 5831) (55296 * t + 17494) (by omega),
    s_val (55296 * t + 17494) (27648 * t + 8747) (by omega),
    s_val (27648 * t + 8747) (82944 * t + 26242) (by omega),
    s_val (82944 * t + 26242) (41472 * t + 13121) (by omega),
    s_val (41472 * t + 13121) (124416 * t + 39364) (by omega),
    s_val (124416 * t + 39364) (62208 * t + 19682) (by omega),
    s_val (62208 * t + 19682) (31104 * t + 9841) (by omega),
    s_val (31104 * t + 9841) (93312 * t + 29524) (by omega),
    s_val (93312 * t + 29524) (46656 * t + 14762) (by omega),
    s_val (46656 * t + 14762) (23328 * t + 7381) (by omega),
    s_val (23328 * t + 7381) (69984 * t + 22144) (by omega),
    s_val (69984 * t + 22144) (34992 * t + 11072) (by omega),
    s_val (34992 * t + 11072) (17496 * t + 5536) (by omega),
    s_val (17496 * t + 5536) (8748 * t + 2768) (by omega),
    s_val (8748 * t + 2768) (4374 * t + 1384) (by omega)]
  omega

lemma desc_2623 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2623) < 8192 * t + 2623 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2623) (24576 * t + 7870) (by omega),
    s_val (24576 * t + 7870) (12288 * t + 3935) (by omega),
    s_val (12288 * t + 3935) (36864 * t + 11806) (by omega),
    s_val (36864 * t + 11806) (18432 * t + 5903) (by omega),
    s_val (18432 * t + 5903) (55296 * t + 17710) (by omega),
    s_val (55296 * t + 17710) (27648 * t + 8855) (by omega),
    s_val (27648 * t + 8855) (82944 * t + 26566) (by omega),
    s_val (82944 * t + 26566) (41472 * t + 13283) (by omega),
    s_val (41472 * t + 13283) (124416 * t + 39850) (by omega),
    s_val (124416 * t + 39850) (62208 * t + 19925) (by omega),
    s_val (62208 * t + 19925) (186624 * t + 59776) (by omega),
    s_val (186624 * t + 59776) (93312 * t + 29888) (by omega),
    s_val (93312 * t + 29888) (46656 * t + 14944) (by omega),
    s_val (46656 * t + 14944) (23328 * t + 7472) (by omega),
    s_val (23328 * t + 7472) (11664 * t + 3736) (by omega),
    s_val (11664 * t + 3736) (5832 * t + 1868) (by omega)]
  omega

lemma desc_2655 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2655) < 8192 * t + 2655 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2655) (24576 * t + 7966) (by omega),
    s_val (24576 * t + 7966) (12288 * t + 3983) (by omega),
    s_val (12288 * t + 3983) (36864 * t + 11950) (by omega),
    s_val (36864 * t + 11950) (18432 * t + 5975) (by omega),
    s_val (18432 * t + 5975) (55296 * t + 17926) (by omega),
    s_val (55296 * t + 17926) (27648 * t + 8963) (by omega),
    s_val (27648 * t + 8963) (82944 * t + 26890) (by omega),
    s_val (82944 * t + 26890) (41472 * t + 13445) (by omega),
    s_val (41472 * t + 13445) (124416 * t + 40336) (by omega),
    s_val (124416 * t + 40336) (62208 * t + 20168) (by omega),
    s_val (62208 * t + 20168) (31104 * t + 10084) (by omega),
    s_val (31104 * t + 10084) (15552 * t + 5042) (by omega),
    s_val (15552 * t + 5042) (7776 * t + 2521) (by omega)]
  omega

lemma desc_2783 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2783) < 8192 * t + 2783 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2783) (24576 * t + 8350) (by omega),
    s_val (24576 * t + 8350) (12288 * t + 4175) (by omega),
    s_val (12288 * t + 4175) (36864 * t + 12526) (by omega),
    s_val (36864 * t + 12526) (18432 * t + 6263) (by omega),
    s_val (18432 * t + 6263) (55296 * t + 18790) (by omega),
    s_val (55296 * t + 18790) (27648 * t + 9395) (by omega),
    s_val (27648 * t + 9395) (82944 * t + 28186) (by omega),
    s_val (82944 * t + 28186) (41472 * t + 14093) (by omega),
    s_val (41472 * t + 14093) (124416 * t + 42280) (by omega),
    s_val (124416 * t + 42280) (62208 * t + 21140) (by omega),
    s_val (62208 * t + 21140) (31104 * t + 10570) (by omega),
    s_val (31104 * t + 10570) (15552 * t + 5285) (by omega),
    s_val (15552 * t + 5285) (46656 * t + 15856) (by omega),
    s_val (46656 * t + 15856) (23328 * t + 7928) (by omega),
    s_val (23328 * t + 7928) (11664 * t + 3964) (by omega),
    s_val (11664 * t + 3964) (5832 * t + 1982) (by omega)]
  omega

lemma desc_2911 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2911) < 8192 * t + 2911 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2911) (24576 * t + 8734) (by omega),
    s_val (24576 * t + 8734) (12288 * t + 4367) (by omega),
    s_val (12288 * t + 4367) (36864 * t + 13102) (by omega),
    s_val (36864 * t + 13102) (18432 * t + 6551) (by omega),
    s_val (18432 * t + 6551) (55296 * t + 19654) (by omega),
    s_val (55296 * t + 19654) (27648 * t + 9827) (by omega),
    s_val (27648 * t + 9827) (82944 * t + 29482) (by omega),
    s_val (82944 * t + 29482) (41472 * t + 14741) (by omega),
    s_val (41472 * t + 14741) (124416 * t + 44224) (by omega),
    s_val (124416 * t + 44224) (62208 * t + 22112) (by omega),
    s_val (62208 * t + 22112) (31104 * t + 11056) (by omega),
    s_val (31104 * t + 11056) (15552 * t + 5528) (by omega),
    s_val (15552 * t + 5528) (7776 * t + 2764) (by omega)]
  omega

lemma desc_2975 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 2975) < 8192 * t + 2975 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 2975) (24576 * t + 8926) (by omega),
    s_val (24576 * t + 8926) (12288 * t + 4463) (by omega),
    s_val (12288 * t + 4463) (36864 * t + 13390) (by omega),
    s_val (36864 * t + 13390) (18432 * t + 6695) (by omega),
    s_val (18432 * t + 6695) (55296 * t + 20086) (by omega),
    s_val (55296 * t + 20086) (27648 * t + 10043) (by omega),
    s_val (27648 * t + 10043) (82944 * t + 30130) (by omega),
    s_val (82944 * t + 30130) (41472 * t + 15065) (by omega),
    s_val (41472 * t + 15065) (124416 * t + 45196) (by omega),
    s_val (124416 * t + 45196) (62208 * t + 22598) (by omega),
    s_val (62208 * t + 22598) (31104 * t + 11299) (by omega),
    s_val (31104 * t + 11299) (93312 * t + 33898) (by omega),
    s_val (93312 * t + 33898) (46656 * t + 16949) (by omega),
    s_val (46656 * t + 16949) (139968 * t + 50848) (by omega),
    s_val (139968 * t + 50848) (69984 * t + 25424) (by omega),
    s_val (69984 * t + 25424) (34992 * t + 12712) (by omega),
    s_val (34992 * t + 12712) (17496 * t + 6356) (by omega),
    s_val (17496 * t + 6356) (8748 * t + 3178) (by omega),
    s_val (8748 * t + 3178) (4374 * t + 1589) (by omega)]
  omega

lemma desc_3039 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3039) < 8192 * t + 3039 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3039) (24576 * t + 9118) (by omega),
    s_val (24576 * t + 9118) (12288 * t + 4559) (by omega),
    s_val (12288 * t + 4559) (36864 * t + 13678) (by omega),
    s_val (36864 * t + 13678) (18432 * t + 6839) (by omega),
    s_val (18432 * t + 6839) (55296 * t + 20518) (by omega),
    s_val (55296 * t + 20518) (27648 * t + 10259) (by omega),
    s_val (27648 * t + 10259) (82944 * t + 30778) (by omega),
    s_val (82944 * t + 30778) (41472 * t + 15389) (by omega),
    s_val (41472 * t + 15389) (124416 * t + 46168) (by omega),
    s_val (124416 * t + 46168) (62208 * t + 23084) (by omega),
    s_val (62208 * t + 23084) (31104 * t + 11542) (by omega),
    s_val (31104 * t + 11542) (15552 * t + 5771) (by omega),
    s_val (15552 * t + 5771) (46656 * t + 17314) (by omega),
    s_val (46656 * t + 17314) (23328 * t + 8657) (by omega),
    s_val (23328 * t + 8657) (69984 * t + 25972) (by omega),
    s_val (69984 * t + 25972) (34992 * t + 12986) (by omega),
    s_val (34992 * t + 12986) (17496 * t + 6493) (by omega),
    s_val (17496 * t + 6493) (52488 * t + 19480) (by omega),
    s_val (52488 * t + 19480) (26244 * t + 9740) (by omega),
    s_val (26244 * t + 9740) (13122 * t + 4870) (by omega),
    s_val (13122 * t + 4870) (6561 * t + 2435) (by omega)]
  omega

lemma desc_3135 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3135) < 8192 * t + 3135 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3135) (24576 * t + 9406) (by omega),
    s_val (24576 * t + 9406) (12288 * t + 4703) (by omega),
    s_val (12288 * t + 4703) (36864 * t + 14110) (by omega),
    s_val (36864 * t + 14110) (18432 * t + 7055) (by omega),
    s_val (18432 * t + 7055) (55296 * t + 21166) (by omega),
    s_val (55296 * t + 21166) (27648 * t + 10583) (by omega),
    s_val (27648 * t + 10583) (82944 * t + 31750) (by omega),
    s_val (82944 * t + 31750) (41472 * t + 15875) (by omega),
    s_val (41472 * t + 15875) (124416 * t + 47626) (by omega),
    s_val (124416 * t + 47626) (62208 * t + 23813) (by omega),
    s_val (62208 * t + 23813) (186624 * t + 71440) (by omega),
    s_val (186624 * t + 71440) (93312 * t + 35720) (by omega),
    s_val (93312 * t + 35720) (46656 * t + 17860) (by omega),
    s_val (46656 * t + 17860) (23328 * t + 8930) (by omega),
    s_val (23328 * t + 8930) (11664 * t + 4465) (by omega),
    s_val (11664 * t + 4465) (34992 * t + 13396) (by omega),
    s_val (34992 * t + 13396) (17496 * t + 6698) (by omega),
    s_val (17496 * t + 6698) (8748 * t + 3349) (by omega),
    s_val (8748 * t + 3349) (26244 * t + 10048) (by omega),
    s_val (26244 * t + 10048) (13122 * t + 5024) (by omega),
    s_val (13122 * t + 5024) (6561 * t + 2512) (by omega)]
  omega

lemma desc_3167 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3167) < 8192 * t + 3167 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3167) (24576 * t + 9502) (by omega),
    s_val (24576 * t + 9502) (12288 * t + 4751) (by omega),
    s_val (12288 * t + 4751) (36864 * t + 14254) (by omega),
    s_val (36864 * t + 14254) (18432 * t + 7127) (by omega),
    s_val (18432 * t + 7127) (55296 * t + 21382) (by omega),
    s_val (55296 * t + 21382) (27648 * t + 10691) (by omega),
    s_val (27648 * t + 10691) (82944 * t + 32074) (by omega),
    s_val (82944 * t + 32074) (41472 * t + 16037) (by omega),
    s_val (41472 * t + 16037) (124416 * t + 48112) (by omega),
    s_val (124416 * t + 48112) (62208 * t + 24056) (by omega),
    s_val (62208 * t + 24056) (31104 * t + 12028) (by omega),
    s_val (31104 * t + 12028) (15552 * t + 6014) (by omega),
    s_val (15552 * t + 6014) (7776 * t + 3007) (by omega)]
  omega

lemma desc_3295 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3295) < 8192 * t + 3295 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3295) (24576 * t + 9886) (by omega),
    s_val (24576 * t + 9886) (12288 * t + 4943) (by omega),
    s_val (12288 * t + 4943) (36864 * t + 14830) (by omega),
    s_val (36864 * t + 14830) (18432 * t + 7415) (by omega),
    s_val (18432 * t + 7415) (55296 * t + 22246) (by omega),
    s_val (55296 * t + 22246) (27648 * t + 11123) (by omega),
    s_val (27648 * t + 11123) (82944 * t + 33370) (by omega),
    s_val (82944 * t + 33370) (41472 * t + 16685) (by omega),
    s_val (41472 * t + 16685) (124416 * t + 50056) (by omega),
    s_val (124416 * t + 50056) (62208 * t + 25028) (by omega),
    s_val (62208 * t + 25028) (31104 * t + 12514) (by omega),
    s_val (31104 * t + 12514) (15552 * t + 6257) (by omega),
    s_val (15552 * t + 6257) (46656 * t + 18772) (by omega),
    s_val (46656 * t + 18772) (23328 * t + 9386) (by omega),
    s_val (23328 * t + 9386) (11664 * t + 4693) (by omega),
    s_val (11664 * t + 4693) (34992 * t + 14080) (by omega),
    s_val (34992 * t + 14080) (17496 * t + 7040) (by omega),
    s_val (17496 * t + 7040) (8748 * t + 3520) (by omega),
    s_val (8748 * t + 3520) (4374 * t + 1760) (by omega)]
  omega

lemma desc_3359 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3359) < 8192 * t + 3359 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3359) (24576 * t + 10078) (by omega),
    s_val (24576 * t + 10078) (12288 * t + 5039) (by omega),
    s_val (12288 * t + 5039) (36864 * t + 15118) (by omega),
    s_val (36864 * t + 15118) (18432 * t + 7559) (by omega),
    s_val (18432 * t + 7559) (55296 * t + 22678) (by omega),
    s_val (55296 * t + 22678) (27648 * t + 11339) (by omega),
    s_val (27648 * t + 11339) (82944 * t + 34018) (by omega),
    s_val (82944 * t + 34018) (41472 * t + 17009) (by omega),
    s_val (41472 * t + 17009) (124416 * t + 51028) (by omega),
    s_val (124416 * t + 51028) (62208 * t + 25514) (by omega),
    s_val (62208 * t + 25514) (31104 * t + 12757) (by omega),
    s_val (31104 * t + 12757) (93312 * t + 38272) (by omega),
    s_val (93312 * t + 38272) (46656 * t + 19136) (by omega),
    s_val (46656 * t + 19136) (23328 * t + 9568) (by omega),
    s_val (23328 * t + 9568) (11664 * t + 4784) (by omega),
    s_val (11664 * t + 4784) (5832 * t + 2392) (by omega)]
  omega

lemma desc_3423 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3423) < 8192 * t + 3423 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3423) (24576 * t + 10270) (by omega),
    s_val (24576 * t + 10270) (12288 * t + 5135) (by omega),
    s_val (12288 * t + 5135) (36864 * t + 15406) (by omega),
    s_val (36864 * t + 15406) (18432 * t + 7703) (by omega),
    s_val (18432 * t + 7703) (55296 * t + 23110) (by omega),
    s_val (55296 * t + 23110) (27648 * t + 11555) (by omega),
    s_val (27648 * t + 11555) (82944 * t + 34666) (by omega),
    s_val (82944 * t + 34666) (41472 * t + 17333) (by omega),
    s_val (41472 * t + 17333) (124416 * t + 52000) (by omega),
    s_val (124416 * t + 52000) (62208 * t + 26000) (by omega),
    s_val (62208 * t + 26000) (31104 * t + 13000) (by omega),
    s_val (31104 * t + 13000) (15552 * t + 6500) (by omega),
    s_val (15552 * t + 6500) (7776 * t + 3250) (by omega)]
  omega

lemma desc_3455 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3455) < 8192 * t + 3455 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3455) (24576 * t + 10366) (by omega),
    s_val (24576 * t + 10366) (12288 * t + 5183) (by omega),
    s_val (12288 * t + 5183) (36864 * t + 15550) (by omega),
    s_val (36864 * t + 15550) (18432 * t + 7775) (by omega),
    s_val (18432 * t + 7775) (55296 * t + 23326) (by omega),
    s_val (55296 * t + 23326) (27648 * t + 11663) (by omega),
    s_val (27648 * t + 11663) (82944 * t + 34990) (by omega),
    s_val (82944 * t + 34990) (41472 * t + 17495) (by omega),
    s_val (41472 * t + 17495) (124416 * t + 52486) (by omega),
    s_val (124416 * t + 52486) (62208 * t + 26243) (by omega),
    s_val (62208 * t + 26243) (186624 * t + 78730) (by omega),
    s_val (186624 * t + 78730) (93312 * t + 39365) (by omega),
    s_val (93312 * t + 39365) (279936 * t + 118096) (by omega),
    s_val (279936 * t + 118096) (139968 * t + 59048) (by omega),
    s_val (139968 * t + 59048) (69984 * t + 29524) (by omega),
    s_val (69984 * t + 29524) (34992 * t + 14762) (by omega),
    s_val (34992 * t + 14762) (17496 * t + 7381) (by omega),
    s_val (17496 * t + 7381) (52488 * t + 22144) (by omega),
    s_val (52488 * t + 22144) (26244 * t + 11072) (by omega),
    s_val (26244 * t + 11072) (13122 * t + 5536) (by omega),
    s_val (13122 * t + 5536) (6561 * t + 2768) (by omega)]
  omega

lemma desc_3551 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3551) < 8192 * t + 3551 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3551) (24576 * t + 10654) (by omega),
    s_val (24576 * t + 10654) (12288 * t + 5327) (by omega),
    s_val (12288 * t + 5327) (36864 * t + 15982) (by omega),
    s_val (36864 * t + 15982) (18432 * t + 7991) (by omega),
    s_val (18432 * t + 7991) (55296 * t + 23974) (by omega),
    s_val (55296 * t + 23974) (27648 * t + 11987) (by omega),
    s_val (27648 * t + 11987) (82944 * t + 35962) (by omega),
    s_val (82944 * t + 35962) (41472 * t + 17981) (by omega),
    s_val (41472 * t + 17981) (124416 * t + 53944) (by omega),
    s_val (124416 * t + 53944) (62208 * t + 26972) (by omega),
    s_val (62208 * t + 26972) (31104 * t + 13486) (by omega),
    s_val (31104 * t + 13486) (15552 * t + 6743) (by omega),
    s_val (15552 * t + 6743) (46656 * t + 20230) (by omega),
    s_val (46656 * t + 20230) (23328 * t + 10115) (by omega),
    s_val (23328 * t + 10115) (69984 * t + 30346) (by omega),
    s_val (69984 * t + 30346) (34992 * t + 15173) (by omega),
    s_val (34992 * t + 15173) (104976 * t + 45520) (by omega),
    s_val (104976 * t + 45520) (52488 * t + 22760) (by omega),
    s_val (52488 * t + 22760) (26244 * t + 11380) (by omega),
    s_val (26244 * t + 11380) (13122 * t + 5690) (by omega),
    s_val (13122 * t + 5690) (6561 * t + 2845) (by omega)]
  omega

lemma desc_3647 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3647) < 8192 * t + 3647 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3647) (24576 * t + 10942) (by omega),
    s_val (24576 * t + 10942) (12288 * t + 5471) (by omega),
    s_val (12288 * t + 5471) (36864 * t + 16414) (by omega),
    s_val (36864 * t + 16414) (18432 * t + 8207) (by omega),
    s_val (18432 * t + 8207) (55296 * t + 24622) (by omega),
    s_val (55296 * t + 24622) (27648 * t + 12311) (by omega),
    s_val (27648 * t + 12311) (82944 * t + 36934) (by omega),
    s_val (82944 * t + 36934) (41472 * t + 18467) (by omega),
    s_val (41472 * t + 18467) (124416 * t + 55402) (by omega),
    s_val (124416 * t + 55402) (62208 * t + 27701) (by omega),
    s_val (62208 * t + 27701) (186624 * t + 83104) (by omega),
    s_val (186624 * t + 83104) (93312 * t + 41552) (by omega),
    s_val (93312 * t + 41552) (46656 * t + 20776) (by omega),
    s_val (46656 * t + 20776) (23328 * t + 10388) (by omega),
    s_val (23328 * t + 10388) (11664 * t + 5194) (by omega),
    s_val (11664 * t + 5194) (5832 * t + 2597) (by omega)]
  omega

lemma desc_3679 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3679) < 8192 * t + 3679 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3679) (24576 * t + 11038) (by omega),
    s_val (24576 * t + 11038) (12288 * t + 5519) (by omega),
    s_val (12288 * t + 5519) (36864 * t + 16558) (by omega),
    s_val (36864 * t + 16558) (18432 * t + 8279) (by omega),
    s_val (18432 * t + 8279) (55296 * t + 24838) (by omega),
    s_val (55296 * t + 24838) (27648 * t + 12419) (by omega),
    s_val (27648 * t + 12419) (82944 * t + 37258) (by omega),
    s_val (82944 * t + 37258) (41472 * t + 18629) (by omega),
    s_val (41472 * t + 18629) (124416 * t + 55888) (by omega),
    s_val (124416 * t + 55888) (62208 * t + 27944) (by omega),
    s_val (62208 * t + 27944) (31104 * t + 13972) (by omega),
    s_val (31104 * t + 13972) (15552 * t + 6986) (by omega),
    s_val (15552 * t + 6986) (7776 * t + 3493) (by omega)]
  omega

lemma desc_3807 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3807) < 8192 * t + 3807 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3807) (24576 * t + 11422) (by omega),
    s_val (24576 * t + 11422) (12288 * t + 5711) (by omega),
    s_val (12288 * t + 5711) (36864 * t + 17134) (by omega),
    s_val (36864 * t + 17134) (18432 * t + 8567) (by omega),
    s_val (18432 * t + 8567) (55296 * t + 25702) (by omega),
    s_val (55296 * t + 25702) (27648 * t + 12851) (by omega),
    s_val (27648 * t + 12851) (82944 * t + 38554) (by omega),
    s_val (82944 * t + 38554) (41472 * t + 19277) (by omega),
    s_val (41472 * t + 19277) (124416 * t + 57832) (by omega),
    s_val (124416 * t + 57832) (62208 * t + 28916) (by omega),
    s_val (62208 * t + 28916) (31104 * t + 14458) (by omega),
    s_val (31104 * t + 14458) (15552 * t + 7229) (by omega),
    s_val (15552 * t + 7229) (46656 * t + 21688) (by omega),
    s_val (46656 * t + 21688) (23328 * t + 10844) (by omega),
    s_val (23328 * t + 10844) (11664 * t + 5422) (by omega),
    s_val (11664 * t + 5422) (5832 * t + 2711) (by omega)]
  omega

lemma desc_3903 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3903) < 8192 * t + 3903 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3903) (24576 * t + 11710) (by omega),
    s_val (24576 * t + 11710) (12288 * t + 5855) (by omega),
    s_val (12288 * t + 5855) (36864 * t + 17566) (by omega),
    s_val (36864 * t + 17566) (18432 * t + 8783) (by omega),
    s_val (18432 * t + 8783) (55296 * t + 26350) (by omega),
    s_val (55296 * t + 26350) (27648 * t + 13175) (by omega),
    s_val (27648 * t + 13175) (82944 * t + 39526) (by omega),
    s_val (82944 * t + 39526) (41472 * t + 19763) (by omega),
    s_val (41472 * t + 19763) (124416 * t + 59290) (by omega),
    s_val (124416 * t + 59290) (62208 * t + 29645) (by omega),
    s_val (62208 * t + 29645) (186624 * t + 88936) (by omega),
    s_val (186624 * t + 88936) (93312 * t + 44468) (by omega),
    s_val (93312 * t + 44468) (46656 * t + 22234) (by omega),
    s_val (46656 * t + 22234) (23328 * t + 11117) (by omega),
    s_val (23328 * t + 11117) (69984 * t + 33352) (by omega),
    s_val (69984 * t + 33352) (34992 * t + 16676) (by omega),
    s_val (34992 * t + 16676) (17496 * t + 8338) (by omega),
    s_val (17496 * t + 8338) (8748 * t + 4169) (by omega),
    s_val (8748 * t + 4169) (26244 * t + 12508) (by omega),
    s_val (26244 * t + 12508) (13122 * t + 6254) (by omega),
    s_val (13122 * t + 6254) (6561 * t + 3127) (by omega)]
  omega

lemma desc_3935 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3935) < 8192 * t + 3935 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3935) (24576 * t + 11806) (by omega),
    s_val (24576 * t + 11806) (12288 * t + 5903) (by omega),
    s_val (12288 * t + 5903) (36864 * t + 17710) (by omega),
    s_val (36864 * t + 17710) (18432 * t + 8855) (by omega),
    s_val (18432 * t + 8855) (55296 * t + 26566) (by omega),
    s_val (55296 * t + 26566) (27648 * t + 13283) (by omega),
    s_val (27648 * t + 13283) (82944 * t + 39850) (by omega),
    s_val (82944 * t + 39850) (41472 * t + 19925) (by omega),
    s_val (41472 * t + 19925) (124416 * t + 59776) (by omega),
    s_val (124416 * t + 59776) (62208 * t + 29888) (by omega),
    s_val (62208 * t + 29888) (31104 * t + 14944) (by omega),
    s_val (31104 * t + 14944) (15552 * t + 7472) (by omega),
    s_val (15552 * t + 7472) (7776 * t + 3736) (by omega)]
  omega

lemma desc_3967 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 3967) < 8192 * t + 3967 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 3967) (24576 * t + 11902) (by omega),
    s_val (24576 * t + 11902) (12288 * t + 5951) (by omega),
    s_val (12288 * t + 5951) (36864 * t + 17854) (by omega),
    s_val (36864 * t + 17854) (18432 * t + 8927) (by omega),
    s_val (18432 * t + 8927) (55296 * t + 26782) (by omega),
    s_val (55296 * t + 26782) (27648 * t + 13391) (by omega),
    s_val (27648 * t + 13391) (82944 * t + 40174) (by omega),
    s_val (82944 * t + 40174) (41472 * t + 20087) (by omega),
    s_val (41472 * t + 20087) (124416 * t + 60262) (by omega),
    s_val (124416 * t + 60262) (62208 * t + 30131) (by omega),
    s_val (62208 * t + 30131) (186624 * t + 90394) (by omega),
    s_val (186624 * t + 90394) (93312 * t + 45197) (by omega),
    s_val (93312 * t + 45197) (279936 * t + 135592) (by omega),
    s_val (279936 * t + 135592) (139968 * t + 67796) (by omega),
    s_val (139968 * t + 67796) (69984 * t + 33898) (by omega),
    s_val (69984 * t + 33898) (34992 * t + 16949) (by omega),
    s_val (34992 * t + 16949) (104976 * t + 50848) (by omega),
    s_val (104976 * t + 50848) (52488 * t + 25424) (by omega),
    s_val (52488 * t + 25424) (26244 * t + 12712) (by omega),
    s_val (26244 * t + 12712) (13122 * t + 6356) (by omega),
    s_val (13122 * t + 6356) (6561 * t + 3178) (by omega)]
  omega

lemma desc_4063 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4063) < 8192 * t + 4063 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4063) (24576 * t + 12190) (by omega),
    s_val (24576 * t + 12190) (12288 * t + 6095) (by omega),
    s_val (12288 * t + 6095) (36864 * t + 18286) (by omega),
    s_val (36864 * t + 18286) (18432 * t + 9143) (by omega),
    s_val (18432 * t + 9143) (55296 * t + 27430) (by omega),
    s_val (55296 * t + 27430) (27648 * t + 13715) (by omega),
    s_val (27648 * t + 13715) (82944 * t + 41146) (by omega),
    s_val (82944 * t + 41146) (41472 * t + 20573) (by omega),
    s_val (41472 * t + 20573) (124416 * t + 61720) (by omega),
    s_val (124416 * t + 61720) (62208 * t + 30860) (by omega),
    s_val (62208 * t + 30860) (31104 * t + 15430) (by omega),
    s_val (31104 * t + 15430) (15552 * t + 7715) (by omega),
    s_val (15552 * t + 7715) (46656 * t + 23146) (by omega),
    s_val (46656 * t + 23146) (23328 * t + 11573) (by omega),
    s_val (23328 * t + 11573) (69984 * t + 34720) (by omega),
    s_val (69984 * t + 34720) (34992 * t + 17360) (by omega),
    s_val (34992 * t + 17360) (17496 * t + 8680) (by omega),
    s_val (17496 * t + 8680) (8748 * t + 4340) (by omega),
    s_val (8748 * t + 4340) (4374 * t + 2170) (by omega)]
  omega

lemma desc_4159 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4159) < 8192 * t + 4159 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4159) (24576 * t + 12478) (by omega),
    s_val (24576 * t + 12478) (12288 * t + 6239) (by omega),
    s_val (12288 * t + 6239) (36864 * t + 18718) (by omega),
    s_val (36864 * t + 18718) (18432 * t + 9359) (by omega),
    s_val (18432 * t + 9359) (55296 * t + 28078) (by omega),
    s_val (55296 * t + 28078) (27648 * t + 14039) (by omega),
    s_val (27648 * t + 14039) (82944 * t + 42118) (by omega),
    s_val (82944 * t + 42118) (41472 * t + 21059) (by omega),
    s_val (41472 * t + 21059) (124416 * t + 63178) (by omega),
    s_val (124416 * t + 63178) (62208 * t + 31589) (by omega),
    s_val (62208 * t + 31589) (186624 * t + 94768) (by omega),
    s_val (186624 * t + 94768) (93312 * t + 47384) (by omega),
    s_val (93312 * t + 47384) (46656 * t + 23692) (by omega),
    s_val (46656 * t + 23692) (23328 * t + 11846) (by omega),
    s_val (23328 * t + 11846) (11664 * t + 5923) (by omega),
    s_val (11664 * t + 5923) (34992 * t + 17770) (by omega),
    s_val (34992 * t + 17770) (17496 * t + 8885) (by omega),
    s_val (17496 * t + 8885) (52488 * t + 26656) (by omega),
    s_val (52488 * t + 26656) (26244 * t + 13328) (by omega),
    s_val (26244 * t + 13328) (13122 * t + 6664) (by omega),
    s_val (13122 * t + 6664) (6561 * t + 3332) (by omega)]
  omega

lemma desc_4191 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4191) < 8192 * t + 4191 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4191) (24576 * t + 12574) (by omega),
    s_val (24576 * t + 12574) (12288 * t + 6287) (by omega),
    s_val (12288 * t + 6287) (36864 * t + 18862) (by omega),
    s_val (36864 * t + 18862) (18432 * t + 9431) (by omega),
    s_val (18432 * t + 9431) (55296 * t + 28294) (by omega),
    s_val (55296 * t + 28294) (27648 * t + 14147) (by omega),
    s_val (27648 * t + 14147) (82944 * t + 42442) (by omega),
    s_val (82944 * t + 42442) (41472 * t + 21221) (by omega),
    s_val (41472 * t + 21221) (124416 * t + 63664) (by omega),
    s_val (124416 * t + 63664) (62208 * t + 31832) (by omega),
    s_val (62208 * t + 31832) (31104 * t + 15916) (by omega),
    s_val (31104 * t + 15916) (15552 * t + 7958) (by omega),
    s_val (15552 * t + 7958) (7776 * t + 3979) (by omega)]
  omega

lemma desc_4223 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4223) < 8192 * t + 4223 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4223) (24576 * t + 12670) (by omega),
    s_val (24576 * t + 12670) (12288 * t + 6335) (by omega),
    s_val (12288 * t + 6335) (36864 * t + 19006) (by omega),
    s_val (36864 * t + 19006) (18432 * t + 9503) (by omega),
    s_val (18432 * t + 9503) (55296 * t + 28510) (by omega),
    s_val (55296 * t + 28510) (27648 * t + 14255) (by omega),
    s_val (27648 * t + 14255) (82944 * t + 42766) (by omega),
    s_val (82944 * t + 42766) (41472 * t + 21383) (by omega),
    s_val (41472 * t + 21383) (124416 * t + 64150) (by omega),
    s_val (124416 * t + 64150) (62208 * t + 32075) (by omega),
    s_val (62208 * t + 32075) (186624 * t + 96226) (by omega),
    s_val (186624 * t + 96226) (93312 * t + 48113) (by omega),
    s_val (93312 * t + 48113) (279936 * t + 144340) (by omega),
    s_val (279936 * t + 144340) (139968 * t + 72170) (by omega),
    s_val (139968 * t + 72170) (69984 * t + 36085) (by omega),
    s_val (69984 * t + 36085) (209952 * t + 108256) (by omega),
    s_val (209952 * t + 108256) (104976 * t + 54128) (by omega),
    s_val (104976 * t + 54128) (52488 * t + 27064) (by omega),
    s_val (52488 * t + 27064) (26244 * t + 13532) (by omega),
    s_val (26244 * t + 13532) (13122 * t + 6766) (by omega),
    s_val (13122 * t + 6766) (6561 * t + 3383) (by omega)]
  omega

lemma desc_4383 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4383) < 8192 * t + 4383 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4383) (24576 * t + 13150) (by omega),
    s_val (24576 * t + 13150) (12288 * t + 6575) (by omega),
    s_val (12288 * t + 6575) (36864 * t + 19726) (by omega),
    s_val (36864 * t + 19726) (18432 * t + 9863) (by omega),
    s_val (18432 * t + 9863) (55296 * t + 29590) (by omega),
    s_val (55296 * t + 29590) (27648 * t + 14795) (by omega),
    s_val (27648 * t + 14795) (82944 * t + 44386) (by omega),
    s_val (82944 * t + 44386) (41472 * t + 22193) (by omega),
    s_val (41472 * t + 22193) (124416 * t + 66580) (by omega),
    s_val (124416 * t + 66580) (62208 * t + 33290) (by omega),
    s_val (62208 * t + 33290) (31104 * t + 16645) (by omega),
    s_val (31104 * t + 16645) (93312 * t + 49936) (by omega),
    s_val (93312 * t + 49936) (46656 * t + 24968) (by omega),
    s_val (46656 * t + 24968) (23328 * t + 12484) (by omega),
    s_val (23328 * t + 12484) (11664 * t + 6242) (by omega),
    s_val (11664 * t + 6242) (5832 * t + 3121) (by omega)]
  omega

lemma desc_4447 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4447) < 8192 * t + 4447 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4447) (24576 * t + 13342) (by omega),
    s_val (24576 * t + 13342) (12288 * t + 6671) (by omega),
    s_val (12288 * t + 6671) (36864 * t + 20014) (by omega),
    s_val (36864 * t + 20014) (18432 * t + 10007) (by omega),
    s_val (18432 * t + 10007) (55296 * t + 30022) (by omega),
    s_val (55296 * t + 30022) (27648 * t + 15011) (by omega),
    s_val (27648 * t + 15011) (82944 * t + 45034) (by omega),
    s_val (82944 * t + 45034) (41472 * t + 22517) (by omega),
    s_val (41472 * t + 22517) (124416 * t + 67552) (by omega),
    s_val (124416 * t + 67552) (62208 * t + 33776) (by omega),
    s_val (62208 * t + 33776) (31104 * t + 16888) (by omega),
    s_val (31104 * t + 16888) (15552 * t + 8444) (by omega),
    s_val (15552 * t + 8444) (7776 * t + 4222) (by omega)]
  omega

lemma desc_4479 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4479) < 8192 * t + 4479 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4479) (24576 * t + 13438) (by omega),
    s_val (24576 * t + 13438) (12288 * t + 6719) (by omega),
    s_val (12288 * t + 6719) (36864 * t + 20158) (by omega),
    s_val (36864 * t + 20158) (18432 * t + 10079) (by omega),
    s_val (18432 * t + 10079) (55296 * t + 30238) (by omega),
    s_val (55296 * t + 30238) (27648 * t + 15119) (by omega),
    s_val (27648 * t + 15119) (82944 * t + 45358) (by omega),
    s_val (82944 * t + 45358) (41472 * t + 22679) (by omega),
    s_val (41472 * t + 22679) (124416 * t + 68038) (by omega),
    s_val (124416 * t + 68038) (62208 * t + 34019) (by omega),
    s_val (62208 * t + 34019) (186624 * t + 102058) (by omega),
    s_val (186624 * t + 102058) (93312 * t + 51029) (by omega),
    s_val (93312 * t + 51029) (279936 * t + 153088) (by omega),
    s_val (279936 * t + 153088) (139968 * t + 76544) (by omega),
    s_val (139968 * t + 76544) (69984 * t + 38272) (by omega),
    s_val (69984 * t + 38272) (34992 * t + 19136) (by omega),
    s_val (34992 * t + 19136) (17496 * t + 9568) (by omega),
    s_val (17496 * t + 9568) (8748 * t + 4784) (by omega),
    s_val (8748 * t + 4784) (4374 * t + 2392) (by omega)]
  omega

lemma desc_4671 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4671) < 8192 * t + 4671 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4671) (24576 * t + 14014) (by omega),
    s_val (24576 * t + 14014) (12288 * t + 7007) (by omega),
    s_val (12288 * t + 7007) (36864 * t + 21022) (by omega),
    s_val (36864 * t + 21022) (18432 * t + 10511) (by omega),
    s_val (18432 * t + 10511) (55296 * t + 31534) (by omega),
    s_val (55296 * t + 31534) (27648 * t + 15767) (by omega),
    s_val (27648 * t + 15767) (82944 * t + 47302) (by omega),
    s_val (82944 * t + 47302) (41472 * t + 23651) (by omega),
    s_val (41472 * t + 23651) (124416 * t + 70954) (by omega),
    s_val (124416 * t + 70954) (62208 * t + 35477) (by omega),
    s_val (62208 * t + 35477) (186624 * t + 106432) (by omega),
    s_val (186624 * t + 106432) (93312 * t + 53216) (by omega),
    s_val (93312 * t + 53216) (46656 * t + 26608) (by omega),
    s_val (46656 * t + 26608) (23328 * t + 13304) (by omega),
    s_val (23328 * t + 13304) (11664 * t + 6652) (by omega),
    s_val (11664 * t + 6652) (5832 * t + 3326) (by omega)]
  omega

lemma desc_4703 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4703) < 8192 * t + 4703 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4703) (24576 * t + 14110) (by omega),
    s_val (24576 * t + 14110) (12288 * t + 7055) (by omega),
    s_val (12288 * t + 7055) (36864 * t + 21166) (by omega),
    s_val (36864 * t + 21166) (18432 * t + 10583) (by omega),
    s_val (18432 * t + 10583) (55296 * t + 31750) (by omega),
    s_val (55296 * t + 31750) (27648 * t + 15875) (by omega),
    s_val (27648 * t + 15875) (82944 * t + 47626) (by omega),
    s_val (82944 * t + 47626) (41472 * t + 23813) (by omega),
    s_val (41472 * t + 23813) (124416 * t + 71440) (by omega),
    s_val (124416 * t + 71440) (62208 * t + 35720) (by omega),
    s_val (62208 * t + 35720) (31104 * t + 17860) (by omega),
    s_val (31104 * t + 17860) (15552 * t + 8930) (by omega),
    s_val (15552 * t + 8930) (7776 * t + 4465) (by omega)]
  omega

lemma desc_4831 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4831) < 8192 * t + 4831 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4831) (24576 * t + 14494) (by omega),
    s_val (24576 * t + 14494) (12288 * t + 7247) (by omega),
    s_val (12288 * t + 7247) (36864 * t + 21742) (by omega),
    s_val (36864 * t + 21742) (18432 * t + 10871) (by omega),
    s_val (18432 * t + 10871) (55296 * t + 32614) (by omega),
    s_val (55296 * t + 32614) (27648 * t + 16307) (by omega),
    s_val (27648 * t + 16307) (82944 * t + 48922) (by omega),
    s_val (82944 * t + 48922) (41472 * t + 24461) (by omega),
    s_val (41472 * t + 24461) (124416 * t + 73384) (by omega),
    s_val (124416 * t + 73384) (62208 * t + 36692) (by omega),
    s_val (62208 * t + 36692) (31104 * t + 18346) (by omega),
    s_val (31104 * t + 18346) (15552 * t + 9173) (by omega),
    s_val (15552 * t + 9173) (46656 * t + 27520) (by omega),
    s_val (46656 * t + 27520) (23328 * t + 13760) (by omega),
    s_val (23328 * t + 13760) (11664 * t + 6880) (by omega),
    s_val (11664 * t + 6880) (5832 * t + 3440) (by omega)]
  omega

lemma desc_4927 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4927) < 8192 * t + 4927 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4927) (24576 * t + 14782) (by omega),
    s_val (24576 * t + 14782) (12288 * t + 7391) (by omega),
    s_val (12288 * t + 7391) (36864 * t + 22174) (by omega),
    s_val (36864 * t + 22174) (18432 * t + 11087) (by omega),
    s_val (18432 * t + 11087) (55296 * t + 33262) (by omega),
    s_val (55296 * t + 33262) (27648 * t + 16631) (by omega),
    s_val (27648 * t + 16631) (82944 * t + 49894) (by omega),
    s_val (82944 * t + 49894) (41472 * t + 24947) (by omega),
    s_val (41472 * t + 24947) (124416 * t + 74842) (by omega),
    s_val (124416 * t + 74842) (62208 * t + 37421) (by omega),
    s_val (62208 * t + 37421) (186624 * t + 112264) (by omega),
    s_val (186624 * t + 112264) (93312 * t + 56132) (by omega),
    s_val (93312 * t + 56132) (46656 * t + 28066) (by omega),
    s_val (46656 * t + 28066) (23328 * t + 14033) (by omega),
    s_val (23328 * t + 14033) (69984 * t + 42100) (by omega),
    s_val (69984 * t + 42100) (34992 * t + 21050) (by omega),
    s_val (34992 * t + 21050) (17496 * t + 10525) (by omega),
    s_val (17496 * t + 10525) (52488 * t + 31576) (by omega),
    s_val (52488 * t + 31576) (26244 * t + 15788) (by omega),
    s_val (26244 * t + 15788) (13122 * t + 7894) (by omega),
    s_val (13122 * t + 7894) (6561 * t + 3947) (by omega)]
  omega

lemma desc_4959 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 4959) < 8192 * t + 4959 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 4959) (24576 * t + 14878) (by omega),
    s_val (24576 * t + 14878) (12288 * t + 7439) (by omega),
    s_val (12288 * t + 7439) (36864 * t + 22318) (by omega),
    s_val (36864 * t + 22318) (18432 * t + 11159) (by omega),
    s_val (18432 * t + 11159) (55296 * t + 33478) (by omega),
    s_val (55296 * t + 33478) (27648 * t + 16739) (by omega),
    s_val (27648 * t + 16739) (82944 * t + 50218) (by omega),
    s_val (82944 * t + 50218) (41472 * t + 25109) (by omega),
    s_val (41472 * t + 25109) (124416 * t + 75328) (by omega),
    s_val (124416 * t + 75328) (62208 * t + 37664) (by omega),
    s_val (62208 * t + 37664) (31104 * t + 18832) (by omega),
    s_val (31104 * t + 18832) (15552 * t + 9416) (by omega),
    s_val (15552 * t + 9416) (7776 * t + 4708) (by omega)]
  omega

lemma desc_5023 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5023) < 8192 * t + 5023 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5023) (24576 * t + 15070) (by omega),
    s_val (24576 * t + 15070) (12288 * t + 7535) (by omega),
    s_val (12288 * t + 7535) (36864 * t + 22606) (by omega),
    s_val (36864 * t + 22606) (18432 * t + 11303) (by omega),
    s_val (18432 * t + 11303) (55296 * t + 33910) (by omega),
    s_val (55296 * t + 33910) (27648 * t + 16955) (by omega),
    s_val (27648 * t + 16955) (82944 * t + 50866) (by omega),
    s_val (82944 * t + 50866) (41472 * t + 25433) (by omega),
    s_val (41472 * t + 25433) (124416 * t + 76300) (by omega),
    s_val (124416 * t + 76300) (62208 * t + 38150) (by omega),
    s_val (62208 * t + 38150) (31104 * t + 19075) (by omega),
    s_val (31104 * t + 19075) (93312 * t + 57226) (by omega),
    s_val (93312 * t + 57226) (46656 * t + 28613) (by omega),
    s_val (46656 * t + 28613) (139968 * t + 85840) (by omega),
    s_val (139968 * t + 85840) (69984 * t + 42920) (by omega),
    s_val (69984 * t + 42920) (34992 * t + 21460) (by omega),
    s_val (34992 * t + 21460) (17496 * t + 10730) (by omega),
    s_val (17496 * t + 10730) (8748 * t + 5365) (by omega),
    s_val (8748 * t + 5365) (26244 * t + 16096) (by omega),
    s_val (26244 * t + 16096) (13122 * t + 8048) (by omega),
    s_val (13122 * t + 8048) (6561 * t + 4024) (by omega)]
  omega

lemma desc_5183 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5183) < 8192 * t + 5183 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5183) (24576 * t + 15550) (by omega),
    s_val (24576 * t + 15550) (12288 * t + 7775) (by omega),
    s_val (12288 * t + 7775) (36864 * t + 23326) (by omega),
    s_val (36864 * t + 23326) (18432 * t + 11663) (by omega),
    s_val (18432 * t + 11663) (55296 * t + 34990) (by omega),
    s_val (55296 * t + 34990) (27648 * t + 17495) (by omega),
    s_val (27648 * t + 17495) (82944 * t + 52486) (by omega),
    s_val (82944 * t + 52486) (41472 * t + 26243) (by omega),
    s_val (41472 * t + 26243) (124416 * t + 78730) (by omega),
    s_val (124416 * t + 78730) (62208 * t + 39365) (by omega),
    s_val (62208 * t + 39365) (186624 * t + 118096) (by omega),
    s_val (186624 * t + 118096) (93312 * t + 59048) (by omega),
    s_val (93312 * t + 59048) (46656 * t + 29524) (by omega),
    s_val (46656 * t + 29524) (23328 * t + 14762) (by omega),
    s_val (23328 * t + 14762) (11664 * t + 7381) (by omega),
    s_val (11664 * t + 7381) (34992 * t + 22144) (by omega),
    s_val (34992 * t + 22144) (17496 * t + 11072) (by omega),
    s_val (17496 * t + 11072) (8748 * t + 5536) (by omega),
    s_val (8748 * t + 5536) (4374 * t + 2768) (by omega)]
  omega

lemma desc_5215 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5215) < 8192 * t + 5215 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5215) (24576 * t + 15646) (by omega),
    s_val (24576 * t + 15646) (12288 * t + 7823) (by omega),
    s_val (12288 * t + 7823) (36864 * t + 23470) (by omega),
    s_val (36864 * t + 23470) (18432 * t + 11735) (by omega),
    s_val (18432 * t + 11735) (55296 * t + 35206) (by omega),
    s_val (55296 * t + 35206) (27648 * t + 17603) (by omega),
    s_val (27648 * t + 17603) (82944 * t + 52810) (by omega),
    s_val (82944 * t + 52810) (41472 * t + 26405) (by omega),
    s_val (41472 * t + 26405) (124416 * t + 79216) (by omega),
    s_val (124416 * t + 79216) (62208 * t + 39608) (by omega),
    s_val (62208 * t + 39608) (31104 * t + 19804) (by omega),
    s_val (31104 * t + 19804) (15552 * t + 9902) (by omega),
    s_val (15552 * t + 9902) (7776 * t + 4951) (by omega)]
  omega

lemma desc_5407 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5407) < 8192 * t + 5407 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5407) (24576 * t + 16222) (by omega),
    s_val (24576 * t + 16222) (12288 * t + 8111) (by omega),
    s_val (12288 * t + 8111) (36864 * t + 24334) (by omega),
    s_val (36864 * t + 24334) (18432 * t + 12167) (by omega),
    s_val (18432 * t + 12167) (55296 * t + 36502) (by omega),
    s_val (55296 * t + 36502) (27648 * t + 18251) (by omega),
    s_val (27648 * t + 18251) (82944 * t + 54754) (by omega),
    s_val (82944 * t + 54754) (41472 * t + 27377) (by omega),
    s_val (41472 * t + 27377) (124416 * t + 82132) (by omega),
    s_val (124416 * t + 82132) (62208 * t + 41066) (by omega),
    s_val (62208 * t + 41066) (31104 * t + 20533) (by omega),
    s_val (31104 * t + 20533) (93312 * t + 61600) (by omega),
    s_val (93312 * t + 61600) (46656 * t + 30800) (by omega),
    s_val (46656 * t + 30800) (23328 * t + 15400) (by omega),
    s_val (23328 * t + 15400) (11664 * t + 7700) (by omega),
    s_val (11664 * t + 7700) (5832 * t + 3850) (by omega)]
  omega

lemma desc_5439 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5439) < 8192 * t + 5439 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5439) (24576 * t + 16318) (by omega),
    s_val (24576 * t + 16318) (12288 * t + 8159) (by omega),
    s_val (12288 * t + 8159) (36864 * t + 24478) (by omega),
    s_val (36864 * t + 24478) (18432 * t + 12239) (by omega),
    s_val (18432 * t + 12239) (55296 * t + 36718) (by omega),
    s_val (55296 * t + 36718) (27648 * t + 18359) (by omega),
    s_val (27648 * t + 18359) (82944 * t + 55078) (by omega),
    s_val (82944 * t + 55078) (41472 * t + 27539) (by omega),
    s_val (41472 * t + 27539) (124416 * t + 82618) (by omega),
    s_val (124416 * t + 82618) (62208 * t + 41309) (by omega),
    s_val (62208 * t + 41309) (186624 * t + 123928) (by omega),
    s_val (186624 * t + 123928) (93312 * t + 61964) (by omega),
    s_val (93312 * t + 61964) (46656 * t + 30982) (by omega),
    s_val (46656 * t + 30982) (23328 * t + 15491) (by omega),
    s_val (23328 * t + 15491) (69984 * t + 46474) (by omega),
    s_val (69984 * t + 46474) (34992 * t + 23237) (by omega),
    s_val (34992 * t + 23237) (104976 * t + 69712) (by omega),
    s_val (104976 * t + 69712) (52488 * t + 34856) (by omega),
    s_val (52488 * t + 34856) (26244 * t + 17428) (by omega),
    s_val (26244 * t + 17428) (13122 * t + 8714) (by omega),
    s_val (13122 * t + 8714) (6561 * t + 4357) (by omega)]
  omega

lemma desc_5471 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5471) < 8192 * t + 5471 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5471) (24576 * t + 16414) (by omega),
    s_val (24576 * t + 16414) (12288 * t + 8207) (by omega),
    s_val (12288 * t + 8207) (36864 * t + 24622) (by omega),
    s_val (36864 * t + 24622) (18432 * t + 12311) (by omega),
    s_val (18432 * t + 12311) (55296 * t + 36934) (by omega),
    s_val (55296 * t + 36934) (27648 * t + 18467) (by omega),
    s_val (27648 * t + 18467) (82944 * t + 55402) (by omega),
    s_val (82944 * t + 55402) (41472 * t + 27701) (by omega),
    s_val (41472 * t + 27701) (124416 * t + 83104) (by omega),
    s_val (124416 * t + 83104) (62208 * t + 41552) (by omega),
    s_val (62208 * t + 41552) (31104 * t + 20776) (by omega),
    s_val (31104 * t + 20776) (15552 * t + 10388) (by omega),
    s_val (15552 * t + 10388) (7776 * t + 5194) (by omega)]
  omega

lemma desc_5695 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5695) < 8192 * t + 5695 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5695) (24576 * t + 17086) (by omega),
    s_val (24576 * t + 17086) (12288 * t + 8543) (by omega),
    s_val (12288 * t + 8543) (36864 * t + 25630) (by omega),
    s_val (36864 * t + 25630) (18432 * t + 12815) (by omega),
    s_val (18432 * t + 12815) (55296 * t + 38446) (by omega),
    s_val (55296 * t + 38446) (27648 * t + 19223) (by omega),
    s_val (27648 * t + 19223) (82944 * t + 57670) (by omega),
    s_val (82944 * t + 57670) (41472 * t + 28835) (by omega),
    s_val (41472 * t + 28835) (124416 * t + 86506) (by omega),
    s_val (124416 * t + 86506) (62208 * t + 43253) (by omega),
    s_val (62208 * t + 43253) (186624 * t + 129760) (by omega),
    s_val (186624 * t + 129760) (93312 * t + 64880) (by omega),
    s_val (93312 * t + 64880) (46656 * t + 32440) (by omega),
    s_val (46656 * t + 32440) (23328 * t + 16220) (by omega),
    s_val (23328 * t + 16220) (11664 * t + 8110) (by omega),
    s_val (11664 * t + 8110) (5832 * t + 4055) (by omega)]
  omega

lemma desc_5727 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5727) < 8192 * t + 5727 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5727) (24576 * t + 17182) (by omega),
    s_val (24576 * t + 17182) (12288 * t + 8591) (by omega),
    s_val (12288 * t + 8591) (36864 * t + 25774) (by omega),
    s_val (36864 * t + 25774) (18432 * t + 12887) (by omega),
    s_val (18432 * t + 12887) (55296 * t + 38662) (by omega),
    s_val (55296 * t + 38662) (27648 * t + 19331) (by omega),
    s_val (27648 * t + 19331) (82944 * t + 57994) (by omega),
    s_val (82944 * t + 57994) (41472 * t + 28997) (by omega),
    s_val (41472 * t + 28997) (124416 * t + 86992) (by omega),
    s_val (124416 * t + 86992) (62208 * t + 43496) (by omega),
    s_val (62208 * t + 43496) (31104 * t + 21748) (by omega),
    s_val (31104 * t + 21748) (15552 * t + 10874) (by omega),
    s_val (15552 * t + 10874) (7776 * t + 5437) (by omega)]
  omega

lemma desc_5855 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5855) < 8192 * t + 5855 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5855) (24576 * t + 17566) (by omega),
    s_val (24576 * t + 17566) (12288 * t + 8783) (by omega),
    s_val (12288 * t + 8783) (36864 * t + 26350) (by omega),
    s_val (36864 * t + 26350) (18432 * t + 13175) (by omega),
    s_val (18432 * t + 13175) (55296 * t + 39526) (by omega),
    s_val (55296 * t + 39526) (27648 * t + 19763) (by omega),
    s_val (27648 * t + 19763) (82944 * t + 59290) (by omega),
    s_val (82944 * t + 59290) (41472 * t + 29645) (by omega),
    s_val (41472 * t + 29645) (124416 * t + 88936) (by omega),
    s_val (124416 * t + 88936) (62208 * t + 44468) (by omega),
    s_val (62208 * t + 44468) (31104 * t + 22234) (by omega),
    s_val (31104 * t + 22234) (15552 * t + 11117) (by omega),
    s_val (15552 * t + 11117) (46656 * t + 33352) (by omega),
    s_val (46656 * t + 33352) (23328 * t + 16676) (by omega),
    s_val (23328 * t + 16676) (11664 * t + 8338) (by omega),
    s_val (11664 * t + 8338) (5832 * t + 4169) (by omega)]
  omega

lemma desc_5919 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5919) < 8192 * t + 5919 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5919) (24576 * t + 17758) (by omega),
    s_val (24576 * t + 17758) (12288 * t + 8879) (by omega),
    s_val (12288 * t + 8879) (36864 * t + 26638) (by omega),
    s_val (36864 * t + 26638) (18432 * t + 13319) (by omega),
    s_val (18432 * t + 13319) (55296 * t + 39958) (by omega),
    s_val (55296 * t + 39958) (27648 * t + 19979) (by omega),
    s_val (27648 * t + 19979) (82944 * t + 59938) (by omega),
    s_val (82944 * t + 59938) (41472 * t + 29969) (by omega),
    s_val (41472 * t + 29969) (124416 * t + 89908) (by omega),
    s_val (124416 * t + 89908) (62208 * t + 44954) (by omega),
    s_val (62208 * t + 44954) (31104 * t + 22477) (by omega),
    s_val (31104 * t + 22477) (93312 * t + 67432) (by omega),
    s_val (93312 * t + 67432) (46656 * t + 33716) (by omega),
    s_val (46656 * t + 33716) (23328 * t + 16858) (by omega),
    s_val (23328 * t + 16858) (11664 * t + 8429) (by omega),
    s_val (11664 * t + 8429) (34992 * t + 25288) (by omega),
    s_val (34992 * t + 25288) (17496 * t + 12644) (by omega),
    s_val (17496 * t + 12644) (8748 * t + 6322) (by omega),
    s_val (8748 * t + 6322) (4374 * t + 3161) (by omega)]
  omega

lemma desc_5951 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5951) < 8192 * t + 5951 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5951) (24576 * t + 17854) (by omega),
    s_val (24576 * t + 17854) (12288 * t + 8927) (by omega),
    s_val (12288 * t + 8927) (36864 * t + 26782) (by omega),
    s_val (36864 * t + 26782) (18432 * t + 13391) (by omega),
    s_val (18432 * t + 13391) (55296 * t + 40174) (by omega),
    s_val (55296 * t + 40174) (27648 * t + 20087) (by omega),
    s_val (27648 * t + 20087) (82944 * t + 60262) (by omega),
    s_val (82944 * t + 60262) (41472 * t + 30131) (by omega),
    s_val (41472 * t + 30131) (124416 * t + 90394) (by omega),
    s_val (124416 * t + 90394) (62208 * t + 45197) (by omega),
    s_val (62208 * t + 45197) (186624 * t + 135592) (by omega),
    s_val (186624 * t + 135592) (93312 * t + 67796) (by omega),
    s_val (93312 * t + 67796) (46656 * t + 33898) (by omega),
    s_val (46656 * t + 33898) (23328 * t + 16949) (by omega),
    s_val (23328 * t + 16949) (69984 * t + 50848) (by omega),
    s_val (69984 * t + 50848) (34992 * t + 25424) (by omega),
    s_val (34992 * t + 25424) (17496 * t + 12712) (by omega),
    s_val (17496 * t + 12712) (8748 * t + 6356) (by omega),
    s_val (8748 * t + 6356) (4374 * t + 3178) (by omega)]
  omega

lemma desc_5983 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 5983) < 8192 * t + 5983 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 5983) (24576 * t + 17950) (by omega),
    s_val (24576 * t + 17950) (12288 * t + 8975) (by omega),
    s_val (12288 * t + 8975) (36864 * t + 26926) (by omega),
    s_val (36864 * t + 26926) (18432 * t + 13463) (by omega),
    s_val (18432 * t + 13463) (55296 * t + 40390) (by omega),
    s_val (55296 * t + 40390) (27648 * t + 20195) (by omega),
    s_val (27648 * t + 20195) (82944 * t + 60586) (by omega),
    s_val (82944 * t + 60586) (41472 * t + 30293) (by omega),
    s_val (41472 * t + 30293) (124416 * t + 90880) (by omega),
    s_val (124416 * t + 90880) (62208 * t + 45440) (by omega),
    s_val (62208 * t + 45440) (31104 * t + 22720) (by omega),
    s_val (31104 * t + 22720) (15552 * t + 11360) (by omega),
    s_val (15552 * t + 11360) (7776 * t + 5680) (by omega)]
  omega

lemma desc_6047 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6047) < 8192 * t + 6047 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6047) (24576 * t + 18142) (by omega),
    s_val (24576 * t + 18142) (12288 * t + 9071) (by omega),
    s_val (12288 * t + 9071) (36864 * t + 27214) (by omega),
    s_val (36864 * t + 27214) (18432 * t + 13607) (by omega),
    s_val (18432 * t + 13607) (55296 * t + 40822) (by omega),
    s_val (55296 * t + 40822) (27648 * t + 20411) (by omega),
    s_val (27648 * t + 20411) (82944 * t + 61234) (by omega),
    s_val (82944 * t + 61234) (41472 * t + 30617) (by omega),
    s_val (41472 * t + 30617) (124416 * t + 91852) (by omega),
    s_val (124416 * t + 91852) (62208 * t + 45926) (by omega),
    s_val (62208 * t + 45926) (31104 * t + 22963) (by omega),
    s_val (31104 * t + 22963) (93312 * t + 68890) (by omega),
    s_val (93312 * t + 68890) (46656 * t + 34445) (by omega),
    s_val (46656 * t + 34445) (139968 * t + 103336) (by omega),
    s_val (139968 * t + 103336) (69984 * t + 51668) (by omega),
    s_val (69984 * t + 51668) (34992 * t + 25834) (by omega),
    s_val (34992 * t + 25834) (17496 * t + 12917) (by omega),
    s_val (17496 * t + 12917) (52488 * t + 38752) (by omega),
    s_val (52488 * t + 38752) (26244 * t + 19376) (by omega),
    s_val (26244 * t + 19376) (13122 * t + 9688) (by omega),
    s_val (13122 * t + 9688) (6561 * t + 4844) (by omega)]
  omega

lemma desc_6239 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6239) < 8192 * t + 6239 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6239) (24576 * t + 18718) (by omega),
    s_val (24576 * t + 18718) (12288 * t + 9359) (by omega),
    s_val (12288 * t + 9359) (36864 * t + 28078) (by omega),
    s_val (36864 * t + 28078) (18432 * t + 14039) (by omega),
    s_val (18432 * t + 14039) (55296 * t + 42118) (by omega),
    s_val (55296 * t + 42118) (27648 * t + 21059) (by omega),
    s_val (27648 * t + 21059) (82944 * t + 63178) (by omega),
    s_val (82944 * t + 63178) (41472 * t + 31589) (by omega),
    s_val (41472 * t + 31589) (124416 * t + 94768) (by omega),
    s_val (124416 * t + 94768) (62208 * t + 47384) (by omega),
    s_val (62208 * t + 47384) (31104 * t + 23692) (by omega),
    s_val (31104 * t + 23692) (15552 * t + 11846) (by omega),
    s_val (15552 * t + 11846) (7776 * t + 5923) (by omega)]
  omega

lemma desc_6335 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6335) < 8192 * t + 6335 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6335) (24576 * t + 19006) (by omega),
    s_val (24576 * t + 19006) (12288 * t + 9503) (by omega),
    s_val (12288 * t + 9503) (36864 * t + 28510) (by omega),
    s_val (36864 * t + 28510) (18432 * t + 14255) (by omega),
    s_val (18432 * t + 14255) (55296 * t + 42766) (by omega),
    s_val (55296 * t + 42766) (27648 * t + 21383) (by omega),
    s_val (27648 * t + 21383) (82944 * t + 64150) (by omega),
    s_val (82944 * t + 64150) (41472 * t + 32075) (by omega),
    s_val (41472 * t + 32075) (124416 * t + 96226) (by omega),
    s_val (124416 * t + 96226) (62208 * t + 48113) (by omega),
    s_val (62208 * t + 48113) (186624 * t + 144340) (by omega),
    s_val (186624 * t + 144340) (93312 * t + 72170) (by omega),
    s_val (93312 * t + 72170) (46656 * t + 36085) (by omega),
    s_val (46656 * t + 36085) (139968 * t + 108256) (by omega),
    s_val (139968 * t + 108256) (69984 * t + 54128) (by omega),
    s_val (69984 * t + 54128) (34992 * t + 27064) (by omega),
    s_val (34992 * t + 27064) (17496 * t + 13532) (by omega),
    s_val (17496 * t + 13532) (8748 * t + 6766) (by omega),
    s_val (8748 * t + 6766) (4374 * t + 3383) (by omega)]
  omega

lemma desc_6431 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6431) < 8192 * t + 6431 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6431) (24576 * t + 19294) (by omega),
    s_val (24576 * t + 19294) (12288 * t + 9647) (by omega),
    s_val (12288 * t + 9647) (36864 * t + 28942) (by omega),
    s_val (36864 * t + 28942) (18432 * t + 14471) (by omega),
    s_val (18432 * t + 14471) (55296 * t + 43414) (by omega),
    s_val (55296 * t + 43414) (27648 * t + 21707) (by omega),
    s_val (27648 * t + 21707) (82944 * t + 65122) (by omega),
    s_val (82944 * t + 65122) (41472 * t + 32561) (by omega),
    s_val (41472 * t + 32561) (124416 * t + 97684) (by omega),
    s_val (124416 * t + 97684) (62208 * t + 48842) (by omega),
    s_val (62208 * t + 48842) (31104 * t + 24421) (by omega),
    s_val (31104 * t + 24421) (93312 * t + 73264) (by omega),
    s_val (93312 * t + 73264) (46656 * t + 36632) (by omega),
    s_val (46656 * t + 36632) (23328 * t + 18316) (by omega),
    s_val (23328 * t + 18316) (11664 * t + 9158) (by omega),
    s_val (11664 * t + 9158) (5832 * t + 4579) (by omega)]
  omega

lemma desc_6495 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6495) < 8192 * t + 6495 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6495) (24576 * t + 19486) (by omega),
    s_val (24576 * t + 19486) (12288 * t + 9743) (by omega),
    s_val (12288 * t + 9743) (36864 * t + 29230) (by omega),
    s_val (36864 * t + 29230) (18432 * t + 14615) (by omega),
    s_val (18432 * t + 14615) (55296 * t + 43846) (by omega),
    s_val (55296 * t + 43846) (27648 * t + 21923) (by omega),
    s_val (27648 * t + 21923) (82944 * t + 65770) (by omega),
    s_val (82944 * t + 65770) (41472 * t + 32885) (by omega),
    s_val (41472 * t + 32885) (124416 * t + 98656) (by omega),
    s_val (124416 * t + 98656) (62208 * t + 49328) (by omega),
    s_val (62208 * t + 49328) (31104 * t + 24664) (by omega),
    s_val (31104 * t + 24664) (15552 * t + 12332) (by omega),
    s_val (15552 * t + 12332) (7776 * t + 6166) (by omega)]
  omega

lemma desc_6559 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6559) < 8192 * t + 6559 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6559) (24576 * t + 19678) (by omega),
    s_val (24576 * t + 19678) (12288 * t + 9839) (by omega),
    s_val (12288 * t + 9839) (36864 * t + 29518) (by omega),
    s_val (36864 * t + 29518) (18432 * t + 14759) (by omega),
    s_val (18432 * t + 14759) (55296 * t + 44278) (by omega),
    s_val (55296 * t + 44278) (27648 * t + 22139) (by omega),
    s_val (27648 * t + 22139) (82944 * t + 66418) (by omega),
    s_val (82944 * t + 66418) (41472 * t + 33209) (by omega),
    s_val (41472 * t + 33209) (124416 * t + 99628) (by omega),
    s_val (124416 * t + 99628) (62208 * t + 49814) (by omega),
    s_val (62208 * t + 49814) (31104 * t + 24907) (by omega),
    s_val (31104 * t + 24907) (93312 * t + 74722) (by omega),
    s_val (93312 * t + 74722) (46656 * t + 37361) (by omega),
    s_val (46656 * t + 37361) (139968 * t + 112084) (by omega),
    s_val (139968 * t + 112084) (69984 * t + 56042) (by omega),
    s_val (69984 * t + 56042) (34992 * t + 28021) (by omega),
    s_val (34992 * t + 28021) (104976 * t + 84064) (by omega),
    s_val (104976 * t + 84064) (52488 * t + 42032) (by omega),
    s_val (52488 * t + 42032) (26244 * t + 21016) (by omega),
    s_val (26244 * t + 21016) (13122 * t + 10508) (by omega),
    s_val (13122 * t + 10508) (6561 * t + 5254) (by omega)]
  omega

lemma desc_6687 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6687) < 8192 * t + 6687 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6687) (24576 * t + 20062) (by omega),
    s_val (24576 * t + 20062) (12288 * t + 10031) (by omega),
    s_val (12288 * t + 10031) (36864 * t + 30094) (by omega),
    s_val (36864 * t + 30094) (18432 * t + 15047) (by omega),
    s_val (18432 * t + 15047) (55296 * t + 45142) (by omega),
    s_val (55296 * t + 45142) (27648 * t + 22571) (by omega),
    s_val (27648 * t + 22571) (82944 * t + 67714) (by omega),
    s_val (82944 * t + 67714) (41472 * t + 33857) (by omega),
    s_val (41472 * t + 33857) (124416 * t + 101572) (by omega),
    s_val (124416 * t + 101572) (62208 * t + 50786) (by omega),
    s_val (62208 * t + 50786) (31104 * t + 25393) (by omega),
    s_val (31104 * t + 25393) (93312 * t + 76180) (by omega),
    s_val (93312 * t + 76180) (46656 * t + 38090) (by omega),
    s_val (46656 * t + 38090) (23328 * t + 19045) (by omega),
    s_val (23328 * t + 19045) (69984 * t + 57136) (by omega),
    s_val (69984 * t + 57136) (34992 * t + 28568) (by omega),
    s_val (34992 * t + 28568) (17496 * t + 14284) (by omega),
    s_val (17496 * t + 14284) (8748 * t + 7142) (by omega),
    s_val (8748 * t + 7142) (4374 * t + 3571) (by omega)]
  omega

lemma desc_6719 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6719) < 8192 * t + 6719 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6719) (24576 * t + 20158) (by omega),
    s_val (24576 * t + 20158) (12288 * t + 10079) (by omega),
    s_val (12288 * t + 10079) (36864 * t + 30238) (by omega),
    s_val (36864 * t + 30238) (18432 * t + 15119) (by omega),
    s_val (18432 * t + 15119) (55296 * t + 45358) (by omega),
    s_val (55296 * t + 45358) (27648 * t + 22679) (by omega),
    s_val (27648 * t + 22679) (82944 * t + 68038) (by omega),
    s_val (82944 * t + 68038) (41472 * t + 34019) (by omega),
    s_val (41472 * t + 34019) (124416 * t + 102058) (by omega),
    s_val (124416 * t + 102058) (62208 * t + 51029) (by omega),
    s_val (62208 * t + 51029) (186624 * t + 153088) (by omega),
    s_val (186624 * t + 153088) (93312 * t + 76544) (by omega),
    s_val (93312 * t + 76544) (46656 * t + 38272) (by omega),
    s_val (46656 * t + 38272) (23328 * t + 19136) (by omega),
    s_val (23328 * t + 19136) (11664 * t + 9568) (by omega),
    s_val (11664 * t + 9568) (5832 * t + 4784) (by omega)]
  omega

lemma desc_6751 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6751) < 8192 * t + 6751 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6751) (24576 * t + 20254) (by omega),
    s_val (24576 * t + 20254) (12288 * t + 10127) (by omega),
    s_val (12288 * t + 10127) (36864 * t + 30382) (by omega),
    s_val (36864 * t + 30382) (18432 * t + 15191) (by omega),
    s_val (18432 * t + 15191) (55296 * t + 45574) (by omega),
    s_val (55296 * t + 45574) (27648 * t + 22787) (by omega),
    s_val (27648 * t + 22787) (82944 * t + 68362) (by omega),
    s_val (82944 * t + 68362) (41472 * t + 34181) (by omega),
    s_val (41472 * t + 34181) (124416 * t + 102544) (by omega),
    s_val (124416 * t + 102544) (62208 * t + 51272) (by omega),
    s_val (62208 * t + 51272) (31104 * t + 25636) (by omega),
    s_val (31104 * t + 25636) (15552 * t + 12818) (by omega),
    s_val (15552 * t + 12818) (7776 * t + 6409) (by omega)]
  omega

lemma desc_6815 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6815) < 8192 * t + 6815 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6815) (24576 * t + 20446) (by omega),
    s_val (24576 * t + 20446) (12288 * t + 10223) (by omega),
    s_val (12288 * t + 10223) (36864 * t + 30670) (by omega),
    s_val (36864 * t + 30670) (18432 * t + 15335) (by omega),
    s_val (18432 * t + 15335) (55296 * t + 46006) (by omega),
    s_val (55296 * t + 46006) (27648 * t + 23003) (by omega),
    s_val (27648 * t + 23003) (82944 * t + 69010) (by omega),
    s_val (82944 * t + 69010) (41472 * t + 34505) (by omega),
    s_val (41472 * t + 34505) (124416 * t + 103516) (by omega),
    s_val (124416 * t + 103516) (62208 * t + 51758) (by omega),
    s_val (62208 * t + 51758) (31104 * t + 25879) (by omega),
    s_val (31104 * t + 25879) (93312 * t + 77638) (by omega),
    s_val (93312 * t + 77638) (46656 * t + 38819) (by omega),
    s_val (46656 * t + 38819) (139968 * t + 116458) (by omega),
    s_val (139968 * t + 116458) (69984 * t + 58229) (by omega),
    s_val (69984 * t + 58229) (209952 * t + 174688) (by omega),
    s_val (209952 * t + 174688) (104976 * t + 87344) (by omega),
    s_val (104976 * t + 87344) (52488 * t + 43672) (by omega),
    s_val (52488 * t + 43672) (26244 * t + 21836) (by omega),
    s_val (26244 * t + 21836) (13122 * t + 10918) (by omega),
    s_val (13122 * t + 10918) (6561 * t + 5459) (by omega)]
  omega

lemma desc_6879 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 6879) < 8192 * t + 6879 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 6879) (24576 * t + 20638) (by omega),
    s_val (24576 * t + 20638) (12288 * t + 10319) (by omega),
    s_val (12288 * t + 10319) (36864 * t + 30958) (by omega),
    s_val (36864 * t + 30958) (18432 * t + 15479) (by omega),
    s_val (18432 * t + 15479) (55296 * t + 46438) (by omega),
    s_val (55296 * t + 46438) (27648 * t + 23219) (by omega),
    s_val (27648 * t + 23219) (82944 * t + 69658) (by omega),
    s_val (82944 * t + 69658) (41472 * t + 34829) (by omega),
    s_val (41472 * t + 34829) (124416 * t + 104488) (by omega),
    s_val (124416 * t + 104488) (62208 * t + 52244) (by omega),
    s_val (62208 * t + 52244) (31104 * t + 26122) (by omega),
    s_val (31104 * t + 26122) (15552 * t + 13061) (by omega),
    s_val (15552 * t + 13061) (46656 * t + 39184) (by omega),
    s_val (46656 * t + 39184) (23328 * t + 19592) (by omega),
    s_val (23328 * t + 19592) (11664 * t + 9796) (by omega),
    s_val (11664 * t + 9796) (5832 * t + 4898) (by omega)]
  omega

lemma desc_7007 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7007) < 8192 * t + 7007 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7007) (24576 * t + 21022) (by omega),
    s_val (24576 * t + 21022) (12288 * t + 10511) (by omega),
    s_val (12288 * t + 10511) (36864 * t + 31534) (by omega),
    s_val (36864 * t + 31534) (18432 * t + 15767) (by omega),
    s_val (18432 * t + 15767) (55296 * t + 47302) (by omega),
    s_val (55296 * t + 47302) (27648 * t + 23651) (by omega),
    s_val (27648 * t + 23651) (82944 * t + 70954) (by omega),
    s_val (82944 * t + 70954) (41472 * t + 35477) (by omega),
    s_val (41472 * t + 35477) (124416 * t + 106432) (by omega),
    s_val (124416 * t + 106432) (62208 * t + 53216) (by omega),
    s_val (62208 * t + 53216) (31104 * t + 26608) (by omega),
    s_val (31104 * t + 26608) (15552 * t + 13304) (by omega),
    s_val (15552 * t + 13304) (7776 * t + 6652) (by omega)]
  omega

lemma desc_7071 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7071) < 8192 * t + 7071 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7071) (24576 * t + 21214) (by omega),
    s_val (24576 * t + 21214) (12288 * t + 10607) (by omega),
    s_val (12288 * t + 10607) (36864 * t + 31822) (by omega),
    s_val (36864 * t + 31822) (18432 * t + 15911) (by omega),
    s_val (18432 * t + 15911) (55296 * t + 47734) (by omega),
    s_val (55296 * t + 47734) (27648 * t + 23867) (by omega),
    s_val (27648 * t + 23867) (82944 * t + 71602) (by omega),
    s_val (82944 * t + 71602) (41472 * t + 35801) (by omega),
    s_val (41472 * t + 35801) (124416 * t + 107404) (by omega),
    s_val (124416 * t + 107404) (62208 * t + 53702) (by omega),
    s_val (62208 * t + 53702) (31104 * t + 26851) (by omega),
    s_val (31104 * t + 26851) (93312 * t + 80554) (by omega),
    s_val (93312 * t + 80554) (46656 * t + 40277) (by omega),
    s_val (46656 * t + 40277) (139968 * t + 120832) (by omega),
    s_val (139968 * t + 120832) (69984 * t + 60416) (by omega),
    s_val (69984 * t + 60416) (34992 * t + 30208) (by omega),
    s_val (34992 * t + 30208) (17496 * t + 15104) (by omega),
    s_val (17496 * t + 15104) (8748 * t + 7552) (by omega),
    s_val (8748 * t + 7552) (4374 * t + 3776) (by omega)]
  omega

lemma desc_7263 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7263) < 8192 * t + 7263 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7263) (24576 * t + 21790) (by omega),
    s_val (24576 * t + 21790) (12288 * t + 10895) (by omega),
    s_val (12288 * t + 10895) (36864 * t + 32686) (by omega),
    s_val (36864 * t + 32686) (18432 * t + 16343) (by omega),
    s_val (18432 * t + 16343) (55296 * t + 49030) (by omega),
    s_val (55296 * t + 49030) (27648 * t + 24515) (by omega),
    s_val (27648 * t + 24515) (82944 * t + 73546) (by omega),
    s_val (82944 * t + 73546) (41472 * t + 36773) (by omega),
    s_val (41472 * t + 36773) (124416 * t + 110320) (by omega),
    s_val (124416 * t + 110320) (62208 * t + 55160) (by omega),
    s_val (62208 * t + 55160) (31104 * t + 27580) (by omega),
    s_val (31104 * t + 27580) (15552 * t + 13790) (by omega),
    s_val (15552 * t + 13790) (7776 * t + 6895) (by omega)]
  omega

lemma desc_7391 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7391) < 8192 * t + 7391 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7391) (24576 * t + 22174) (by omega),
    s_val (24576 * t + 22174) (12288 * t + 11087) (by omega),
    s_val (12288 * t + 11087) (36864 * t + 33262) (by omega),
    s_val (36864 * t + 33262) (18432 * t + 16631) (by omega),
    s_val (18432 * t + 16631) (55296 * t + 49894) (by omega),
    s_val (55296 * t + 49894) (27648 * t + 24947) (by omega),
    s_val (27648 * t + 24947) (82944 * t + 74842) (by omega),
    s_val (82944 * t + 74842) (41472 * t + 37421) (by omega),
    s_val (41472 * t + 37421) (124416 * t + 112264) (by omega),
    s_val (124416 * t + 112264) (62208 * t + 56132) (by omega),
    s_val (62208 * t + 56132) (31104 * t + 28066) (by omega),
    s_val (31104 * t + 28066) (15552 * t + 14033) (by omega),
    s_val (15552 * t + 14033) (46656 * t + 42100) (by omega),
    s_val (46656 * t + 42100) (23328 * t + 21050) (by omega),
    s_val (23328 * t + 21050) (11664 * t + 10525) (by omega),
    s_val (11664 * t + 10525) (34992 * t + 31576) (by omega),
    s_val (34992 * t + 31576) (17496 * t + 15788) (by omega),
    s_val (17496 * t + 15788) (8748 * t + 7894) (by omega),
    s_val (8748 * t + 7894) (4374 * t + 3947) (by omega)]
  omega

lemma desc_7455 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7455) < 8192 * t + 7455 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7455) (24576 * t + 22366) (by omega),
    s_val (24576 * t + 22366) (12288 * t + 11183) (by omega),
    s_val (12288 * t + 11183) (36864 * t + 33550) (by omega),
    s_val (36864 * t + 33550) (18432 * t + 16775) (by omega),
    s_val (18432 * t + 16775) (55296 * t + 50326) (by omega),
    s_val (55296 * t + 50326) (27648 * t + 25163) (by omega),
    s_val (27648 * t + 25163) (82944 * t + 75490) (by omega),
    s_val (82944 * t + 75490) (41472 * t + 37745) (by omega),
    s_val (41472 * t + 37745) (124416 * t + 113236) (by omega),
    s_val (124416 * t + 113236) (62208 * t + 56618) (by omega),
    s_val (62208 * t + 56618) (31104 * t + 28309) (by omega),
    s_val (31104 * t + 28309) (93312 * t + 84928) (by omega),
    s_val (93312 * t + 84928) (46656 * t + 42464) (by omega),
    s_val (46656 * t + 42464) (23328 * t + 21232) (by omega),
    s_val (23328 * t + 21232) (11664 * t + 10616) (by omega),
    s_val (11664 * t + 10616) (5832 * t + 5308) (by omega)]
  omega

lemma desc_7519 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7519) < 8192 * t + 7519 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7519) (24576 * t + 22558) (by omega),
    s_val (24576 * t + 22558) (12288 * t + 11279) (by omega),
    s_val (12288 * t + 11279) (36864 * t + 33838) (by omega),
    s_val (36864 * t + 33838) (18432 * t + 16919) (by omega),
    s_val (18432 * t + 16919) (55296 * t + 50758) (by omega),
    s_val (55296 * t + 50758) (27648 * t + 25379) (by omega),
    s_val (27648 * t + 25379) (82944 * t + 76138) (by omega),
    s_val (82944 * t + 76138) (41472 * t + 38069) (by omega),
    s_val (41472 * t + 38069) (124416 * t + 114208) (by omega),
    s_val (124416 * t + 114208) (62208 * t + 57104) (by omega),
    s_val (62208 * t + 57104) (31104 * t + 28552) (by omega),
    s_val (31104 * t + 28552) (15552 * t + 14276) (by omega),
    s_val (15552 * t + 14276) (7776 * t + 7138) (by omega)]
  omega

lemma desc_7743 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7743) < 8192 * t + 7743 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7743) (24576 * t + 23230) (by omega),
    s_val (24576 * t + 23230) (12288 * t + 11615) (by omega),
    s_val (12288 * t + 11615) (36864 * t + 34846) (by omega),
    s_val (36864 * t + 34846) (18432 * t + 17423) (by omega),
    s_val (18432 * t + 17423) (55296 * t + 52270) (by omega),
    s_val (55296 * t + 52270) (27648 * t + 26135) (by omega),
    s_val (27648 * t + 26135) (82944 * t + 78406) (by omega),
    s_val (82944 * t + 78406) (41472 * t + 39203) (by omega),
    s_val (41472 * t + 39203) (124416 * t + 117610) (by omega),
    s_val (124416 * t + 117610) (62208 * t + 58805) (by omega),
    s_val (62208 * t + 58805) (186624 * t + 176416) (by omega),
    s_val (186624 * t + 176416) (93312 * t + 88208) (by omega),
    s_val (93312 * t + 88208) (46656 * t + 44104) (by omega),
    s_val (46656 * t + 44104) (23328 * t + 22052) (by omega),
    s_val (23328 * t + 22052) (11664 * t + 11026) (by omega),
    s_val (11664 * t + 11026) (5832 * t + 5513) (by omega)]
  omega

lemma desc_7775 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7775) < 8192 * t + 7775 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7775) (24576 * t + 23326) (by omega),
    s_val (24576 * t + 23326) (12288 * t + 11663) (by omega),
    s_val (12288 * t + 11663) (36864 * t + 34990) (by omega),
    s_val (36864 * t + 34990) (18432 * t + 17495) (by omega),
    s_val (18432 * t + 17495) (55296 * t + 52486) (by omega),
    s_val (55296 * t + 52486) (27648 * t + 26243) (by omega),
    s_val (27648 * t + 26243) (82944 * t + 78730) (by omega),
    s_val (82944 * t + 78730) (41472 * t + 39365) (by omega),
    s_val (41472 * t + 39365) (124416 * t + 118096) (by omega),
    s_val (124416 * t + 118096) (62208 * t + 59048) (by omega),
    s_val (62208 * t + 59048) (31104 * t + 29524) (by omega),
    s_val (31104 * t + 29524) (15552 * t + 14762) (by omega),
    s_val (15552 * t + 14762) (7776 * t + 7381) (by omega)]
  omega

lemma desc_7903 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7903) < 8192 * t + 7903 := by
  refine ⟨16, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7903) (24576 * t + 23710) (by omega),
    s_val (24576 * t + 23710) (12288 * t + 11855) (by omega),
    s_val (12288 * t + 11855) (36864 * t + 35566) (by omega),
    s_val (36864 * t + 35566) (18432 * t + 17783) (by omega),
    s_val (18432 * t + 17783) (55296 * t + 53350) (by omega),
    s_val (55296 * t + 53350) (27648 * t + 26675) (by omega),
    s_val (27648 * t + 26675) (82944 * t + 80026) (by omega),
    s_val (82944 * t + 80026) (41472 * t + 40013) (by omega),
    s_val (41472 * t + 40013) (124416 * t + 120040) (by omega),
    s_val (124416 * t + 120040) (62208 * t + 60020) (by omega),
    s_val (62208 * t + 60020) (31104 * t + 30010) (by omega),
    s_val (31104 * t + 30010) (15552 * t + 15005) (by omega),
    s_val (15552 * t + 15005) (46656 * t + 45016) (by omega),
    s_val (46656 * t + 45016) (23328 * t + 22508) (by omega),
    s_val (23328 * t + 22508) (11664 * t + 11254) (by omega),
    s_val (11664 * t + 11254) (5832 * t + 5627) (by omega)]
  omega

lemma desc_7967 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 7967) < 8192 * t + 7967 := by
  refine ⟨21, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 7967) (24576 * t + 23902) (by omega),
    s_val (24576 * t + 23902) (12288 * t + 11951) (by omega),
    s_val (12288 * t + 11951) (36864 * t + 35854) (by omega),
    s_val (36864 * t + 35854) (18432 * t + 17927) (by omega),
    s_val (18432 * t + 17927) (55296 * t + 53782) (by omega),
    s_val (55296 * t + 53782) (27648 * t + 26891) (by omega),
    s_val (27648 * t + 26891) (82944 * t + 80674) (by omega),
    s_val (82944 * t + 80674) (41472 * t + 40337) (by omega),
    s_val (41472 * t + 40337) (124416 * t + 121012) (by omega),
    s_val (124416 * t + 121012) (62208 * t + 60506) (by omega),
    s_val (62208 * t + 60506) (31104 * t + 30253) (by omega),
    s_val (31104 * t + 30253) (93312 * t + 90760) (by omega),
    s_val (93312 * t + 90760) (46656 * t + 45380) (by omega),
    s_val (46656 * t + 45380) (23328 * t + 22690) (by omega),
    s_val (23328 * t + 22690) (11664 * t + 11345) (by omega),
    s_val (11664 * t + 11345) (34992 * t + 34036) (by omega),
    s_val (34992 * t + 34036) (17496 * t + 17018) (by omega),
    s_val (17496 * t + 17018) (8748 * t + 8509) (by omega),
    s_val (8748 * t + 8509) (26244 * t + 25528) (by omega),
    s_val (26244 * t + 25528) (13122 * t + 12764) (by omega),
    s_val (13122 * t + 12764) (6561 * t + 6382) (by omega)]
  omega

lemma desc_8031 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8031) < 8192 * t + 8031 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8031) (24576 * t + 24094) (by omega),
    s_val (24576 * t + 24094) (12288 * t + 12047) (by omega),
    s_val (12288 * t + 12047) (36864 * t + 36142) (by omega),
    s_val (36864 * t + 36142) (18432 * t + 18071) (by omega),
    s_val (18432 * t + 18071) (55296 * t + 54214) (by omega),
    s_val (55296 * t + 54214) (27648 * t + 27107) (by omega),
    s_val (27648 * t + 27107) (82944 * t + 81322) (by omega),
    s_val (82944 * t + 81322) (41472 * t + 40661) (by omega),
    s_val (41472 * t + 40661) (124416 * t + 121984) (by omega),
    s_val (124416 * t + 121984) (62208 * t + 60992) (by omega),
    s_val (62208 * t + 60992) (31104 * t + 30496) (by omega),
    s_val (31104 * t + 30496) (15552 * t + 15248) (by omega),
    s_val (15552 * t + 15248) (7776 * t + 7624) (by omega)]
  omega

lemma desc_8159 (t : ℕ) :
    ∃ k : ℕ, (collatzStep^[k]) (8192 * t + 8159) < 8192 * t + 8159 := by
  refine ⟨19, ?_⟩
  simp only [Function.iterate_succ_apply', Function.iterate_zero_apply]
  rw [s_val (8192 * t + 8159) (24576 * t + 24478) (by omega),
    s_val (24576 * t + 24478) (12288 * t + 12239) (by omega),
    s_val (12288 * t + 12239) (36864 * t + 36718) (by omega),
    s_val (36864 * t + 36718) (18432 * t + 18359) (by omega),
    s_val (18432 * t + 18359) (55296 * t + 55078) (by omega),
    s_val (55296 * t + 55078) (27648 * t + 27539) (by omega),
    s_val (27648 * t + 27539) (82944 * t + 82618) (by omega),
    s_val (82944 * t + 82618) (41472 * t + 41309) (by omega),
    s_val (41472 * t + 41309) (124416 * t + 123928) (by omega),
    s_val (124416 * t + 123928) (62208 * t + 61964) (by omega),
    s_val (62208 * t + 61964) (31104 * t + 30982) (by omega),
    s_val (31104 * t + 30982) (15552 * t + 15491) (by omega),
    s_val (15552 * t + 15491) (46656 * t + 46474) (by omega),
    s_val (46656 * t + 46474) (23328 * t + 23237) (by omega),
    s_val (23328 * t + 23237) (69984 * t + 69712) (by omega),
    s_val (69984 * t + 69712) (34992 * t + 34856) (by omega),
    s_val (34992 * t + 34856) (17496 * t + 17428) (by omega),
    s_val (17496 * t + 17428) (8748 * t + 8714) (by omega),
    s_val (8748 * t + 8714) (4374 * t + 4357) (by omega)]
  omega

set_option maxRecDepth 20000 in
lemma mem_to_or {n : ℕ}
    (h : n % 8192 ∈ ([95, 191, 255, 287, 351, 383, 543, 575, 607, 735, 799, 863, 1087, 1119, 1215, 1247, 1311, 1375, 1567, 1599, 1631, 1727, 1759, 1823, 1855, 1887, 1983, 2015, 2079, 2143, 2239, 2271, 2335, 2399, 2431, 2591, 2623, 2655, 2783, 2911, 2975, 3039, 3135, 3167, 3295, 3359, 3423, 3455, 3551, 3647, 3679, 3807, 3903, 3935, 3967, 4063, 4159, 4191, 4223, 4383, 4447, 4479, 4671, 4703, 4831, 4927, 4959, 5023, 5183, 5215, 5407, 5439, 5471, 5695, 5727, 5855, 5919, 5951, 5983, 6047, 6239, 6335, 6431, 6495, 6559, 6687, 6719, 6751, 6815, 6879, 7007, 7071, 7263, 7391, 7455, 7519, 7743, 7775, 7903, 7967, 8031, 8159] : List ℕ)) :
    n % 8192 = 95 ∨ n % 8192 = 191 ∨ n % 8192 = 255 ∨ n % 8192 = 287 ∨ n % 8192 = 351 ∨ n % 8192 = 383 ∨ n % 8192 = 543 ∨ n % 8192 = 575 ∨ n % 8192 = 607 ∨ n % 8192 = 735 ∨ n % 8192 = 799 ∨ n % 8192 = 863 ∨ n % 8192 = 1087 ∨ n % 8192 = 1119 ∨ n % 8192 = 1215 ∨ n % 8192 = 1247 ∨ n % 8192 = 1311 ∨ n % 8192 = 1375 ∨ n % 8192 = 1567 ∨ n % 8192 = 1599 ∨ n % 8192 = 1631 ∨ n % 8192 = 1727 ∨ n % 8192 = 1759 ∨ n % 8192 = 1823 ∨ n % 8192 = 1855 ∨ n % 8192 = 1887 ∨ n % 8192 = 1983 ∨ n % 8192 = 2015 ∨ n % 8192 = 2079 ∨ n % 8192 = 2143 ∨ n % 8192 = 2239 ∨ n % 8192 = 2271 ∨ n % 8192 = 2335 ∨ n % 8192 = 2399 ∨ n % 8192 = 2431 ∨ n % 8192 = 2591 ∨ n % 8192 = 2623 ∨ n % 8192 = 2655 ∨ n % 8192 = 2783 ∨ n % 8192 = 2911 ∨ n % 8192 = 2975 ∨ n % 8192 = 3039 ∨ n % 8192 = 3135 ∨ n % 8192 = 3167 ∨ n % 8192 = 3295 ∨ n % 8192 = 3359 ∨ n % 8192 = 3423 ∨ n % 8192 = 3455 ∨ n % 8192 = 3551 ∨ n % 8192 = 3647 ∨ n % 8192 = 3679 ∨ n % 8192 = 3807 ∨ n % 8192 = 3903 ∨ n % 8192 = 3935 ∨ n % 8192 = 3967 ∨ n % 8192 = 4063 ∨ n % 8192 = 4159 ∨ n % 8192 = 4191 ∨ n % 8192 = 4223 ∨ n % 8192 = 4383 ∨ n % 8192 = 4447 ∨ n % 8192 = 4479 ∨ n % 8192 = 4671 ∨ n % 8192 = 4703 ∨ n % 8192 = 4831 ∨ n % 8192 = 4927 ∨ n % 8192 = 4959 ∨ n % 8192 = 5023 ∨ n % 8192 = 5183 ∨ n % 8192 = 5215 ∨ n % 8192 = 5407 ∨ n % 8192 = 5439 ∨ n % 8192 = 5471 ∨ n % 8192 = 5695 ∨ n % 8192 = 5727 ∨ n % 8192 = 5855 ∨ n % 8192 = 5919 ∨ n % 8192 = 5951 ∨ n % 8192 = 5983 ∨ n % 8192 = 6047 ∨ n % 8192 = 6239 ∨ n % 8192 = 6335 ∨ n % 8192 = 6431 ∨ n % 8192 = 6495 ∨ n % 8192 = 6559 ∨ n % 8192 = 6687 ∨ n % 8192 = 6719 ∨ n % 8192 = 6751 ∨ n % 8192 = 6815 ∨ n % 8192 = 6879 ∨ n % 8192 = 7007 ∨ n % 8192 = 7071 ∨ n % 8192 = 7263 ∨ n % 8192 = 7391 ∨ n % 8192 = 7455 ∨ n % 8192 = 7519 ∨ n % 8192 = 7743 ∨ n % 8192 = 7775 ∨ n % 8192 = 7903 ∨ n % 8192 = 7967 ∨ n % 8192 = 8031 ∨ n % 8192 = 8159 := by
  simpa [List.mem_cons, List.mem_singleton] using h

theorem main_proof : OMA.R_oeis_a006370_R1_H4_R1.H1 := by
  intro n h32 hlist
  have hor := mem_to_or hlist
  rcases hor with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
  · have ht : n = 8192 * (n / 8192) + 95 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_95 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 191 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_191 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 255 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_255 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 287 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_287 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 351 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_351 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 383 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_383 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 543 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_543 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 575 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_575 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 607 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_607 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 735 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_735 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 799 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_799 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 863 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_863 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1087 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1087 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1119 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1119 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1215 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1215 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1247 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1247 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1311 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1311 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1375 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1375 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1567 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1567 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1599 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1599 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1631 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1631 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1727 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1727 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1759 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1759 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1823 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1823 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1855 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1855 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1887 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1887 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 1983 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_1983 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2015 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2015 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2079 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2079 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2143 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2143 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2239 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2239 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2271 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2271 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2335 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2335 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2399 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2399 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2431 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2431 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2591 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2591 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2623 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2623 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2655 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2655 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2783 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2783 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2911 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2911 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 2975 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_2975 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3039 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3039 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3135 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3135 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3167 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3167 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3295 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3295 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3359 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3359 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3423 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3423 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3455 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3455 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3551 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3551 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3647 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3647 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3679 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3679 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3807 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3807 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3903 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3903 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3935 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3935 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 3967 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_3967 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4063 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4063 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4159 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4159 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4191 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4191 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4223 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4223 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4383 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4383 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4447 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4447 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4479 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4479 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4671 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4671 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4703 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4703 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4831 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4831 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4927 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4927 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 4959 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_4959 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5023 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5023 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5183 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5183 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5215 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5215 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5407 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5407 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5439 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5439 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5471 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5471 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5695 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5695 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5727 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5727 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5855 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5855 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5919 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5919 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5951 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5951 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 5983 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_5983 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6047 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6047 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6239 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6239 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6335 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6335 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6431 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6431 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6495 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6495 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6559 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6559 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6687 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6687 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6719 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6719 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6751 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6751 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6815 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6815 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 6879 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_6879 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7007 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7007 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7071 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7071 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7263 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7263 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7391 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7391 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7455 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7455 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7519 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7519 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7743 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7743 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7775 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7775 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7903 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7903 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 7967 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_7967 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8031 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8031 (n / 8192)
  · have ht : n = 8192 * (n / 8192) + 8159 := by
      have := Nat.div_add_mod n 8192
      omega
    rw [ht]
    exact desc_8159 (n / 8192)

end OMA.Step_oeis_a006370_R1_H4_R1_H1

theorem OMA.solution : OMA.R_oeis_a006370_R1_H4_R1.H1 :=
  OMA.Step_oeis_a006370_R1_H4_R1_H1.main_proof
