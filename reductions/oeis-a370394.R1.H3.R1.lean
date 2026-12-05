import OMAReductions.R_oeis_a370394_R1

-- Reduction oeis-a370394.R1.H3.R1 of step oeis-a370394.R1.H3
-- Credit: @Cameron-Lyons

/-!
# Affine-orbit descent on `n ≡ 45 (mod 54)` modulo `4374`

For `f(x) = 5x + 1` (odd `x`) and `⌊x / 3⌋` (even `x`), refining `n = 54 q + 45` up to modulus
`4374 = 54 · 81` (using lifts modulo `13122` so `3^8` divides the leading coefficient) proves
unconditionally that `76` of the `81` subclasses descend strictly below `n` in `8` to `15` steps,
leaving only the five classes `n ≡ 531, 1503, 1989, 3447, 3933 (mod 4374)`.
-/

namespace OMA.R_oeis_a370394_R1_H3_R1

open OMA.S_oeis_a370394
open OMA.R_oeis_a370394_R1 (st)

def H1 : Prop := ∀ n : ℕ, (n % 4374 = 531 ∨ n % 4374 = 1503) → ∃ k : ℕ, f^[k] n < n

def H2 : Prop := ∀ n : ℕ, (n % 4374 = 1989 ∨ n % 4374 = 3447) → ∃ k : ℕ, f^[k] n < n

def H3 : Prop := ∀ n : ℕ, n % 4374 = 3933 → ∃ k : ℕ, f^[k] n < n

set_option maxHeartbeats 800000 in
lemma drop_9_1 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 99) < 486 * u + 99 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 99) (2430 * u + 496) (by omega)]
  rw [st (2430 * u + 496) (810 * u + 165) (by omega)]
  rw [st (810 * u + 165) (4050 * u + 826) (by omega)]
  rw [st (4050 * u + 826) (1350 * u + 275) (by omega)]
  rw [st (1350 * u + 275) (6750 * u + 1376) (by omega)]
  rw [st (6750 * u + 1376) (2250 * u + 458) (by omega)]
  rw [st (2250 * u + 458) (750 * u + 152) (by omega)]
  rw [st (750 * u + 152) (250 * u + 50) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_2 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 153) < 486 * u + 153 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 153) (2430 * u + 766) (by omega)]
  rw [st (2430 * u + 766) (810 * u + 255) (by omega)]
  rw [st (810 * u + 255) (4050 * u + 1276) (by omega)]
  rw [st (4050 * u + 1276) (1350 * u + 425) (by omega)]
  rw [st (1350 * u + 425) (6750 * u + 2126) (by omega)]
  rw [st (6750 * u + 2126) (2250 * u + 708) (by omega)]
  rw [st (2250 * u + 708) (750 * u + 236) (by omega)]
  rw [st (750 * u + 236) (250 * u + 78) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_4 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 261) < 486 * u + 261 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 261) (2430 * u + 1306) (by omega)]
  rw [st (2430 * u + 1306) (810 * u + 435) (by omega)]
  rw [st (810 * u + 435) (4050 * u + 2176) (by omega)]
  rw [st (4050 * u + 2176) (1350 * u + 725) (by omega)]
  rw [st (1350 * u + 725) (6750 * u + 3626) (by omega)]
  rw [st (6750 * u + 3626) (2250 * u + 1208) (by omega)]
  rw [st (2250 * u + 1208) (750 * u + 402) (by omega)]
  rw [st (750 * u + 402) (250 * u + 134) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_5 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 315) < 486 * u + 315 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 315) (2430 * u + 1576) (by omega)]
  rw [st (2430 * u + 1576) (810 * u + 525) (by omega)]
  rw [st (810 * u + 525) (4050 * u + 2626) (by omega)]
  rw [st (4050 * u + 2626) (1350 * u + 875) (by omega)]
  rw [st (1350 * u + 875) (6750 * u + 4376) (by omega)]
  rw [st (6750 * u + 4376) (2250 * u + 1458) (by omega)]
  rw [st (2250 * u + 1458) (750 * u + 486) (by omega)]
  rw [st (750 * u + 486) (250 * u + 162) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_7 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 423) < 486 * u + 423 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 423) (2430 * u + 2116) (by omega)]
  rw [st (2430 * u + 2116) (810 * u + 705) (by omega)]
  rw [st (810 * u + 705) (4050 * u + 3526) (by omega)]
  rw [st (4050 * u + 3526) (1350 * u + 1175) (by omega)]
  rw [st (1350 * u + 1175) (6750 * u + 5876) (by omega)]
  rw [st (6750 * u + 5876) (2250 * u + 1958) (by omega)]
  rw [st (2250 * u + 1958) (750 * u + 652) (by omega)]
  rw [st (750 * u + 652) (250 * u + 217) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_9_8 (u : ℕ) : ∃ k : ℕ, f^[k] (486 * u + 477) < 486 * u + 477 := by
  refine ⟨8, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (486 * u + 477) (2430 * u + 2386) (by omega)]
  rw [st (2430 * u + 2386) (810 * u + 795) (by omega)]
  rw [st (810 * u + 795) (4050 * u + 3976) (by omega)]
  rw [st (4050 * u + 3976) (1350 * u + 1325) (by omega)]
  rw [st (1350 * u + 1325) (6750 * u + 6626) (by omega)]
  rw [st (6750 * u + 6626) (2250 * u + 2208) (by omega)]
  rw [st (2250 * u + 2208) (750 * u + 736) (by omega)]
  rw [st (750 * u + 736) (250 * u + 245) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_3 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 207) < 1458 * u + 207 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 207) (7290 * u + 1036) (by omega)]
  rw [st (7290 * u + 1036) (2430 * u + 345) (by omega)]
  rw [st (2430 * u + 345) (12150 * u + 1726) (by omega)]
  rw [st (12150 * u + 1726) (4050 * u + 575) (by omega)]
  rw [st (4050 * u + 575) (20250 * u + 2876) (by omega)]
  rw [st (20250 * u + 2876) (6750 * u + 958) (by omega)]
  rw [st (6750 * u + 958) (2250 * u + 319) (by omega)]
  rw [st (2250 * u + 319) (11250 * u + 1596) (by omega)]
  rw [st (11250 * u + 1596) (3750 * u + 532) (by omega)]
  rw [st (3750 * u + 532) (1250 * u + 177) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_12 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 693) < 1458 * u + 693 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 693) (7290 * u + 3466) (by omega)]
  rw [st (7290 * u + 3466) (2430 * u + 1155) (by omega)]
  rw [st (2430 * u + 1155) (12150 * u + 5776) (by omega)]
  rw [st (12150 * u + 5776) (4050 * u + 1925) (by omega)]
  rw [st (4050 * u + 1925) (20250 * u + 9626) (by omega)]
  rw [st (20250 * u + 9626) (6750 * u + 3208) (by omega)]
  rw [st (6750 * u + 3208) (2250 * u + 1069) (by omega)]
  rw [st (2250 * u + 1069) (11250 * u + 5346) (by omega)]
  rw [st (11250 * u + 5346) (3750 * u + 1782) (by omega)]
  rw [st (3750 * u + 1782) (1250 * u + 594) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_21 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1179) < 1458 * u + 1179 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1179) (7290 * u + 5896) (by omega)]
  rw [st (7290 * u + 5896) (2430 * u + 1965) (by omega)]
  rw [st (2430 * u + 1965) (12150 * u + 9826) (by omega)]
  rw [st (12150 * u + 9826) (4050 * u + 3275) (by omega)]
  rw [st (4050 * u + 3275) (20250 * u + 16376) (by omega)]
  rw [st (20250 * u + 16376) (6750 * u + 5458) (by omega)]
  rw [st (6750 * u + 5458) (2250 * u + 1819) (by omega)]
  rw [st (2250 * u + 1819) (11250 * u + 9096) (by omega)]
  rw [st (11250 * u + 9096) (3750 * u + 3032) (by omega)]
  rw [st (3750 * u + 3032) (1250 * u + 1010) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_6 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 369) < 1458 * u + 369 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 369) (7290 * u + 1846) (by omega)]
  rw [st (7290 * u + 1846) (2430 * u + 615) (by omega)]
  rw [st (2430 * u + 615) (12150 * u + 3076) (by omega)]
  rw [st (12150 * u + 3076) (4050 * u + 1025) (by omega)]
  rw [st (4050 * u + 1025) (20250 * u + 5126) (by omega)]
  rw [st (20250 * u + 5126) (6750 * u + 1708) (by omega)]
  rw [st (6750 * u + 1708) (2250 * u + 569) (by omega)]
  rw [st (2250 * u + 569) (11250 * u + 2846) (by omega)]
  rw [st (11250 * u + 2846) (3750 * u + 948) (by omega)]
  rw [st (3750 * u + 948) (1250 * u + 316) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_15 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 855) < 1458 * u + 855 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 855) (7290 * u + 4276) (by omega)]
  rw [st (7290 * u + 4276) (2430 * u + 1425) (by omega)]
  rw [st (2430 * u + 1425) (12150 * u + 7126) (by omega)]
  rw [st (12150 * u + 7126) (4050 * u + 2375) (by omega)]
  rw [st (4050 * u + 2375) (20250 * u + 11876) (by omega)]
  rw [st (20250 * u + 11876) (6750 * u + 3958) (by omega)]
  rw [st (6750 * u + 3958) (2250 * u + 1319) (by omega)]
  rw [st (2250 * u + 1319) (11250 * u + 6596) (by omega)]
  rw [st (11250 * u + 6596) (3750 * u + 2198) (by omega)]
  rw [st (3750 * u + 2198) (1250 * u + 732) (by omega)]
  omega

set_option maxHeartbeats 800000 in
lemma drop_27_24 (u : ℕ) : ∃ k : ℕ, f^[k] (1458 * u + 1341) < 1458 * u + 1341 := by
  refine ⟨10, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (1458 * u + 1341) (7290 * u + 6706) (by omega)]
  rw [st (7290 * u + 6706) (2430 * u + 2235) (by omega)]
  rw [st (2430 * u + 2235) (12150 * u + 11176) (by omega)]
  rw [st (12150 * u + 11176) (4050 * u + 3725) (by omega)]
  rw [st (4050 * u + 3725) (20250 * u + 18626) (by omega)]
  rw [st (20250 * u + 18626) (6750 * u + 6208) (by omega)]
  rw [st (6750 * u + 6208) (2250 * u + 2069) (by omega)]
  rw [st (2250 * u + 2069) (11250 * u + 10346) (by omega)]
  rw [st (11250 * u + 10346) (3750 * u + 3448) (by omega)]
  rw [st (3750 * u + 3448) (1250 * u + 1149) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_0 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 45) < 13122 * u + 45 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 45) (65610 * u + 226) (by omega)]
  rw [st (65610 * u + 226) (21870 * u + 75) (by omega)]
  rw [st (21870 * u + 75) (109350 * u + 376) (by omega)]
  rw [st (109350 * u + 376) (36450 * u + 125) (by omega)]
  rw [st (36450 * u + 125) (182250 * u + 626) (by omega)]
  rw [st (182250 * u + 626) (60750 * u + 208) (by omega)]
  rw [st (60750 * u + 208) (20250 * u + 69) (by omega)]
  rw [st (20250 * u + 69) (101250 * u + 346) (by omega)]
  rw [st (101250 * u + 346) (33750 * u + 115) (by omega)]
  rw [st (33750 * u + 115) (168750 * u + 576) (by omega)]
  rw [st (168750 * u + 576) (56250 * u + 192) (by omega)]
  rw [st (56250 * u + 192) (18750 * u + 64) (by omega)]
  rw [st (18750 * u + 64) (6250 * u + 21) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_81 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 4419) < 13122 * u + 4419 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 4419) (65610 * u + 22096) (by omega)]
  rw [st (65610 * u + 22096) (21870 * u + 7365) (by omega)]
  rw [st (21870 * u + 7365) (109350 * u + 36826) (by omega)]
  rw [st (109350 * u + 36826) (36450 * u + 12275) (by omega)]
  rw [st (36450 * u + 12275) (182250 * u + 61376) (by omega)]
  rw [st (182250 * u + 61376) (60750 * u + 20458) (by omega)]
  rw [st (60750 * u + 20458) (20250 * u + 6819) (by omega)]
  rw [st (20250 * u + 6819) (101250 * u + 34096) (by omega)]
  rw [st (101250 * u + 34096) (33750 * u + 11365) (by omega)]
  rw [st (33750 * u + 11365) (168750 * u + 56826) (by omega)]
  rw [st (168750 * u + 56826) (56250 * u + 18942) (by omega)]
  rw [st (56250 * u + 18942) (18750 * u + 6314) (by omega)]
  rw [st (18750 * u + 6314) (6250 * u + 2104) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_162 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 8793) < 13122 * u + 8793 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 8793) (65610 * u + 43966) (by omega)]
  rw [st (65610 * u + 43966) (21870 * u + 14655) (by omega)]
  rw [st (21870 * u + 14655) (109350 * u + 73276) (by omega)]
  rw [st (109350 * u + 73276) (36450 * u + 24425) (by omega)]
  rw [st (36450 * u + 24425) (182250 * u + 122126) (by omega)]
  rw [st (182250 * u + 122126) (60750 * u + 40708) (by omega)]
  rw [st (60750 * u + 40708) (20250 * u + 13569) (by omega)]
  rw [st (20250 * u + 13569) (101250 * u + 67846) (by omega)]
  rw [st (101250 * u + 67846) (33750 * u + 22615) (by omega)]
  rw [st (33750 * u + 22615) (168750 * u + 113076) (by omega)]
  rw [st (168750 * u + 113076) (56250 * u + 37692) (by omega)]
  rw [st (56250 * u + 37692) (18750 * u + 12564) (by omega)]
  rw [st (18750 * u + 12564) (6250 * u + 4188) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_18 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 1017) < 13122 * u + 1017 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 1017) (65610 * u + 5086) (by omega)]
  rw [st (65610 * u + 5086) (21870 * u + 1695) (by omega)]
  rw [st (21870 * u + 1695) (109350 * u + 8476) (by omega)]
  rw [st (109350 * u + 8476) (36450 * u + 2825) (by omega)]
  rw [st (36450 * u + 2825) (182250 * u + 14126) (by omega)]
  rw [st (182250 * u + 14126) (60750 * u + 4708) (by omega)]
  rw [st (60750 * u + 4708) (20250 * u + 1569) (by omega)]
  rw [st (20250 * u + 1569) (101250 * u + 7846) (by omega)]
  rw [st (101250 * u + 7846) (33750 * u + 2615) (by omega)]
  rw [st (33750 * u + 2615) (168750 * u + 13076) (by omega)]
  rw [st (168750 * u + 13076) (56250 * u + 4358) (by omega)]
  rw [st (56250 * u + 4358) (18750 * u + 1452) (by omega)]
  rw [st (18750 * u + 1452) (6250 * u + 484) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_99 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 5391) < 13122 * u + 5391 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 5391) (65610 * u + 26956) (by omega)]
  rw [st (65610 * u + 26956) (21870 * u + 8985) (by omega)]
  rw [st (21870 * u + 8985) (109350 * u + 44926) (by omega)]
  rw [st (109350 * u + 44926) (36450 * u + 14975) (by omega)]
  rw [st (36450 * u + 14975) (182250 * u + 74876) (by omega)]
  rw [st (182250 * u + 74876) (60750 * u + 24958) (by omega)]
  rw [st (60750 * u + 24958) (20250 * u + 8319) (by omega)]
  rw [st (20250 * u + 8319) (101250 * u + 41596) (by omega)]
  rw [st (101250 * u + 41596) (33750 * u + 13865) (by omega)]
  rw [st (33750 * u + 13865) (168750 * u + 69326) (by omega)]
  rw [st (168750 * u + 69326) (56250 * u + 23108) (by omega)]
  rw [st (56250 * u + 23108) (18750 * u + 7702) (by omega)]
  rw [st (18750 * u + 7702) (6250 * u + 2567) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_180 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 9765) < 13122 * u + 9765 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 9765) (65610 * u + 48826) (by omega)]
  rw [st (65610 * u + 48826) (21870 * u + 16275) (by omega)]
  rw [st (21870 * u + 16275) (109350 * u + 81376) (by omega)]
  rw [st (109350 * u + 81376) (36450 * u + 27125) (by omega)]
  rw [st (36450 * u + 27125) (182250 * u + 135626) (by omega)]
  rw [st (182250 * u + 135626) (60750 * u + 45208) (by omega)]
  rw [st (60750 * u + 45208) (20250 * u + 15069) (by omega)]
  rw [st (20250 * u + 15069) (101250 * u + 75346) (by omega)]
  rw [st (101250 * u + 75346) (33750 * u + 25115) (by omega)]
  rw [st (33750 * u + 25115) (168750 * u + 125576) (by omega)]
  rw [st (168750 * u + 125576) (56250 * u + 41858) (by omega)]
  rw [st (56250 * u + 41858) (18750 * u + 13952) (by omega)]
  rw [st (18750 * u + 13952) (6250 * u + 4650) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_45 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 2475) < 13122 * u + 2475 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 2475) (65610 * u + 12376) (by omega)]
  rw [st (65610 * u + 12376) (21870 * u + 4125) (by omega)]
  rw [st (21870 * u + 4125) (109350 * u + 20626) (by omega)]
  rw [st (109350 * u + 20626) (36450 * u + 6875) (by omega)]
  rw [st (36450 * u + 6875) (182250 * u + 34376) (by omega)]
  rw [st (182250 * u + 34376) (60750 * u + 11458) (by omega)]
  rw [st (60750 * u + 11458) (20250 * u + 3819) (by omega)]
  rw [st (20250 * u + 3819) (101250 * u + 19096) (by omega)]
  rw [st (101250 * u + 19096) (33750 * u + 6365) (by omega)]
  rw [st (33750 * u + 6365) (168750 * u + 31826) (by omega)]
  rw [st (168750 * u + 31826) (56250 * u + 10608) (by omega)]
  rw [st (56250 * u + 10608) (18750 * u + 3536) (by omega)]
  rw [st (18750 * u + 3536) (6250 * u + 1178) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_126 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 6849) < 13122 * u + 6849 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 6849) (65610 * u + 34246) (by omega)]
  rw [st (65610 * u + 34246) (21870 * u + 11415) (by omega)]
  rw [st (21870 * u + 11415) (109350 * u + 57076) (by omega)]
  rw [st (109350 * u + 57076) (36450 * u + 19025) (by omega)]
  rw [st (36450 * u + 19025) (182250 * u + 95126) (by omega)]
  rw [st (182250 * u + 95126) (60750 * u + 31708) (by omega)]
  rw [st (60750 * u + 31708) (20250 * u + 10569) (by omega)]
  rw [st (20250 * u + 10569) (101250 * u + 52846) (by omega)]
  rw [st (101250 * u + 52846) (33750 * u + 17615) (by omega)]
  rw [st (33750 * u + 17615) (168750 * u + 88076) (by omega)]
  rw [st (168750 * u + 88076) (56250 * u + 29358) (by omega)]
  rw [st (56250 * u + 29358) (18750 * u + 9786) (by omega)]
  rw [st (18750 * u + 9786) (6250 * u + 3262) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_207 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 11223) < 13122 * u + 11223 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 11223) (65610 * u + 56116) (by omega)]
  rw [st (65610 * u + 56116) (21870 * u + 18705) (by omega)]
  rw [st (21870 * u + 18705) (109350 * u + 93526) (by omega)]
  rw [st (109350 * u + 93526) (36450 * u + 31175) (by omega)]
  rw [st (36450 * u + 31175) (182250 * u + 155876) (by omega)]
  rw [st (182250 * u + 155876) (60750 * u + 51958) (by omega)]
  rw [st (60750 * u + 51958) (20250 * u + 17319) (by omega)]
  rw [st (20250 * u + 17319) (101250 * u + 86596) (by omega)]
  rw [st (101250 * u + 86596) (33750 * u + 28865) (by omega)]
  rw [st (33750 * u + 28865) (168750 * u + 144326) (by omega)]
  rw [st (168750 * u + 144326) (56250 * u + 48108) (by omega)]
  rw [st (56250 * u + 48108) (18750 * u + 16036) (by omega)]
  rw [st (18750 * u + 16036) (6250 * u + 5345) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_54 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 2961) < 13122 * u + 2961 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 2961) (65610 * u + 14806) (by omega)]
  rw [st (65610 * u + 14806) (21870 * u + 4935) (by omega)]
  rw [st (21870 * u + 4935) (109350 * u + 24676) (by omega)]
  rw [st (109350 * u + 24676) (36450 * u + 8225) (by omega)]
  rw [st (36450 * u + 8225) (182250 * u + 41126) (by omega)]
  rw [st (182250 * u + 41126) (60750 * u + 13708) (by omega)]
  rw [st (60750 * u + 13708) (20250 * u + 4569) (by omega)]
  rw [st (20250 * u + 4569) (101250 * u + 22846) (by omega)]
  rw [st (101250 * u + 22846) (33750 * u + 7615) (by omega)]
  rw [st (33750 * u + 7615) (168750 * u + 38076) (by omega)]
  rw [st (168750 * u + 38076) (56250 * u + 12692) (by omega)]
  rw [st (56250 * u + 12692) (18750 * u + 4230) (by omega)]
  rw [st (18750 * u + 4230) (6250 * u + 1410) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_135 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 7335) < 13122 * u + 7335 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 7335) (65610 * u + 36676) (by omega)]
  rw [st (65610 * u + 36676) (21870 * u + 12225) (by omega)]
  rw [st (21870 * u + 12225) (109350 * u + 61126) (by omega)]
  rw [st (109350 * u + 61126) (36450 * u + 20375) (by omega)]
  rw [st (36450 * u + 20375) (182250 * u + 101876) (by omega)]
  rw [st (182250 * u + 101876) (60750 * u + 33958) (by omega)]
  rw [st (60750 * u + 33958) (20250 * u + 11319) (by omega)]
  rw [st (20250 * u + 11319) (101250 * u + 56596) (by omega)]
  rw [st (101250 * u + 56596) (33750 * u + 18865) (by omega)]
  rw [st (33750 * u + 18865) (168750 * u + 94326) (by omega)]
  rw [st (168750 * u + 94326) (56250 * u + 31442) (by omega)]
  rw [st (56250 * u + 31442) (18750 * u + 10480) (by omega)]
  rw [st (18750 * u + 10480) (6250 * u + 3493) (by omega)]
  omega

set_option maxHeartbeats 1200000 in
lemma drop_243_216 (u : ℕ) : ∃ k : ℕ, f^[k] (13122 * u + 11709) < 13122 * u + 11709 := by
  refine ⟨13, ?_⟩
  simp only [Function.iterate_succ_apply, Function.iterate_zero_apply]
  rw [st (13122 * u + 11709) (65610 * u + 58546) (by omega)]
  rw [st (65610 * u + 58546) (21870 * u + 19515) (by omega)]
  rw [st (21870 * u + 19515) (109350 * u + 97576) (by omega)]
  rw [st (109350 * u + 97576) (36450 * u + 32525) (by omega)]
  rw [st (36450 * u + 32525) (182250 * u + 162626) (by omega)]
  rw [st (182250 * u + 162626) (60750 * u + 54208) (by omega)]
  rw [st (60750 * u + 54208) (20250 * u + 18069) (by omega)]
  rw [st (20250 * u + 18069) (101250 * u + 90346) (by omega)]
  rw [st (101250 * u + 90346) (33750 * u + 30115) (by omega)]
  rw [st (33750 * u + 30115) (168750 * u + 150576) (by omega)]
  rw [st (168750 * u + 150576) (56250 * u + 50192) (by omega)]
  rw [st (56250 * u + 50192) (18750 * u + 16730) (by omega)]
  rw [st (18750 * u + 16730) (6250 * u + 5576) (by omega)]
  omega

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_oeis_a370394_R1.H3 := by
  intro h1 h2 h3 n hn
  obtain ⟨q, rfl⟩ : ∃ q, n = 54 * q + 45 := ⟨n / 54, by omega⟩
  have hq9 : q % 9 < 9 := Nat.mod_lt q (by norm_num)
  generalize hr1 : q % 9 = r1 at hq9
  interval_cases r1
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 0 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 9 < 9 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 9 = r2 at hq1
    interval_cases r2
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 0 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 45 := by omega
        rw [hneq]; exact drop_243_0 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 4419 := by omega
        rw [hneq]; exact drop_243_81 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 8793 := by omega
        rw [hneq]; exact drop_243_162 u
    · exact h1 (54 * q + 45) (Or.inl (by omega))
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 2 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 1017 := by omega
        rw [hneq]; exact drop_243_18 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 5391 := by omega
        rw [hneq]; exact drop_243_99 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 9765 := by omega
        rw [hneq]; exact drop_243_180 u
    · exact h1 (54 * q + 45) (Or.inr (by omega))
    · exact h2 (54 * q + 45) (Or.inl (by omega))
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 5 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 2475 := by omega
        rw [hneq]; exact drop_243_45 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 6849 := by omega
        rw [hneq]; exact drop_243_126 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 11223 := by omega
        rw [hneq]; exact drop_243_207 u
    · obtain ⟨q2, hq1eq⟩ : ∃ q2, q1 = 9 * q2 + 6 := ⟨q1 / 9, by omega⟩
      have hq2 : q2 % 3 < 3 := Nat.mod_lt q2 (by norm_num)
      generalize hr3 : q2 % 3 = r3 at hq2
      interval_cases r3
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 0 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 2961 := by omega
        rw [hneq]; exact drop_243_54 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 1 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 7335 := by omega
        rw [hneq]; exact drop_243_135 u
      · obtain ⟨u, hq2eq⟩ : ∃ u, q2 = 3 * u + 2 := ⟨q2 / 3, by omega⟩
        have hneq : 54 * q + 45 = 13122 * u + 11709 := by omega
        rw [hneq]; exact drop_243_216 u
    · exact h2 (54 * q + 45) (Or.inr (by omega))
    · exact h3 (54 * q + 45) (by omega)
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 1 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 45 = 486 * u + 99 := by omega
    rw [hneq]; exact drop_9_1 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 2 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 45 = 486 * u + 153 := by omega
    rw [hneq]; exact drop_9_2 u
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 3 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 45 = 1458 * u + 207 := by omega
      rw [hneq]; exact drop_27_3 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 45 = 1458 * u + 693 := by omega
      rw [hneq]; exact drop_27_12 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 45 = 1458 * u + 1179 := by omega
      rw [hneq]; exact drop_27_21 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 4 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 45 = 486 * u + 261 := by omega
    rw [hneq]; exact drop_9_4 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 5 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 45 = 486 * u + 315 := by omega
    rw [hneq]; exact drop_9_5 u
  · obtain ⟨q1, hq⟩ : ∃ q1, q = 9 * q1 + 6 := ⟨q / 9, by omega⟩
    have hq1 : q1 % 3 < 3 := Nat.mod_lt q1 (by norm_num)
    generalize hr2 : q1 % 3 = r2 at hq1
    interval_cases r2
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 0 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 45 = 1458 * u + 369 := by omega
      rw [hneq]; exact drop_27_6 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 1 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 45 = 1458 * u + 855 := by omega
      rw [hneq]; exact drop_27_15 u
    · obtain ⟨u, hq1eq⟩ : ∃ u, q1 = 3 * u + 2 := ⟨q1 / 3, by omega⟩
      have hneq : 54 * q + 45 = 1458 * u + 1341 := by omega
      rw [hneq]; exact drop_27_24 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 7 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 45 = 486 * u + 423 := by omega
    rw [hneq]; exact drop_9_7 u
  · obtain ⟨u, hq⟩ : ∃ u, q = 9 * u + 8 := ⟨q / 9, by omega⟩
    have hneq : 54 * q + 45 = 486 * u + 477 := by omega
    rw [hneq]; exact drop_9_8 u

end OMA.R_oeis_a370394_R1_H3_R1
